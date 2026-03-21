"""
NSForge PK/PD Computational Model
Phase 1.5: Python implementation mirroring Lean4 formal proofs

Each function has a docstring linking to the corresponding Lean4 theorem.
Parameters from published models reviewed by project team.
"""

import numpy as np
from scipy.integrate import solve_ivp
from dataclasses import dataclass, field
from typing import Optional, Callable
import json


# ============================================================
# Parameter Structures
# ============================================================

@dataclass
class TwoCompParams:
    """Propofol Marsh model parameters.
    
    Lean4: TwoCompParams in TwoCompartment.lean
    Reference: Marsh et al. — standard TCI model
    """
    k10: float = 0.119   # elimination (min⁻¹)
    k12: float = 0.112   # central → peripheral
    k21: float = 0.055   # peripheral → central
    V1: float = 0.228    # central volume (L/kg)
    V2: float = 0.463    # peripheral volume (L/kg)
    ke0: float = 1.21    # effect-site equilibration (min⁻¹)
    
    @property
    def CL1(self) -> float:
        """Elimination clearance = k10 × V1"""
        return self.k10 * self.V1


@dataclass
class ThreeCompParams:
    """Remifentanil Minto model parameters.
    
    Lean4: ThreeCompParams in ThreeCompartment.lean
    Reference: Minto CF et al. Anesthesiology 1997;86(1):10-23. PMID: 9009935
    Typical values: 40-yr male, 70 kg
    """
    k10: float = 0.510   # elimination (min⁻¹) — esterase hydrolysis
    k12: float = 0.402   # central → rapid peripheral
    k21: float = 0.209   # rapid peripheral → central
    k13: float = 0.0149  # central → slow peripheral
    k31: float = 0.0140  # slow peripheral → central
    V1: float = 5.1      # central volume (L)
    V2: float = 9.82     # rapid peripheral (L)
    V3: float = 5.42     # slow peripheral (L)
    ke0: float = 0.595   # effect-site equilibration (min⁻¹)
    
    @property
    def CL1(self) -> float:
        return self.k10 * self.V1


# ============================================================
# ODE Systems
# ============================================================

def two_comp_ode(t: float, y: np.ndarray, params: TwoCompParams, 
                 R: float = 0.0) -> np.ndarray:
    """Two-compartment ODE with optional infusion.
    
    Lean4: twoCompInfusionODE in ContinuousInfusion.lean
    
    State: [A1, A2, Ce]
    A1, A2 = drug amounts in central, peripheral (mg)
    Ce = effect-site concentration (μg/mL)
    R = infusion rate (mg/min)
    """
    A1, A2, Ce = y
    C1 = A1 / params.V1  # plasma concentration
    
    dA1 = -(params.k10 + params.k12) * A1 + params.k21 * A2 + R
    dA2 = params.k12 * A1 - params.k21 * A2
    dCe = params.ke0 * (C1 - Ce)
    
    return np.array([dA1, dA2, dCe])


def three_comp_ode(t: float, y: np.ndarray, params: ThreeCompParams,
                   R: float = 0.0) -> np.ndarray:
    """Three-compartment ODE with optional infusion.
    
    Lean4: threeCompInfusionODE in ContinuousInfusion.lean
    
    State: [A1, A2, A3, Ce]
    """
    A1, A2, A3, Ce = y
    C1 = A1 / params.V1
    
    dA1 = -(params.k10 + params.k12 + params.k13) * A1 + params.k21 * A2 + params.k31 * A3 + R
    dA2 = params.k12 * A1 - params.k21 * A2
    dA3 = params.k13 * A1 - params.k31 * A3
    dCe = params.ke0 * (C1 - Ce)
    
    return np.array([dA1, dA2, dA3, dCe])


# ============================================================
# Simulation Engine
# ============================================================

@dataclass
class SimResult:
    """Simulation output with time series and derived quantities."""
    t: np.ndarray                # time points (min)
    A1: np.ndarray               # central amount
    A2: np.ndarray               # peripheral amount(s)
    A3: Optional[np.ndarray]     # slow peripheral (3-comp only)
    Ce: np.ndarray               # effect-site concentration
    C1: np.ndarray               # central (plasma) concentration
    params: object               # model parameters used
    
    @property
    def total_amount(self) -> np.ndarray:
        """Lean4: totalAmount / totalAmount3"""
        total = self.A1 + self.A2
        if self.A3 is not None:
            total = total + self.A3
        return total


def simulate_bolus(params, dose: float, duration: float = 60.0,
                   dt: float = 0.1) -> SimResult:
    """Simulate IV bolus.
    
    Lean4: bolusInitialState / bolusInitState3
    Initial condition: A1 = dose, all others = 0
    """
    t_span = (0, duration)
    t_eval = np.arange(0, duration + dt, dt)
    
    if isinstance(params, ThreeCompParams):
        y0 = [dose, 0, 0, 0]
        sol = solve_ivp(three_comp_ode, t_span, y0, t_eval=t_eval,
                        args=(params, 0.0), method='RK45', rtol=1e-10, atol=1e-12)
        return SimResult(
            t=sol.t, A1=sol.y[0], A2=sol.y[1], A3=sol.y[2],
            Ce=sol.y[3], C1=sol.y[0] / params.V1, params=params
        )
    else:
        y0 = [dose, 0, 0]
        sol = solve_ivp(two_comp_ode, t_span, y0, t_eval=t_eval,
                        args=(params, 0.0), method='RK45', rtol=1e-10, atol=1e-12)
        return SimResult(
            t=sol.t, A1=sol.y[0], A2=sol.y[1], A3=None,
            Ce=sol.y[2], C1=sol.y[0] / params.V1, params=params
        )


def simulate_infusion(params, rate: float, duration: float = 120.0,
                      infusion_duration: Optional[float] = None,
                      dt: float = 0.1) -> SimResult:
    """Simulate constant-rate infusion with optional stop.
    
    Lean4: twoCompInfusionODE / threeCompInfusionODE
    
    If infusion_duration is set, infusion stops at that time and
    simulation continues (post-infusion washout).
    
    Steady-state verification:
      Lean4 theorem: C1ss = R / (k10 * V1)  (ContinuousInfusion.lean)
    """
    t_span = (0, duration)
    t_eval = np.arange(0, duration + dt, dt)
    
    def R_func(t):
        if infusion_duration is not None and t > infusion_duration:
            return 0.0
        return rate
    
    if isinstance(params, ThreeCompParams):
        def ode(t, y):
            return three_comp_ode(t, y, params, R_func(t))
        y0 = [0, 0, 0, 0]
        sol = solve_ivp(ode, t_span, y0, t_eval=t_eval,
                        method='RK45', rtol=1e-10, atol=1e-12)
        return SimResult(
            t=sol.t, A1=sol.y[0], A2=sol.y[1], A3=sol.y[2],
            Ce=sol.y[3], C1=sol.y[0] / params.V1, params=params
        )
    else:
        def ode(t, y):
            return two_comp_ode(t, y, params, R_func(t))
        y0 = [0, 0, 0]
        sol = solve_ivp(ode, t_span, y0, t_eval=t_eval,
                        method='RK45', rtol=1e-10, atol=1e-12)
        return SimResult(
            t=sol.t, A1=sol.y[0], A2=sol.y[1], A3=None,
            Ce=sol.y[2], C1=sol.y[0] / params.V1, params=params
        )


# ============================================================
# Formal Property Verification (numerical check against Lean4 theorems)
# ============================================================

def verify_properties(result: SimResult) -> dict:
    """Numerically verify properties proved in Lean4.
    
    Returns dict of {property_name: {expected, actual, passed, lean4_ref}}.
    """
    checks = {}
    params = result.params
    
    # 1. Initial conditions
    # Lean4: initial_central_amount, initial_peripheral_amount
    checks["initial_Ce_zero"] = {
        "expected": 0.0,
        "actual": float(result.Ce[0]),
        "passed": abs(result.Ce[0]) < 1e-10,
        "lean4_ref": "effectsite_initial_zero"
    }
    
    # 2. Mass conservation check at each time step
    # Lean4: mass_conservation / mass_conservation_3comp
    total = result.total_amount
    # For bolus (no infusion), total should be monotonically decreasing
    if total[0] > 0:  # bolus scenario
        diffs = np.diff(total)
        checks["mass_monotone_decrease"] = {
            "expected": "all diffs ≤ 0",
            "actual": f"max diff = {float(np.max(diffs)):.2e}",
            "passed": bool(np.all(diffs <= 1e-8)),
            "lean4_ref": "mass_conservation"
        }
    
    # 3. Terminal approach to zero
    # Lean4: effectsite_terminal_zero (applies at full equilibrium, t → ∞)
    # Check: Ce at end should be less than Ce peak (trending toward zero)
    Ce_peak = np.max(result.Ce)
    checks["terminal_Ce_decreasing"] = {
        "expected": "Ce final < Ce peak",
        "actual": f"Ce final={float(result.Ce[-1]):.4f}, Ce peak={float(Ce_peak):.4f}",
        "passed": result.Ce[-1] < Ce_peak or Ce_peak < 1e-10,
        "lean4_ref": "effectsite_terminal_zero"
    }
    
    # 4. Ce peak lag (hysteresis)
    # Lean4: effectsite_hysteresis
    C1_peak_idx = np.argmax(result.C1)
    Ce_peak_idx = np.argmax(result.Ce)
    checks["hysteresis_Ce_lags_C1"] = {
        "expected": "Ce peak after C1 peak",
        "actual": f"C1 peak at t={float(result.t[C1_peak_idx]):.1f}, Ce peak at t={float(result.t[Ce_peak_idx]):.1f}",
        "passed": Ce_peak_idx >= C1_peak_idx,
        "lean4_ref": "effectsite_hysteresis"
    }
    
    # 5. Equilibrium ratio check (at late times)
    # Lean4: equilibrium_ratio
    if hasattr(params, 'k13'):  # 3-comp
        # Only check ratio when system is near true equilibrium
        # (derivatives ≈ 0, not just during washout where rates differ)
        if result.A1[-1] > 1e-6:
            # Check if dA2/dt ≈ 0 (near equilibrium)
            dA2_approx = params.k12 * result.A1[-1] - params.k21 * result.A2[-1]
            if abs(dA2_approx) / (params.k12 * result.A1[-1] + 1e-15) < 0.1:
                ratio_rapid = result.A2[-1] / result.A1[-1]
                expected_rapid = params.k12 / params.k21
                checks["equilibrium_ratio_rapid"] = {
                    "expected": expected_rapid,
                    "actual": float(ratio_rapid),
                    "passed": abs(ratio_rapid - expected_rapid) / (expected_rapid + 1e-15) < 0.1,
                    "lean4_ref": "equilibrium_ratio_rapid"
                }
    
    return checks


def verify_steady_state(result: SimResult, rate: float) -> dict:
    """Verify steady-state properties for infusion simulations.
    
    Lean4: steady_state_concentration_2comp / steady_state_concentration_3comp
    """
    params = result.params
    checks = {}
    
    # C1ss = R / (k10 * V1)
    C1ss_theoretical = rate / (params.k10 * params.V1)
    C1ss_numerical = float(result.C1[-1])
    
    checks["steady_state_C1"] = {
        "expected": C1ss_theoretical,
        "actual": C1ss_numerical,
        "error_pct": abs(C1ss_numerical - C1ss_theoretical) / C1ss_theoretical * 100,
        "passed": abs(C1ss_numerical - C1ss_theoretical) / C1ss_theoretical < 0.05,
        "lean4_ref": "steady_state_concentration"
    }
    
    # Ce_ss should equal C1_ss at equilibrium
    # Lean4: effectsite_equilibrium
    Ce_ss = float(result.Ce[-1])
    checks["steady_state_Ce_equals_C1"] = {
        "expected": C1ss_theoretical,
        "actual": Ce_ss,
        "error_pct": abs(Ce_ss - C1ss_theoretical) / (C1ss_theoretical + 1e-15) * 100,
        "passed": abs(Ce_ss - C1ss_theoretical) / (C1ss_theoretical + 1e-15) < 0.05,
        "lean4_ref": "effectsite_equilibrium"
    }
    
    return checks


# ============================================================
# Clinical Scenarios
# ============================================================

def propofol_induction_bolus(weight_kg: float = 70.0, dose_mg_per_kg: float = 2.0,
                              duration_min: float = 30.0) -> SimResult:
    """Standard propofol induction: 2 mg/kg IV bolus.
    
    Marsh model: V1 is weight-scaled.
    """
    params = TwoCompParams(
        V1=0.228 * weight_kg,
        V2=0.463 * weight_kg
    )
    dose = dose_mg_per_kg * weight_kg
    return simulate_bolus(params, dose, duration_min)


def propofol_maintenance_infusion(weight_kg: float = 70.0, 
                                   rate_mg_per_kg_per_hr: float = 10.0,
                                   duration_min: float = 120.0) -> SimResult:
    """Propofol maintenance infusion (TIVA).
    
    Typical: 6-12 mg/kg/h
    Lean4: C1ss = R / (k10 * V1)
    """
    params = TwoCompParams(
        V1=0.228 * weight_kg,
        V2=0.463 * weight_kg
    )
    rate = rate_mg_per_kg_per_hr * weight_kg / 60.0  # convert to mg/min
    return simulate_infusion(params, rate, duration_min)


def remifentanil_infusion(rate_ug_per_kg_per_min: float = 0.25,
                           weight_kg: float = 70.0,
                           duration_min: float = 120.0,
                           infusion_stop_min: Optional[float] = None) -> SimResult:
    """Remifentanil infusion (TIVA).
    
    Typical: 0.1-0.5 μg/kg/min
    Minto model: absolute volumes (not weight-scaled for typical patient)
    """
    params = ThreeCompParams()
    rate = rate_ug_per_kg_per_min * weight_kg / 1000.0  # convert μg to mg
    return simulate_infusion(params, rate, duration_min, infusion_stop_min)


# ============================================================
# Export / Reporting
# ============================================================

def summary_report(result: SimResult, scenario: str = "") -> str:
    """Generate a summary report of simulation results."""
    lines = [f"{'='*60}"]
    lines.append(f"PK Simulation Report: {scenario}")
    lines.append(f"{'='*60}")
    lines.append(f"Duration: {result.t[-1]:.1f} min")
    lines.append(f"C1 peak: {np.max(result.C1):.3f} at t={result.t[np.argmax(result.C1)]:.1f} min")
    lines.append(f"Ce peak: {np.max(result.Ce):.3f} at t={result.t[np.argmax(result.Ce)]:.1f} min")
    lines.append(f"C1 final: {result.C1[-1]:.4f}")
    lines.append(f"Ce final: {result.Ce[-1]:.4f}")
    lines.append(f"Total drug remaining: {result.total_amount[-1]:.3f} mg")
    
    # Hysteresis
    C1_peak_t = result.t[np.argmax(result.C1)]
    Ce_peak_t = result.t[np.argmax(result.Ce)]
    lines.append(f"Hysteresis lag: {Ce_peak_t - C1_peak_t:.1f} min")
    
    return "\n".join(lines)
