import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Layer 1: Formal Safety Constraints — Index & Summary

This module provides a unified view of all formally verified properties
for the Anesthesia World Model Layer 1 safety system.

## Coverage (as of 2026-03-21)

### PK Models (Pharmacokinetics — drug distribution)
| Experiment | Drug | Model | Theorems |
|-----------|------|-------|----------|
| 001 | Propofol | 1-compartment bolus | 3 |
| 002 | Propofol | 2-compartment (Marsh) | 16 |
| 003 | Remifentanil | 3-compartment (Minto) | 16 |
| 004 | Both | Continuous infusion | 14 |
| 009 | Propofol | Schnider (covariate-dependent) | 22 |
| 011 | Propofol | Eleveld allometric (broadest) | 16 |

### PD Models (Pharmacodynamics — drug effect)
| Experiment | Topic | Theorems |
|-----------|-------|----------|
| 005 | Effect-site boundedness | 11 |
| 008 | Drug interaction (Minto response surface) | 12 |
| 013 | Hemodynamic response (MAP depression) | 10 |
| 014 | BIS prediction (depth of anesthesia) | 10 |

### Safety & Composition
| Experiment | Topic | Theorems |
|-----------|-------|----------|
| 006 | TCI safety envelope | 10 |
| 007 | Context-sensitive half-time | 11 |
| 010 | Covariate validity predicates | 8 |
| 012 | Full TIVA pipeline composition | 10 |

### Total: 170 theorems/lemmas, 0 sorry, 14 experiments

## Key Safety Invariants (World Model Layer 1)

1. **therapeutic_window_invariance** (SafetyEnvelope)
   - If C₁ ∈ [lo, hi], then Ce converges to [lo, hi]

2. **monotone_control** (SafetyEnvelope)
   - Increasing C₁ → increasing Ce (eventually)

3. **Ce_no_overshoot** (EffectSiteBoundedness)
   - Ce never exceeds sup(C₁) — no paradoxical peak

4. **mass_conservation** (TwoCompartment, ThreeCompartment, Eleveld)
   - Total drug only decreases by elimination

5. **eigenvalues_all_positive** (ThreeCompartment)
   - System is asymptotically stable — drug always clears

6. **steady_state_concentration** (ContinuousInfusion, Eleveld)
   - C₁ss = R / CL₁, invariant under allometric scaling

7. **synergy_lowers_ec50** (DrugInteraction)
   - Propofol + remifentanil need less of each

8. **model_subsumption** (CovariateValidity)
   - Marsh ⊂ Eleveld, Schnider ⊂ Eleveld, Minto ⊂ Eleveld

9. **pipeline_safety_envelope** (TIVAPipeline)
   - End-to-end: 0 ≤ E ≤ Emax for all valid TIVA states

10. **predicted_MAP_pos** (Hemodynamics)
    - MAP > 0 always; floor = MAP₀ × (1 - Emax)

11. **propofol_decreases_BIS** (BISPrediction)
    - Any propofol → BIS↓; monotone in concentration

12. **BIS_threshold_bounds_effect** (BISPrediction)
    - "Keep BIS ≥ 40" → bounded drug effect

## Known Gaps
- [ ] Trajectory-level Ce boundedness (needs ODE comparison principle / Gronwall)
- [ ] Formal connection to Gymnasium environment spec
- [ ] Neuromuscular blockade (rocuronium/sugammadex) model
- [ ] Temperature-dependent PK (hypothermia during long surgery)
-/

-- This file is documentation only. Individual modules are imported separately
-- to keep build dependencies minimal.
--
-- Import any specific module as needed:
--   import NsforgeLean4Bridge        -- Exp 001: Propofol bolus
--   import TwoCompartment            -- Exp 002: Two-compartment Marsh
--   import ThreeCompartment          -- Exp 003: Three-compartment Minto
--   import ContinuousInfusion        -- Exp 004: Continuous infusion
--   import EffectSiteBoundedness     -- Exp 005: Effect-site bounds
--   import SafetyEnvelope            -- Exp 006: TCI safety envelope
--   import CSHT                      -- Exp 007: Context-sensitive half-time
--   import DrugInteraction           -- Exp 008: Drug interaction surface
--   import Schnider                  -- Exp 009: Schnider propofol model
--   import CovariateValidity         -- Exp 010: Covariate validity
--   import Eleveld                   -- Exp 011: Eleveld allometric model
--   import TIVAPipeline              -- Exp 012: Full TIVA pipeline
--   import Hemodynamics              -- Exp 013: Hemodynamic response
--   import BISPrediction             -- Exp 014: BIS prediction
