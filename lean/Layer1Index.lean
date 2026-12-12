import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Layer 1: Formal Safety Constraints — Index & Summary

This module provides a unified view of all formally verified properties
for the Anesthesia World Model Layer 1 safety system.

## Coverage (as of 2026-03-22)

### PK Models (Pharmacokinetics — drug distribution)
| Experiment | Drug | Model | Theorems |
|-----------|------|-------|----------|
| 001 | Propofol | 1-compartment bolus | 3 |
| 002 | Propofol | 2-compartment (Marsh) | 16 |
| 003 | Remifentanil | 3-compartment (Minto) | 16 |
| 004 | Both | Continuous infusion | 14 |
| 009 | Propofol | Schnider (covariate-dependent) | 31 |
| 011 | Propofol | Eleveld allometric (broadest) | 16 |
| 022 | Rocuronium | Rocuronium PK | 10 |
| 023 | Remifentanil | Remifentanil PK (extended) | 10 |
| 027 | General | Age-dependent PK changes | 10 |

### PD Models (Pharmacodynamics — drug effect)
| Experiment | Topic | Theorems |
|-----------|-------|----------|
| 005 | Effect-site boundedness | 9 |
| 008 | Drug interaction (Minto response surface) | 12 |
| 013 | Hemodynamic response (MAP depression) | 10 |
| 014 | BIS prediction (depth of anesthesia) | 10 |
| 015 | Neuromuscular blockade | 12 |
| 020 | Eleveld PD (BIS, age-dependent C50/delay) | 21 |
| 034 | Nociception | 10 |

### Safety & Composition
| Experiment | Topic | Theorems |
|-----------|-------|----------|
| 006 | TCI safety envelope | 8 |
| 007 | Context-sensitive half-time | 11 |
| 010 | Covariate validity predicates | 8 |
| 012 | Full TIVA pipeline composition | 10 |
| 016 | State-action space formalization | 12 |
| 017 | Alarm logic | 10 |
| 021 | Multi-system safety | 11 |
| 026 | TCI controller properties | 10 |
| 035 | Dosing regimen safety | 10 |

### Physiology Models
| Experiment | Topic | Theorems |
|-----------|-------|----------|
| 018 | Ventilation | 9 |
| 019 | Temperature | 10 |
| 028 | Cardiac output / drug distribution | 10 |
| 029 | Protein binding | 10 |
| 031 | Hepatic extraction | 10 |
| 032 | Enzyme kinetics | 10 |
| 033 | Volatile anesthetic | 10 |
| 039 | Fluid kinetics | 10 |
| HemoConservation | Hemodynamic conservation laws | 25 |

### Clinical Models
| Experiment | Topic | Theorems |
|-----------|-------|----------|
| 020 | Fluid kinetics (original) | 10 |
| 024 | Renal adjustment | 10 |
| 025 | Obesity dosing | 10 |
| 036 | Pharmacogenomics | 10 |
| 037 | Acid-base | 10 |
| 038 | Coagulation | 10 |
| 040 | Awareness | 10 |
| 041 | Emergence | 10 |
| 042 | Local anesthetic | 11 |
| 043 | Fluid & electrolyte | 10 |
| 044 | Blood gas | 10 |
| 045 | Thermoregulation | 10 |
| 046 | PONV | 10 |
| 047 | Malignant hyperthermia | 10 |

### Total: 535 theorems/lemmas, 0 sorry, 47 modules

## Key Safety Invariants (World Model Layer 1)

1. **therapeutic_window_invariance** (SafetyEnvelope)
   - If C₁ ∈ [lo, hi], then Ce converges to [lo, hi]

2. **monotone_control** (SafetyEnvelope)
   - Increasing C₁ → increasing Ce (eventually)

3. **effectsite_no_overshoot** (EffectSiteBoundedness)
   - Ce > C₁ implies a negative derivative. Trajectory bounds remain open.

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

10. **predicted_MAP_pos** (Hemodynamics, HemoConservation)
    - MAP > 0 always; MAP = HR × SV × TPR

11. **propofol_decreases_BIS** (BISPrediction, EleveldPD)
    - Any propofol → BIS↓; monotone in concentration

12. **elderly_deeper_anesthesia** (EleveldPD)
    - Age↑ → C50↓ → same Ce gives lower BIS

13. **BIS_bounds** (EleveldPD)
    - BIS always > 0 and ≤ E₀ — cannot go out of clinical range

14. **hemo_conservation** (HemoConservation)
    - MAP, CO algebraic identities and monotonicity in HR/SV/TPR

## Known Gaps
- [ ] Trajectory-level Ce boundedness (needs ODE comparison principle / Gronwall)
- [ ] Formal connection to Gymnasium environment spec
- [ ] Drug interaction Bouillon model (propofol + remi on BIS)
- [ ] V2 TCI data pipeline formal spec
- [ ] ⚠️ Pending: project team clinical review of all 47 experiments (model assumptions audit)
-/

-- This file is documentation only. Individual modules are imported separately
-- to keep build dependencies minimal.
