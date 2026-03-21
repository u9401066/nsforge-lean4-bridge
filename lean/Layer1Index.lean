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

### PD Models (Pharmacodynamics — drug effect)
| Experiment | Topic | Theorems |
|-----------|-------|----------|
| 005 | Effect-site boundedness | 11 |
| 008 | Drug interaction (Minto response surface) | 12 |

### Safety Properties
| Experiment | Topic | Theorems |
|-----------|-------|----------|
| 006 | TCI safety envelope | 10 |
| 007 | Context-sensitive half-time | 11 |
| 010 | Covariate validity predicates | 8 |

### Total: 123 theorems/lemmas, 0 sorry

## Key Safety Invariants (World Model Layer 1)

1. **therapeutic_window_invariance** (SafetyEnvelope)
   - If C₁ ∈ [lo, hi], then Ce converges to [lo, hi]

2. **monotone_control** (SafetyEnvelope)
   - Increasing C₁ → increasing Ce (eventually)

3. **Ce_no_overshoot** (EffectSiteBoundedness)
   - Ce never exceeds sup(C₁) — no paradoxical peak

4. **mass_conservation** (TwoCompartment, ThreeCompartment)
   - Total drug only decreases by elimination — no drug appears from nowhere

5. **eigenvalues_all_positive** (ThreeCompartment)
   - System is asymptotically stable — drug always clears

6. **steady_state_concentration** (ContinuousInfusion)
   - C₁ss = R / (k₁₀ × V₁) regardless of compartment count

7. **synergy_lowers_ec50** (DrugInteraction)
   - Propofol + remifentanil need less of each — formally verified

8. **model_subsumption** (CovariateValidity)
   - Marsh ⊂ Eleveld, Schnider ⊂ Eleveld, Minto ⊂ Eleveld

## Missing (Known Gaps)
- [ ] Trajectory-level Ce boundedness (needs ODE comparison principle / Gronwall)
- [ ] Eleveld model formalization (broadest population model)
- [ ] Drug interaction + PK composition (full TIVA pipeline)
- [ ] Hemodynamic model (BP/HR response to drugs)
- [ ] Formal connection to Gymnasium environment spec
-/

-- This file is documentation only. Individual modules are imported separately
-- to keep build dependencies minimal.
--
-- Import any specific module as needed:
--   import NsforgeLean4Bridge        -- Exp 001
--   import TwoCompartment            -- Exp 002
--   import ThreeCompartment          -- Exp 003
--   import ContinuousInfusion        -- Exp 004
--   import EffectSiteBoundedness     -- Exp 005
--   import SafetyEnvelope            -- Exp 006
--   import CSHT                      -- Exp 007
--   import DrugInteraction           -- Exp 008
--   import Schnider                  -- Exp 009
--   import CovariateValidity         -- Exp 010
