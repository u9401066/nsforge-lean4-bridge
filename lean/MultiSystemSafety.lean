import Mathlib.Tactic

/-!
# Experiment 021: Multi-System Safety Composition

The capstone: compose safety properties across ALL physiological systems
into a unified patient safety predicate.

## Clinical Context
Anesthesia safety requires SIMULTANEOUS monitoring of:
1. Hypnosis (BIS 40-60)
2. Analgesia (adequate, no awareness)
3. Hemodynamics (MAP > 60 mmHg)
4. Neuromuscular (TOF for surgical relaxation)
5. Ventilation (SpO₂ > 95%, EtCO₂ 35-45)
6. Temperature (T ≥ 36°C)
7. Fluid balance (adequate volume)

A patient is "safe" only when ALL systems are within bounds.
-/

-- ============================================================
-- Subsystem Safety Predicates
-- ============================================================

/-- Hypnosis: BIS in target range -/
def hypnosisSafe (BIS : ℝ) : Prop := 40 ≤ BIS ∧ BIS ≤ 60

/-- Hemodynamics: MAP above critical threshold -/
def hemoSafe (MAP : ℝ) : Prop := MAP > 60

/-- Ventilation: SpO₂ and EtCO₂ in range -/
def ventSafe (SpO₂ EtCO₂ : ℝ) : Prop := SpO₂ > 95 ∧ 35 ≤ EtCO₂ ∧ EtCO₂ ≤ 45

/-- Temperature: normothermia -/
def tempSafe (T : ℝ) : Prop := T ≥ 36

/-- Neuromuscular: adequate blockade for surgery -/
def nmbAdequate (TOF : ℝ) : Prop := TOF ≤ 0.1

/-- Fluid: no critical hypovolemia -/
def fluidSafe (V₁ V₁₀ : ℝ) : Prop := V₁ ≥ V₁₀ * 0.8

/-- Master safety predicate: patient is safe for surgery -/
def patientSafe (BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ) : Prop :=
  hypnosisSafe BIS ∧ hemoSafe MAP ∧ ventSafe SpO₂ EtCO₂ ∧
  tempSafe T ∧ nmbAdequate TOF ∧ fluidSafe V₁ V₁₀

-- ============================================================
-- Theorem 1: Safety is conjunctive (any failure breaks it)
-- ============================================================

theorem hypnosis_failure_breaks_safety
    (MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ) (BIS : ℝ) (hBIS : BIS < 40) :
    ¬ patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ := by
  intro ⟨⟨hlo, _⟩, _⟩
  linarith

-- ============================================================
-- Theorem 2: Hemodynamic failure breaks safety
-- ============================================================

theorem hemo_failure_breaks_safety
    (BIS SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ) (MAP : ℝ) (hMAP : MAP ≤ 60) :
    ¬ patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ := by
  intro ⟨_, hM, _⟩
  unfold hemoSafe at hM
  linarith

-- ============================================================
-- Theorem 3: Ventilation failure breaks safety
-- ============================================================

theorem vent_failure_breaks_safety
    (BIS MAP EtCO₂ T TOF V₁ V₁₀ : ℝ) (SpO₂ : ℝ) (hSpO₂ : SpO₂ ≤ 95) :
    ¬ patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ := by
  intro ⟨_, _, ⟨hS, _⟩, _⟩
  linarith

-- ============================================================
-- Theorem 4: Hypothermia breaks safety
-- ============================================================

theorem hypothermia_breaks_safety
    (BIS MAP SpO₂ EtCO₂ TOF V₁ V₁₀ : ℝ) (T : ℝ) (hT : T < 36) :
    ¬ patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ := by
  intro ⟨_, _, _, hTemp, _⟩
  unfold tempSafe at hTemp
  linarith

-- ============================================================
-- Theorem 5: Safety implies each subsystem is safe
-- ============================================================

theorem safe_implies_hypnosis (BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ)
    (h : patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀) :
    hypnosisSafe BIS := h.1

theorem safe_implies_hemo (BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ)
    (h : patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀) :
    hemoSafe MAP := h.2.1

theorem safe_implies_vent (BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ)
    (h : patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀) :
    ventSafe SpO₂ EtCO₂ := h.2.2.1

-- ============================================================
-- Theorem 8: Safety composition (if all safe, then patient safe)
-- ============================================================

theorem compose_safety (BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ)
    (h1 : hypnosisSafe BIS) (h2 : hemoSafe MAP) (h3 : ventSafe SpO₂ EtCO₂)
    (h4 : tempSafe T) (h5 : nmbAdequate TOF) (h6 : fluidSafe V₁ V₁₀) :
    patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ :=
  ⟨h1, h2, h3, h4, h5, h6⟩

-- ============================================================
-- Theorem 9: Safe patient has MAP > 60
-- ============================================================

theorem safe_MAP_bound (BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ)
    (h : patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀) :
    MAP > 60 := h.2.1

-- ============================================================
-- Theorem 10: Safe patient has bounded BIS
-- ============================================================

theorem safe_BIS_in_range (BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ)
    (h : patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀) :
    40 ≤ BIS ∧ BIS ≤ 60 := h.1

-- ============================================================
-- Theorem 11: Number of subsystems (decidability helper)
-- ============================================================

/-- Extubation readiness: stricter than surgical safety -/
def readyForExtubation (BIS MAP SpO₂ EtCO₂ T TOF : ℝ) : Prop :=
  BIS > 70 ∧ MAP > 65 ∧ SpO₂ > 95 ∧ 35 ≤ EtCO₂ ∧ EtCO₂ ≤ 45 ∧
  T ≥ 36 ∧ TOF ≥ 0.9

/-- Surgical safety and extubation readiness are mutually exclusive
    on the BIS axis: BIS ∈ [40,60] for surgery vs BIS > 70 for extubation -/
theorem surgery_vs_extubation (BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀ : ℝ)
    (hSurg : patientSafe BIS MAP SpO₂ EtCO₂ T TOF V₁ V₁₀)
    (hExt : readyForExtubation BIS MAP SpO₂ EtCO₂ T TOF) : False := by
  have hBIS_hi : BIS ≤ 60 := hSurg.1.2
  have hBIS_lo : BIS > 70 := hExt.1
  linarith
