import Lake
open Lake DSL

package nsforge_lean4_bridge where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib NsforgeLean4Bridge where
  srcDir := "lean"
  roots := #[`NsforgeLean4Bridge, `TwoCompartment, `ThreeCompartment, `ContinuousInfusion, `EffectSiteBoundedness, `SafetyEnvelope, `CSHT, `DrugInteraction, `Schnider, `CovariateValidity, `Layer1Index, `Eleveld, `TIVAPipeline, `Hemodynamics, `BISPrediction, `NMB, `StateAction, `AlarmLogic, `Ventilation, `Temperature, `FluidKinetics, `MultiSystemSafety, `RocuroniumPK, `RemifentanilPK, `RenalAdjustment, `ObesityDosing, `TCI, `AgePK, `CardiacOutput, `ProteinBinding, `HepaticExtraction, `EnzymeKinetics, `VolatileAnesthetic, `Nociception, `DosingRegimen, `HemoConservation, `EleveldPD, `Pharmacogenomics, `AcidBase, `Coagulation, `FluidKinetics, `Awareness, `Emergence, `LocalAnesthetic, `FluidElectrolyte, `BloodGas, `Thermoregulation, `PONV, `MH, `Stability, `Convolution, `FluidCompartment, `EnzymeKinetics, `ReceptorBinding, `BayesianTDM, `PopulationPK, `TransitCompartment, `SteadyState, `TCImath, `Redistribution, `VolumeDistribution, `OrganClearance, `EffectSite, `Hysteresis, `PopPK, `Bioavailability, `DrugStability, `AllometricScaling, `Pharmacovigilance, `Tolerance, `TransitAbsorption, `ScalingLaws, `PartitionCoeff, `NonlinearElim, `VdRelationships, `MRT, `FlipFlop, `EnantiomerPK, `BatemanAdvanced, `ClearanceAdditivity, `AccumulationIndex, `PlasmaEffectLag, `PKSuperposition, `TransitTime, `WagnerNelson, `DoseLinearity, `NLMEStructure, `TwoCompAnalytical, `MomentAnalysis, `Chronopharmacology, `DDIQuantification, `TherapeuticWindow, `InterspeciesScaling, `BayesianDoseIndividualization, `TMDD, `EnterohepaticRecirculation, `Deconvolution, `PediatricMaturation, `GeriatricPK, `PregnancyPK, `GeneticPolymorphism, `CircadianDrugExposure, `TissuePartition, `ProdrugActivation, `FlowLimitedDist, `NonparametricPK, `IndirectResponse, `SignalTransduction, `PKModelSelection, `OptimalSamplingDesign, `CovariateModelBuilding, `AbsorptionRateEstimation, `MultiAnalytePK, `TimeVaryingClearance, `PerioperativePK, `AntimicrobialPKPD, `DoseResponseSurface, `PharmacovigilanceSignalDetection, `OrganOnChipPKScaling, `PediatricMaturationFunctions, `ContinuousInfusionOptimization, `DrugDiseaseInteraction, `ExtremesOfWeight, `TherapeuticDrugMonitoring, `MultiDrugResistanceEfflux, `DrugFormulationBiopharmaceutics, `PediatricDoseScaling, `ProdrugActivationKinetics, `CYPInhibition, `OrganImpairmentDoseAdjustment, `AbsorptionVsElimination, `PKVariability, `MetaboliteKinetics, `TMDDAdvanced, `CYPInduction, `PhysiologicalScalingLaws, `MomentGeneratingFunctionsPK, `StochasticDiffEqPK, `DeconvolutionInputRate, `MixtureModels, `DelayDifferentialPK, `FractionalPK, `InformationTheoryDrugDesign, `LyapunovPKStability, `OptimalControlDosing, `OperatorSemigroupTheory, `ConvexOptimizationTCI, `FokkerPlanckPK]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.28.0"
