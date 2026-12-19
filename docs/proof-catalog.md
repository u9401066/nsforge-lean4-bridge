# Lean 證明清冊

Lean 4.36.0。17 / 166 個模組有當前報告，447 項已驗，1804 項待驗。

pending 僅列原始碼短名，未取得當前工具鏈的證明報告。重名分析只包含已有報告的模組。

[逐條清單](proofs.tsv) · [缺口、判準與重驗](proof-gaps.md)

逐檔檢查。數量包含 private 輔助定理，排除 Lean 自動產生的結構投影。通過表示在所列前提下成立。臨床適用性須另行審查。

## 架構與流程

**報告如何進入清冊**

```mermaid
flowchart LR
    N1["Lean 模組"] --> N2["版本與雜湊比對"]
    N2 --> N3["當前報告"]
    N2 --> N4["待重驗清單"]
```

**分辨同名與等價**

```mermaid
flowchart LR
    N1["找出同名宣告"] --> N2["核對模組與完整名稱"] --> N3["比對型別和量詞"] --> N4["決定能否重用"]
```

### 操作畫面

查詢既有 TSV，區分已驗與待驗，另列 Windkessel 具名宣告。

![查詢既有 TSV，區分已驗與待驗，另列 Windkessel 具名宣告](screenshots/proofs.png)

Audit context SHA-256: 1501858275ab4a700a479230ab50b65efe05d70617639878c5341297a9bbbe7a

## 識別性與觀測設計

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [AbsorptionRateEstimation](../lean/AbsorptionRateEstimation.lean) | pending / 12 | `c3a5e8bb7cb36dc0e0d6570e04b5f216dc33f263fde36938c7425431d52e00c1` |
| [AbsorptionVsElimination](../lean/AbsorptionVsElimination.lean) | pending / 12 | `f26b41f137c64661c728161ab8a580e70e7864d05f55947953cf333944a6fd19` |
| [ClearanceIdentifiability](../lean/ClearanceIdentifiability.lean) | pending / 4 | `95073d83b93b7a20e9f538a420159851d7588fb757c0a08a29cbbdb86e480806` |
| [Deconvolution](../lean/Deconvolution.lean) | pending / 12 | `186db0d62364d35a2c414b35d0bbc17288b3f9f86ee036b771bfdca7ae3c6f30` |
| [DeconvolutionInputRate](../lean/DeconvolutionInputRate.lean) | pending / 12 | `8e9dab84e0bc34ae3b359f5dc705bff5d802d1680c12e55ec844995ff713df46` |
| [FlipFlop](../lean/FlipFlop.lean) | pending / 12 | `44dc014fe4323b4c7c222e9d50b331eca6cb8d7ee7988b07bce1a87755454dae` |
| [OptimalSamplingDesign](../lean/OptimalSamplingDesign.lean) | pending / 14 | `ed8da11480772f85ae7c822379d7b12842e357cc9f4a1007a411ea3495576777` |
| [WagnerNelson](../lean/WagnerNelson.lean) | pending / 12 | `c16acbc9488f6b961733648f30887553f069b6e5cee918e5a541e1a26c9dbeef` |

## 藥動學基礎與房室

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [AccumulationIndex](../lean/AccumulationIndex.lean) | pending / 13 | `19ea951e19ab3e184b27cb6e8d0f425374ca50735f8e9864b10bbf2c22215236` |
| [Convolution](../lean/Convolution.lean) | 18 / 18 | `2edb3f4caf9eb155879de4001bd979b68ea67d9a6f524a87f90a417df55fcc8b` |
| [DoseLinearity](../lean/DoseLinearity.lean) | pending / 12 | `81f05e0faf396419acf1ab0edd774f1f40f2297bf5b7a281adb954bf01bf5a53` |
| [MRT](../lean/MRT.lean) | pending / 12 | `4c2cdfa2ce5c3b3e8c2e8ff9aa3e7a15fc50ece97bbd1f8fb8a9bb47315f36ab` |
| [MomentAnalysis](../lean/MomentAnalysis.lean) | pending / 12 | `0a50094dd4b8974d9b757513553465a610829c26e03b98bb879122122dd9e625` |
| [MultiAnalytePK](../lean/MultiAnalytePK.lean) | pending / 13 | `18ea2b7233c96f8aa30cb9959f85423706873403806d6633f0796eb5d010bc6f` |
| [NsforgeLean4Bridge](../lean/NsforgeLean4Bridge.lean) | pending / 3 | `f3b822d3c470e73b3dbe631af9dfdce552c94950305f053900fe0a3839f1a850` |
| [PBPKModel](../lean/PBPKModel.lean) | pending / 12 | `d8ba3f063a45d48920e961c605bf697328045cf63decd423ba1e493fa54a5628` |
| [PKSuperposition](../lean/PKSuperposition.lean) | pending / 12 | `c3dda7f575d1e3ca565d8974e4ccee0fdb87425c4cbf066f5eaba0d130e5ec8c` |
| [PerioperativePK](../lean/PerioperativePK.lean) | pending / 12 | `f10b9952b57a1ad0e3cbde4036decb64d7372b92327b20fc35942b5fcb4ef779` |
| [PhysiologicalPK](../lean/PhysiologicalPK.lean) | pending / 18 | `db9ca6461b91a1bfe24de8c2898be17e077d47da040533ae10eada1e3d4516fa` |
| [PlasmaEffectLag](../lean/PlasmaEffectLag.lean) | pending / 13 | `41a9a77771d97729da214ef672dd417443486225e828272cf8a3d401e73856bb` |
| [Redistribution](../lean/Redistribution.lean) | pending / 12 | `7379493da7ccb42eb7d5736e69624046e776538728399340b9dac8932749fdf6` |
| [SteadyState](../lean/SteadyState.lean) | pending / 12 | `bcde5ccf84383e49cf4803bf41f382fec14f36c02686378aade1a6ca1b69fb00` |
| [ThreeCompartment](../lean/ThreeCompartment.lean) | pending / 29 | `0310e7c341cfb31de0d1ac37c1663ef3452398a3bf2103e37eceeca13651270e` |
| [TransitTime](../lean/TransitTime.lean) | pending / 12 | `7ead2b9f585414650cc5b778d8e01c54aff266869f9a68921c3074689c4fac3c` |
| [TwoCompAnalytical](../lean/TwoCompAnalytical.lean) | 17 / 17 | `2bf1fc3e1bf24da16fa0aaf4e07526a79ff14a9b1189d1b3b9ac2a477da0ca2a` |
| [TwoCompartment](../lean/TwoCompartment.lean) | pending / 16 | `323d22b47f4152ed653a255194cbda89f9b346cefc644370a7e1d76c193e57a1` |

## 吸收、製劑與分布

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [BatemanAdvanced](../lean/BatemanAdvanced.lean) | pending / 12 | `701f82494c6ae0c256b1afd6d45cc1527a22c77e16fffe6505aaf560a127dbba` |
| [Bioavailability](../lean/Bioavailability.lean) | pending / 14 | `4ad4fd018d2082008e69ef1c37fd443b7d2f14d75ea27382da927691cfd28c24` |
| [DrugFormulationBiopharmaceutics](../lean/DrugFormulationBiopharmaceutics.lean) | pending / 12 | `9eb7142a36251df33787331a59dba002dc6a875512b862ae44533537e97044a9` |
| [DrugReleaseKinetics](../lean/DrugReleaseKinetics.lean) | pending / 12 | `83a49b5578d42fd1164b770b0677ab869236a8837eff24dc79abfc7a2306f7c4` |
| [DrugStability](../lean/DrugStability.lean) | pending / 13 | `a15e4b136d532ed6e249aba67a298d7806049863180bd20003272af63ffc2fc3` |
| [EnterohepaticRecirculation](../lean/EnterohepaticRecirculation.lean) | pending / 12 | `cde0010a32c8916bbac49a406fb5269f1c085854f251c693650d78b33d3e01ef` |
| [FlowLimitedDist](../lean/FlowLimitedDist.lean) | pending / 12 | `fa9944b9dd2bd54f1540708a60119a080c9ee86c2efb80d9c8d0f8fb2106ea1c` |
| [IVIVC](../lean/IVIVC.lean) | pending / 12 | `e9bb901ab350f7482c79760769d6bb8b0e44685eb82f4590ba050fe1a409c1d0` |
| [MultiDrugResistanceEfflux](../lean/MultiDrugResistanceEfflux.lean) | pending / 12 | `5308c6f5f500e22706079d7772e030dc2af4816a95f1e56a6ceaecd498c87b7b` |
| [PartitionCoeff](../lean/PartitionCoeff.lean) | pending / 12 | `75dad00bc65130357d998e256823249bf2941973d34dcc025d2dba1d60511118` |
| [ProteinBinding](../lean/ProteinBinding.lean) | pending / 10 | `3e9fb5615ace61107d1b53f0dde7be6be849e64e961107f33c2894de28cea56f` |
| [TissuePartition](../lean/TissuePartition.lean) | pending / 12 | `08d255201f862b8cd073901346853e06e4a53b0d4c1fa3a59a68167e6695f38a` |
| [TransitAbsorption](../lean/TransitAbsorption.lean) | pending / 10 | `8e6b7e9344ff1b3241226b8c456dd2ab8e5878e6f96476ea5f6671c8c60e2e73` |
| [TransitCompartment](../lean/TransitCompartment.lean) | pending / 12 | `ed4be15920b5d79f10b8436d9eae2beb53b65704f81fbb0c72e56f31116ebb23` |
| [TransitCompartmentAbsorption](../lean/TransitCompartmentAbsorption.lean) | pending / 16 | `83274f3f987775ce5166ff21ff9c53bbaf22a9bd35d4d226ac7c7d9cd05d56f1` |
| [VdRelationships](../lean/VdRelationships.lean) | pending / 12 | `c2ef2f35e966e6cc436850de9a0a595e07d2907a010498f3702551dc0b853a68` |
| [VolumeDistribution](../lean/VolumeDistribution.lean) | pending / 12 | `621ce0bbb4726f6fe7e217b3d3c622d48c401442f10f5bcb6e21c7f644d56895` |

## 代謝、交互作用與清除

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [CYPInduction](../lean/CYPInduction.lean) | pending / 12 | `436167a9dd308b4aaf6b0305fb1af83a20343c07f5e17850cec8918ff415d109` |
| [CYPInhibition](../lean/CYPInhibition.lean) | 11 / 11 | `c27b435433b4b1490e33b9541adbf33386637a570cc8e8cb1c2cdeb2023138f4` |
| [Chronopharmacology](../lean/Chronopharmacology.lean) | pending / 12 | `4ea15fb4749dc3103600a3fbd4725207d6c3119c352fa2a49dacfc62cc456135` |
| [CircadianDrugExposure](../lean/CircadianDrugExposure.lean) | pending / 12 | `68870be6a1457ea6c2363fc1da3b63334b32e62d9a1c91db9f8626cfb7d72afb` |
| [ClearanceAdditivity](../lean/ClearanceAdditivity.lean) | pending / 17 | `26446fed5a256f9dd6ba9751ab489b0b25e2b9bc16e2a68b47865e7dca4aca98` |
| [DDIQuantification](../lean/DDIQuantification.lean) | pending / 12 | `349dce7e21c0b5f58bd8b08eb9b2c8fdff879ca83d7f07a6d57aca23cc82523d` |
| [DrugDiseaseInteraction](../lean/DrugDiseaseInteraction.lean) | pending / 12 | `64c3a6de8b60eb2d99cc1752fdae9290a43138bb3a84cf2e17ef2354a57c5557` |
| [DrugInteraction](../lean/DrugInteraction.lean) | pending / 12 | `30b4204cc8468abf5944eed16f8b29d517bb88eb6bf5a1e07051465250e6fa56` |
| [EnantiomerPK](../lean/EnantiomerPK.lean) | pending / 12 | `32d5757e1859e39c43b3dcd8363103941502578cab49063f0d8e91903870f279` |
| [EnzymeKinetics](../lean/EnzymeKinetics.lean) | pending / 12 | `76623ff72f4babc2e4378e45359a9ff4a3ac84715da5f9fc5361b9d3d1bd91d6` |
| [HepaticExtraction](../lean/HepaticExtraction.lean) | pending / 12 | `a17239d47439496b8e56297437657594891434150b3e398a4e5080ecfc3a38a6` |
| [MetaboliteKinetics](../lean/MetaboliteKinetics.lean) | pending / 13 | `a1257e0f61b57e4b6e979e41256434ee70d1239f08927513e734a66a6f13c5a6` |
| [NonlinearElim](../lean/NonlinearElim.lean) | pending / 12 | `4536728bb10b4ccaae4275a3287c14ee35fcb537c220321a67056e1aab9e5603` |
| [OrganClearance](../lean/OrganClearance.lean) | pending / 13 | `df9d8f65656b2e98fb2a650591759416c5b707d36441d5697f558d2a0cebc3b2` |
| [ProdrugActivation](../lean/ProdrugActivation.lean) | pending / 12 | `6a06ab2b107364a9f5f359d650657a698c28eb002ca8e96c6a388d0478aa5070` |
| [ProdrugActivationKinetics](../lean/ProdrugActivationKinetics.lean) | pending / 12 | `3777015b5904cd21486e9530e9100022d212d3feae145388cf9a186b48551fa2` |
| [StereoselectivePK](../lean/StereoselectivePK.lean) | pending / 12 | `1fce7140171a322f756038f5ef28b2c7c7abb5f884ef62d7c7fb68be90704a1d` |
| [TMDD](../lean/TMDD.lean) | pending / 13 | `ff06e1f7ac077e66fedf92acd2ac2dbb15b4db15ef9cb080252b209b6bf70056` |
| [TMDDAdvanced](../lean/TMDDAdvanced.lean) | pending / 13 | `81eb0b2dd4de5ccc6ca45675f8a841269297d31985c7423e012c9f958169277e` |
| [TimeVaryingClearance](../lean/TimeVaryingClearance.lean) | pending / 12 | `dd732d25300eba51c3d9c58ce2ff0cdb803307e654a8238c69748db18b1f3404` |

## 族群、共變量與外推

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [AgePK](../lean/AgePK.lean) | pending / 10 | `117e47ceab753dfee59fe623a2e93b7bbcd34885153b68c79ddaa91c932f6217` |
| [AllometricScaling](../lean/AllometricScaling.lean) | pending / 10 | `13c1a39452ada1b7bbc8c5147194ee981796fdd2f00e0e42aad2b97c8d0a92e1` |
| [CovariateModelBuilding](../lean/CovariateModelBuilding.lean) | pending / 12 | `d25e82135902ad188f75e264bcf33ee865d8703ddebe4ff00fbb438162db6d86` |
| [CovariateValidity](../lean/CovariateValidity.lean) | pending / 8 | `6ddcc7f75596f02dcea0aa056cb442a12f33b5e2c6305e186128ff4b61d4f242` |
| [ExtremesOfWeight](../lean/ExtremesOfWeight.lean) | pending / 12 | `3ecdcd473e7602a861fd088049f7f9ed0d4cfa04685e9b95d67881341df4d870` |
| [GeneticPolymorphism](../lean/GeneticPolymorphism.lean) | pending / 12 | `a499840259b4d4f8994e2273500b6eef2678642a4865fce6fde45eb6c9027611` |
| [GeriatricPK](../lean/GeriatricPK.lean) | pending / 12 | `81a13e2770a543caeb985c481c52cb782ae34036d95890f32fe481a50518c6f5` |
| [InterspeciesScaling](../lean/InterspeciesScaling.lean) | pending / 12 | `807b72e026f0bbdf9cfd2ed0ec2082f9cff3bc839b28d3500cfa42779366e5bc` |
| [ObesityDosing](../lean/ObesityDosing.lean) | pending / 15 | `2402624f76b475f63753726b3fc61d63bdb40b2c8ae368b7d4142ef7c7b6b1b2` |
| [OrganImpairmentDoseAdjustment](../lean/OrganImpairmentDoseAdjustment.lean) | pending / 11 | `fc8c6c606399847594f0573e379e0d56e1117698743d9c940478a35951286a97` |
| [OrganOnChipPKScaling](../lean/OrganOnChipPKScaling.lean) | pending / 13 | `8d18a8b674e976d95341b12564390c7babccb7f0b42c207c6e42c21ec12b5fb7` |
| [PediatricDoseScaling](../lean/PediatricDoseScaling.lean) | pending / 14 | `0595219af34bfe428ff4277b89996d7e37cf2164cdbafa67939bd484468fc1a9` |
| [PediatricMaturation](../lean/PediatricMaturation.lean) | pending / 12 | `868e30c5752bc0e362c4be4da35fce49d27698b0d5f8f81cbfa43409fe9a052b` |
| [PediatricMaturationFunctions](../lean/PediatricMaturationFunctions.lean) | pending / 13 | `e97f8ef234c1f06b406905a0c71c20b238dbd8e06e2720adb449523ea15ba193` |
| [Pharmacogenomics](../lean/Pharmacogenomics.lean) | pending / 10 | `42eea7536e702a87613ae5aa5c7aeadc1fcaba6eee1240e76437fbce546667e4` |
| [PhysiologicalScalingLaws](../lean/PhysiologicalScalingLaws.lean) | pending / 12 | `939a93a06c7d8a718092c5907c8290af9a21cb81ff635a61633a0fe3a67d3413` |
| [PregnancyPK](../lean/PregnancyPK.lean) | pending / 12 | `1f6d444350eefaebce08bf02cce9b322bb72ae98bca7a9d527f4c873350f1709` |
| [RenalAdjustment](../lean/RenalAdjustment.lean) | pending / 10 | `6212386b025e36f5c887e3040cbe86247c3dce58085f10df7e6ae51f2864c7dd` |
| [ScalingLaws](../lean/ScalingLaws.lean) | pending / 10 | `22df52ec52062a039f882642245cf8ee85c86cc99ebffc8338a0430fcf952016` |

## 藥效與麻醉模型

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [AntimicrobialPKPD](../lean/AntimicrobialPKPD.lean) | pending / 13 | `343e44aca29b3edf9e73751ae0b01142a085e9c021590d06dc51e5a3540d8630` |
| [Awareness](../lean/Awareness.lean) | pending / 10 | `697185b6d29039a9345dc81703965714fb237abde53ca8e7127d7050d56d0bd7` |
| [BISPrediction](../lean/BISPrediction.lean) | pending / 10 | `10625d903537e3cf609b385d70e58c02c4c64881fd2d4476224db5c1e22cc831` |
| [DoseResponseSurface](../lean/DoseResponseSurface.lean) | pending / 12 | `8668969dbc87a4262d68e02ed65e38d07ec50803670609464929d3335f59b666` |
| [EffectSite](../lean/EffectSite.lean) | pending / 12 | `02f0b01f6ac31f4e656f70dbd443de3fc1a61c60adf1efe4ae0e54db17d7b04d` |
| [EffectSiteBoundedness](../lean/EffectSiteBoundedness.lean) | 11 / 11 | `bdd4c358bbde61df930ae77e63cbec72f581e981a5c582fae21a3570a0d39726` |
| [Eleveld](../lean/Eleveld.lean) | pending / 16 | `e5ddca361823e5441f6a9333ccd6f71bdf52bc6dd4700a580f0ab6bbadbb2b7a` |
| [EleveldPD](../lean/EleveldPD.lean) | pending / 21 | `5ebb5b4352638ed461336fee687ec48a4654f199dbfd1ccf1c924ceada1fe598` |
| [Emergence](../lean/Emergence.lean) | pending / 10 | `787bfe0d1b67312bc80b5b64e2bfe9ab1e4afade06e073d8e8e6288c76340015` |
| [Hysteresis](../lean/Hysteresis.lean) | pending / 12 | `b71ff0729fc5cf706a0c3a577ba79b2f6df3c93918b484524e34e204c4975795` |
| [IndirectResponse](../lean/IndirectResponse.lean) | pending / 15 | `d27e5e08aebb3708b2ad082251cd970abc9fe88c9c3348e7c2f8fb4642c006e9` |
| [LocalAnesthetic](../lean/LocalAnesthetic.lean) | pending / 11 | `7e196929d1d6295d1c073cf70dcafdecb1d19268788ed32233a1b2336393a530` |
| [MH](../lean/MH.lean) | pending / 10 | `0c4a45069e13bfb2ea2eca487e97579fc5c6aa8ed1f4c3b915b637d323b03e13` |
| [NMB](../lean/NMB.lean) | pending / 12 | `0e5d3e87f65ea9268eb849b9c3b8b19e47c4672356ebb129ef8287387469d5f7` |
| [Nociception](../lean/Nociception.lean) | 29 / 29 | `b3513bba27aa41be998b15ae5acdbc8c7adfa568302c0b76c3af2d577aaa0ba5` |
| [PONV](../lean/PONV.lean) | pending / 10 | `917da9ce96dc776ff09b49e37e8a8b3615963968ce22f0d9adbc3f4d4943be78` |
| [ReceptorBinding](../lean/ReceptorBinding.lean) | pending / 12 | `20d56c0e73447d8c5d94d523d1362d39aa7cc115ac949609d1c0187eba9b2566` |
| [RemifentanilPK](../lean/RemifentanilPK.lean) | pending / 10 | `8aad7d901c47e3327b82861259d5a8a46e50252d0caf4e0bd0a519575230ef24` |
| [RocuroniumPK](../lean/RocuroniumPK.lean) | pending / 10 | `22dfb9c44d6d4730349bcb1895dccdfe94952ad687a183a0f42758a9669eafa0` |
| [Schnider](../lean/Schnider.lean) | pending / 31 | `f39af9c4e940bf5242d8601267e3f76dd4ff91f372207cb6654bda488dedc559` |
| [SignalTransduction](../lean/SignalTransduction.lean) | pending / 12 | `d7ade58548b133678d4d390e100fb8ea5e250041a6925ae31b6ae8bf7f4cbcc5` |
| [Tolerance](../lean/Tolerance.lean) | pending / 11 | `cb01a7fdd4e79dc048bf000b9176fc36148314f883e7273336826c783d74b6be` |
| [VolatileAnesthetic](../lean/VolatileAnesthetic.lean) | 11 / 11 | `d37ec1de90dd893936ea05565c64d4f8e54fa07d70f337a4ac275f2ba64f6509` |

## 生理系統

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [AcidBase](../lean/AcidBase.lean) | 11 / 11 | `00db524bc64ff143209c8da41badaad51c611c5f2ce54bf77f1a37e8d6539663` |
| [BloodGas](../lean/BloodGas.lean) | 19 / 19 | `a7ffae13da3d8016403f0a21d6afe9fb0460fd70dc1be9e45fe3e8cdf3dffdf4` |
| [CardiacOutput](../lean/CardiacOutput.lean) | 24 / 24 | `07bfa80f49140766865898b0d4d5a9acc38650ab22e9c467f34913588a03a51e` |
| [Coagulation](../lean/Coagulation.lean) | pending / 10 | `2f61d0bea46f3e2ef762b3467554a0aff79d988667cb9c860fc5bbd035e876e4` |
| [FluidCompartment](../lean/FluidCompartment.lean) | pending / 12 | `ad489d8fe0ba1f04d3ce690a50c7f0c5377c22122df5e342f86b4dc19508abe9` |
| [FluidElectrolyte](../lean/FluidElectrolyte.lean) | pending / 10 | `5ab38be7b614b8301a138a786192d9b061a540c176b148060bd2e1efbbaae054` |
| [FluidKinetics](../lean/FluidKinetics.lean) | 218 / 218 | `13b72a472ad88bd768ea6cda40fbd227dace7fd3e199db53f4028e87a176587f` |
| [HemoConservation](../lean/HemoConservation.lean) | pending / 25 | `51114aaabc38e2a146a47b9ebc0aba2a8a4a62ebe0096a4187c556c507e0d851` |
| [Hemodynamics](../lean/Hemodynamics.lean) | pending / 10 | `906b60bcf56a06114fbcc5ea3b9634941be163ae5e01614c01819b22d475bfb3` |
| [Temperature](../lean/Temperature.lean) | pending / 10 | `1d5b698080428576c3a878b6e91af04cb3a77b965d21041201611effb38dabfd` |
| [Thermoregulation](../lean/Thermoregulation.lean) | 13 / 13 | `918d30bf78b88e072b608c689803dd061855883c66bd517dad4c834819fafae3` |
| [Ventilation](../lean/Ventilation.lean) | 17 / 17 | `9b7fac51b999cf6094f5ff029d672e29b1cf9062a6bf1df9eaa3bf77125d33e5` |

## 監測、控制與條件限制

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [AlarmLogic](../lean/AlarmLogic.lean) | pending / 10 | `1cf17d949078632b076356a9b708f2a5218024cd70f531ca158453c84bd610c4` |
| [BayesianDoseIndividualization](../lean/BayesianDoseIndividualization.lean) | pending / 12 | `aac75521ca88388f9a292f35ce04ee8b87364cb62e2968ae3c317efe3ea36f2b` |
| [BayesianTDM](../lean/BayesianTDM.lean) | pending / 12 | `7182438fa7002b2e7454bdb48b0b37f0bc2a2ffab75a3be10bf423126e03a685` |
| [CSHT](../lean/CSHT.lean) | pending / 11 | `c355e3d612fb41a12c11121b67764aba3a9b3f14bc7173577784a34d61eafb32` |
| [ContinuousInfusion](../lean/ContinuousInfusion.lean) | pending / 14 | `1e00f380eaa8e0d0d0abbae30645e4e0b02acd23acf2e5664d915523616b2e57` |
| [ContinuousInfusionOptimization](../lean/ContinuousInfusionOptimization.lean) | pending / 12 | `53b3847014a0fa0d87b34a2f78dc9c8eeba0c2c24f23684a866888600448b494` |
| [ConvexOptimizationTCI](../lean/ConvexOptimizationTCI.lean) | pending / 12 | `a8b3d3199d091ffb3ed8c47d94affe1a76c62255cd0f5b0d9977585c1ff49708` |
| [DosingRegimen](../lean/DosingRegimen.lean) | pending / 10 | `97bf302cc66398f1476d360b3205f065d04ea6c4bdaa96dd67211613d386b10a` |
| [MultiSystemSafety](../lean/MultiSystemSafety.lean) | pending / 11 | `92d2d4a3c3aff8de783b53d91eb5e7b94d2cfe4262a3c3c4e3eb097591edeb08` |
| [OptimalControlDosing](../lean/OptimalControlDosing.lean) | pending / 12 | `2f4dd9ccb38599cf992bc8bc64e35c28628fadb97adea1166933d385396c578f` |
| [Pharmacovigilance](../lean/Pharmacovigilance.lean) | pending / 10 | `7953bf05bf0e23302255ee9b45cfaafa2181f5f78ff23ed916c31f1473144693` |
| [PharmacovigilanceSignalDetection](../lean/PharmacovigilanceSignalDetection.lean) | pending / 12 | `8bee2064e657dd3e6e5644678f6e8e84da7473f1f103b883b82c5bd7f5f0a87b` |
| [SafetyEnvelope](../lean/SafetyEnvelope.lean) | pending / 8 | `6714fd7aee1e09056b8778ec53a7666ea2c6424df879ec28b61fd809f086f464` |
| [StateAction](../lean/StateAction.lean) | pending / 12 | `762689291f6f397ac8b1a703e5a37b25bf3c27ed076b590dda8382c168ef98ef` |
| [TCI](../lean/TCI.lean) | pending / 10 | `e6b6201a915b515a3feec19d00e33b52aae6427b064b2c33fba1ee90df73e777` |
| [TCImath](../lean/TCImath.lean) | pending / 12 | `63f6337fa3edb4792bbbd2b9f63670aa7196187a37c05222e2521ad03cfb8517` |
| [TIVAPipeline](../lean/TIVAPipeline.lean) | pending / 10 | `93b214c4ef0a00d2a64aa3293b4ed43168a24f167ce7a2688faae1c5a78df4a9` |
| [TherapeuticDrugMonitoring](../lean/TherapeuticDrugMonitoring.lean) | pending / 12 | `421ae087655fcaf687521687d456cdb219c5cd0aa17d0f934036f37f4ff85a2c` |
| [TherapeuticWindow](../lean/TherapeuticWindow.lean) | pending / 12 | `fed3979cdf6232c5f999d6f385d8ac0d33a8576285f63fcfdea6a05cc7bb2b85` |

## 統計與模型比較

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [DoseResponseTimeToEvent](../lean/DoseResponseTimeToEvent.lean) | pending / 10 | `b8232713eefa821403b137b48dcc54191e236ba6893f2f9afe56b36cbff448d9` |
| [MixtureModels](../lean/MixtureModels.lean) | pending / 12 | `9a6f28340df22654ff113e8d0cb975162ef97475cbe0edafa189b488940ff4e0` |
| [NLMEStructure](../lean/NLMEStructure.lean) | pending / 12 | `eba6bbafb47abff09f23475fea4637f0d65f6316669aaf567554cf44edd5462b` |
| [NonparametricPK](../lean/NonparametricPK.lean) | pending / 12 | `b171f13e5b968df3ac41cbca46217a4aa843f5f4f90163ca0836650c2f98f9e6` |
| [PKModelSelection](../lean/PKModelSelection.lean) | pending / 12 | `b931148496076afb2c944531cb5b0d84a4b780bb69a83460f4818eeaa53617a6` |
| [PKVariability](../lean/PKVariability.lean) | pending / 12 | `f91782a1c6fdfcd343a2500f9c365195c7ba9926cc2c65b2ad8b6b965caa20df` |
| [PharmacometricDiagnostics](../lean/PharmacometricDiagnostics.lean) | pending / 12 | `c948294a2844670c5bdec1128f6e2708e2486949dcfa08dc88cca47a58b174af` |
| [PopPK](../lean/PopPK.lean) | pending / 12 | `f7678bf66df6d668ba30c11c22f271fbe12e7fa574e8fa0c8cc9dc22b3691223` |
| [PopulationPK](../lean/PopulationPK.lean) | pending / 12 | `ab30f64e295aa7960e6596446ae7191f21e2837e5ef631ed25e91e18dc26ee08` |

## 數學結構與分析

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [AlgebraicGraphTheoryPBPKNetworks](../lean/AlgebraicGraphTheoryPBPKNetworks.lean) | pending / 12 | `c366a566d3d0316a13b79013b4770d08856d0fc0246061a32787523f25ca1af8` |
| [CategoryTheoryPK](../lean/CategoryTheoryPK.lean) | pending / 12 | `d63491e0d282d8c77779cf5360a6ec7dbd68f17b9885b2cf683fadd9cddc4fca` |
| [DelayDifferentialPK](../lean/DelayDifferentialPK.lean) | pending / 12 | `1d81e32c35d20b042ea4bc21d359c287ad745b934485362371df1b487146cf19` |
| [FokkerPlanckPK](../lean/FokkerPlanckPK.lean) | pending / 12 | `567b1bb9f925aa636c5f42697453645eb2cbfd27f5e00c39d67fdb1de55584aa` |
| [FractionalPK](../lean/FractionalPK.lean) | pending / 12 | `e1a3eb3b3e7c98fba9768c29e3dea76a605f6ca01f66b7a5fd6a1a0f257948b2` |
| [InformationTheoryDrugDesign](../lean/InformationTheoryDrugDesign.lean) | pending / 12 | `1b17688df743f6bb9c429ae9f86e75b8e1e2823b94ccd7f7cf5b6fb235693538` |
| [LyapunovPKStability](../lean/LyapunovPKStability.lean) | pending / 12 | `2553dc7618bac9e9589df122a2eda4c9ddee043593156dc2d5a6d4f4a98f5ee0` |
| [MeasureTheoreticPopPK](../lean/MeasureTheoreticPopPK.lean) | pending / 12 | `c0afc634542aea5ce2c76cd07caec519781a7fc758d96b611aeb284102e690f2` |
| [MomentGeneratingFunctionsPK](../lean/MomentGeneratingFunctionsPK.lean) | pending / 12 | `a97bd5f3d692c1e264d3515bf6d180a50247ed07f631c2a3d0cdf1ff25486fb3` |
| [OperatorSemigroupTheory](../lean/OperatorSemigroupTheory.lean) | pending / 12 | `3889d94c5df1bb8d09dc98a2f308e3278e0696e9ef306b7370f9394342193e72` |
| [RKHSRegression](../lean/RKHSRegression.lean) | pending / 12 | `6102dbf84e02a631a182afcb168a33b0d1c4b4735bad8ea36ca97358f0ee8a76` |
| [SpectralCompartmental](../lean/SpectralCompartmental.lean) | pending / 12 | `d9e7f5384f0cf7989d722d3ad5524fc6c141ff012d2300125e2be39c652ff37b` |
| [Stability](../lean/Stability.lean) | pending / 12 | `244d0ca6728997dd3c65a4a6a6c2c7780c5a3280a0e0044df07d2bf7ce7f7987` |
| [StochasticDiffEqPK](../lean/StochasticDiffEqPK.lean) | pending / 12 | `6d74a1989bf3ac20f3d50d98c6277814fb4f28a95d2dc7e78bcdf9f0e5b983c2` |
| [TopologicalDrugResponse](../lean/TopologicalDrugResponse.lean) | pending / 12 | `52d5e0c72fc2148846f5b5ca77a1b0eaaed1b3172e872ed9f642f0a6f8563dc8` |

## 監測與血流動力學

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [PulseVariation](../lean/PulseVariation.lean) | 16 / 16 | `747cd247ddaffb574b6352dae0006f0d985a4f37d3c393b38eb6f096707b47dc` |
| [Windkessel](../lean/Windkessel.lean) | 3 / 3 | `3c3db5fa5b4b4c1e1c41f8f6fcdcc1d73169ae150735444e67fe705da2650581` |

## 診斷試驗與條件相依

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [DiagnosticTests](../lean/DiagnosticTests.lean) | 19 / 19 | `fd7556bfa6a1bf55dabdd593b4edbcfbb90a42ce6a6c02fe1be5ff349407d7a6` |

## 放射生物學

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [Fractionation](../lean/Fractionation.lean) | 5 / 5 | `186fc0b8a62c4df67fc0340bcd04b6dff4a25e4550ee72422aef6ba6d12f1d90` |

## 輸注與重複給藥

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [DosingKinetics](../lean/DosingKinetics.lean) | 5 / 5 | `4710e0d7df5b42cf983b920b6b4e2954ee68c49693a667f95040311d437a62d7` |

## 歷史索引

| Module | Checked / declared | Source SHA-256 |
|---|---:|---|
| [Layer1Index](../lean/Layer1Index.lean) | pending / 0 | `23deb83273c1cbb1c9c04cfb86487c9fc16ae4ec8ef0817356eb9927a8680bd5` |

## 跨模組同名宣告（0 組）

以模組與宣告全名共同定位。以下是共同匯入時的名稱衝突候選，未判定命題等價。

無
