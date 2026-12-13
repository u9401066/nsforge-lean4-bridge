# Clinical proof finder · 臨床命題索引

依問題查找已驗的數學性質。先核對定理原文的型別、量詞與假設，再引用。右欄列出使用限制。下方另列未採用來源。

[全部宣告](proof-catalog.md) · [逐項資料](clinical.jsonl) · [外部版本](upstream.lock.json)

| 主題 | 臨床問題 | 已檢查的 Lean 宣告 | 前提及限制 |
|---|---|---|---|
| 診斷 · Bayes | 一次檢查如何更新後驗勝算與機率？ | [`ClinicalReuse.DiagTest.odds_postProb`](../lean/DiagnosticTests.lean#L42) · [`ClinicalReuse.DiagTest.postProb_eq_oddsToProb`](../lean/DiagnosticTests.lean#L53) | 先驗在 [0,1)，分子非負、分母正。沒有提供特定族群的 LR 校準。 |
| 診斷 · Joint likelihood ratio | 兩個陽性檢查的概似比能否相乘？ | [`ClinicalReuse.DiagTest.odds_bothPos_of_indep`](../lean/DiagnosticTests.lean#L184) · [`ClinicalReuse.DiagTest.jointLR_eq`](../lean/DiagnosticTests.lean#L210) · [`ClinicalReuse.DiagTest.odds_bothPos`](../lean/DiagnosticTests.lean#L219) | 有病及無病兩層都要檢查相依性。臨床使用聯合 LR 要求聯合假陽性機率大於零。Lean 的 x/0 = 0 沒有臨床意義。 |
| 診斷 · Fréchet bounds | 只知道邊際機率時能否限制後驗範圍？ | [`ClinicalReuse.DiagTest.bothPos_mem_Icc`](../lean/DiagnosticTests.lean#L175) | 兩張合法機率表且先驗在 [0,1]。不能推論界內每個值都可達，須排除零機率條件事件。 |
| 血流動力 · Pulse pressure variation | 脈壓變異指標的理論上下界為何？ | [`CRB.pulseVariation_bounds`](../lean/PulseVariation.lean#L8) | 0 < lo ≤ hi 時指標落在 [0,200)。不保證容量反應性或感測精度。 |
| 血流動力 · PPV derivation | 自動求出的 PPV 能否代回原方程並沿用既有界限？ | [`PulseExport.solves_ppv`](../lean/PulseVariation.lean#L31) | 0 < lo ≤ hi 且單位一致。只檢查固定的實數運算樹，不保證浮點電路或預測結果。 |
| 血流動力 · PPV identifiability | 只知道 PPV，能還原兩個絕對脈壓嗎？ | [`PulseExport.scale_ambiguity`](../lean/PulseVariation.lean#L48) | 0 < lo ≤ hi 且正縮放係數不為 1。低壓改變但 PPV 不變，縮放後仍滿足原式。未加入其他觀測或儀器範圍。 |
| 血流動力 · Windkessel | 固定壓力與導數能否識別阻力、順應性和流入量？ | [`CRB.windkessel_scaling`](../lean/Windkessel.lean#L6) | 正 R、正 k 下，C 和 Q 乘 k、R 除以 k 仍滿足方程。未處理額外流量資訊。 |
| 藥動 · Bolus kinetics | 單室推導是否滿足初值、質量平衡與消除微分方程？ | [`BolusExport.as_bolus`](../lean/Convolution.lean#L162) · [`BolusExport.solves_bolus`](../lean/Convolution.lean#L169) · [`BolusExport.elimination_ode`](../lean/Convolution.lean#L182) | 已知正質量、正容積及正清除率，瞬間混合後無新輸入。未驗浮點近似、其他房室或吸收。 |
| 藥動 · Bolus identifiability | 僅靠血中濃度能區分清除率與分布容積嗎？ | [`BolusExport.identify_two_samples`](../lean/Convolution.lean#L199) · [`BolusExport.normalized_invariant`](../lean/Convolution.lean#L220) | 已知質量與起始時間，兩個不同時點的精確絕對濃度足以唯一識別。僅觀察正規化曲線有共同尺度歧義。未保證噪音下穩定。 |
| 藥動 · Repeated dosing | 重複輸入的穩態峰值是否為不動點？ | [`ClinicalReuse.RepeatedDosing.peakSS_fixed`](../lean/DosingKinetics.lean#L26) | r ≠ 1 的代數恆等式。穩態解讀還需限制殘留比例與收斂條件。 |
| 藥動 · Infusion | 恆速輸注解是否唯一、是否有長期極限？ | [`ClinicalReuse.RepeatedDosing.infusion_unique`](../lean/DosingKinetics.lean#L69) · [`ClinicalReuse.RepeatedDosing.tendsto_infusionConc`](../lean/DosingKinetics.lean#L94) | 唯一性要求 k、V 非零、初值零和所有實數時間上的 ODE。極限要求 k 正。未涵蓋只在非負時間定義的解或離散誤差。 |
| 放射生物 · BED / EQD2 | 更換分次方案能否保持模型的 BED？ | [`ClinicalReuse.LQ.BED_convert`](../lean/Fractionation.lean#L46) · [`ClinicalReuse.LQ.EQD2_eq_convert`](../lean/Fractionation.lean#L54) | α/β 正且目標分次劑量非負。2 Gy 為一個特例。未證明臨床療效相等。 |
| 氧儲量 · Oxygen ledger | 內部轉移是否改變總氧量？ | [`GasLedger.oxygen_four_stores`](../lean/BloodGas.lean#L142) | 四庫同量收付，精確實數單步。仍缺氮、二氧化碳及耦合分支。 |
| 吸收 · Pressure gradient | 何時外源吸收為零？ | [`GasLedger.absorption_zero_iff`](../lean/BloodGas.lean#L151) | 容量、增益及步長皆正。近似倒數的閾值誤差另驗。 |
| 循環 · Perfusion | 分流後總流量是否保持？ | [`FlowAllocation.split_residual`](../lean/CardiacOutput.lean#L149) · [`FlowAllocation.exact_split`](../lean/CardiacOutput.lean#L154) | 共同倒數殘差有公式，總導度為正且倒數精確時殘差為零。未涵蓋浮點累加。 |
| 體溫 · Heat balance | 只有總熱量能否推回內部交換？ | [`HeatLedger.balance`](../lean/Thermoregulation.lean#L133) · [`HeatLedger.hidden_exchange`](../lean/Thermoregulation.lean#L139) | 反向位移抵銷。沒有額外量測時不唯一，動態還原另驗。 |
| 藥效 · Effect site | 高於血漿時導數為負是否保證下一步低於血漿？ | [`effectsite_no_overshoot`](../lean/EffectSiteBoundedness.lean#L42) · [`EffectLag.rk4_gap`](../lean/EffectSiteBoundedness.lean#L180) · [`EffectLag.falling_plasma_witness`](../lean/EffectSiteBoundedness.lean#L187) | 固定血漿的 RK4 反例表明仍可高於血漿。未證明時變輸入的整段軌跡界限。 |
| 麻醉 · MAC | 壓力換單位後兩項比值和是否不變？ | [`mac_additive`](../lean/VolatileAnesthetic.lean#L90) · [`PressureIndex.common_units`](../lean/VolatileAnesthetic.lean#L151) | 壓力同乘正數，物理分母須正。臨床加成效果另需實證。 |
| 自律反應 · Lag | 滯後更新是否保持區間？ | [`StressDrive.lag_bounds`](../lean/Nociception.lean#L158) | 兩個輸入在單位區間且時間常數和步長為正。未涵蓋閉環。 |
| 體溫 · Shivering | 寒顫額外需求受何限制？ | [`HeatLedger.shiver_bounds`](../lean/Thermoregulation.lean#L146) | 額外耗量非負且驅動截斷。未證明反饋穩定。 |
| 呼吸器 · Tidal volume | 送氣命令何時積分至目標容積？ | [`BreathTiming.expiration_exists`](../lean/Ventilation.lean#L168) · [`BreathTiming.target_volume`](../lean/Ventilation.lean#L182) | 格點對齊且送氣時長為正，需留呼氣格。未計管路損耗與壓限。 |
| 輸液 · Reservoir | 混合槽庫存和累計流出是否守恆？ | [`MixingReservoir.output_bounds`](../lean/FluidKinetics.lean#L139) · [`MixingReservoir.capped_step`](../lean/FluidKinetics.lean#L149) | 正容積、非負可用量與位移，封頂限制庫存。泵與管阻另驗。 |
| 監測 · Thermodilution | 有限窗熱稀釋面積受滯後影響多少？ | [`MixingReservoir.sensor_area`](../lean/FluidKinetics.lean#L158) · [`MixingReservoir.window_area`](../lean/FluidKinetics.lean#L168) | 正固定步長與時間常數，端點差需修正。窗外尾積分需另行給定。 |
| 刺激 · Attenuation | 阻斷與衰減能否放大刺激？ | [`StressDrive.attenuated`](../lean/Nociception.lean#L149) | 原刺激非負、阻斷在 [0,1]、分母至少 1。沒有保證排程正確。 |
| 通氣 · Airway events | 相位重設與停頓連通性有哪些不變量？ | [`BreathTiming.phase_next`](../lean/Ventilation.lean#L174) · [`BreathTiming.hold_continuity`](../lean/Ventilation.lean#L189) | 有效週期和布林連通狀態。未證明實際端口或控制器。 |
| 藥動 · Biexponential | 兩速率濃度是否符合原式並保持正值？ | [`BiexpExport.as_curve`](../lean/TwoCompAnalytical.lean#L215) · [`BiexpExport.solves_curve`](../lean/TwoCompAnalytical.lean#L219) | 振幅與速率為正、快慢有序、時間非負。沿用既有濃度定義與正值證明。 |
| 藥動 · Exchange | 雙指數能滿足兩室物質交換嗎？ | [`BiexpExport.peripheral_initial`](../lean/TwoCompAnalytical.lean#L257) · [`BiexpExport.exchange_ode`](../lean/TwoCompAnalytical.lean#L265) | 假設特徵根的和與積符合微觀速率，另需初始斜率匹配使周邊起點為零。兩室量均除以中央容積。 |
| 藥動 · Identification | 等距四點能辨認兩個衰減分量嗎？ | [`BiexpExport.contrast`](../lean/TwoCompAnalytical.lean#L230) · [`BiexpExport.samples`](../lean/TwoCompAnalytical.lean#L288) · [`BiexpExport.recurrence`](../lean/TwoCompAnalytical.lean#L245) | 正振幅、異速率、正間距使行列式為正。幾何序列給出根和與根積的交叉乘式。未保證帶噪估計。 |
| 體液 · Tissue water transfer | 鬆弛時間能否銜接組織水交換？ | [`TissueWater.relaxation_fraction`](../lean/FluidKinetics.lean#L205) · [`TissueWater.step_admissible`](../lean/FluidKinetics.lean#L220) · [`TissueWater.solves_transfer`](../lean/FluidKinetics.lean#L226) | 時間步非負，時間常數為正，單位秒。兩側起始水量與有效粒子量均正。未校準時間常數。 |
| 體液 · Osmotic balance | 封閉交換後兩側水量與濃度差有何限制？ | [`TissueWater.water_conserved`](../lean/FluidKinetics.lean#L234) · [`TissueWater.positive_volumes`](../lean/FluidKinetics.lean#L241) · [`TissueWater.transfer_direction`](../lean/FluidKinetics.lean#L257) · [`TissueWater.zero_fraction`](../lean/FluidKinetics.lean#L284) · [`TissueWater.residual`](../lean/FluidKinetics.lean#L276) · [`TissueWater.full_equilibrium`](../lean/FluidKinetics.lean#L288) | 交換子步固定有效粒子量。正比例時依濃度決定方向，轉移正值進細胞。等比縮小的是交叉差，全鬆弛才保證任意起點等張。未驗外部通量及數值近似。 |
| 體液 · Renal balance | 濾過量與重吸收比例如何限制排出和庫存？ | [`RenalBalance.step`](../lean/FluidKinetics.lean#L311) · [`RenalBalance.endpoints`](../lean/FluidKinetics.lean#L328) · [`RenalBalance.filtration_ambiguous`](../lean/FluidKinetics.lean#L333) | 濾過量介於零與原庫存間，比例在 [0,1]。水與溶質分開記帳。只知道正濾過量不能決定排出。 |
| 監測 · Thermal bias | 端點修正後的截窗反算偏差有何上界？ | [`ThermalBias.relative_bias`](../lean/FluidKinetics.lean#L354) · [`ThermalBias.bias_bounds`](../lean/FluidKinetics.lean#L368) · [`ThermalBias.corrected_window`](../lean/FluidKinetics.lean#L376) | 同一正分子，以完整反算值作參考。截窗面積有正下界，非負尾積分有上界。未估漂移與尾積分。 |
| 供需 · Oxygen balance | 氧欠量何時能在一步內清零？ | [`OxygenBalance.step`](../lean/FluidKinetics.lean#L401) · [`OxygenBalance.capped_credit`](../lean/FluidKinetics.lean#L410) · [`OxygenBalance.repayment_iff`](../lean/FluidKinetics.lean#L418) | 抵銷限於原欠量。選用 [0,1] 效率乘非負盈餘再封頂時，清零須無新缺額且折減盈餘足夠。未估計效率或損傷。 |
| 通氣 · Breath rate | 自主呼吸指令在限頻後何時仍能達到分鐘通氣目標？ | [`BreathRate.command`](../lean/Ventilation.lean#L210) · [`BreathRate.capped`](../lean/Ventilation.lean#L217) · [`BreathRate.dead_space`](../lean/Ventilation.lean#L233) | 正潮氣量、非負目標及上限。死腔損失只套用於正頻率的 VentParams。未驗肌力或實際送氣。 |
| 心率 · Chronotropic reserve | 給定化學刺激後心率增量有多大？ | [`ChemoReserve.as_hill`](../lean/Nociception.lean#L187) · [`ChemoReserve.recruitment`](../lean/Nociception.lean#L193) · [`ChemoReserve.saturation`](../lean/Nociception.lean#L209) | 非負儲備與刺激。正儲備時有限刺激只能接近上界。未驗刺激來源、時間演化或心律。 |
| 神經肌肉 · Junction state | 隱式單步能否保留慢態比例及快慢乘積的界？ | [`JunctionState.implicit_step`](../lean/Nociception.lean#L244) · [`JunctionState.recovery_only`](../lean/Nociception.lean#L277) · [`JunctionState.fast_product`](../lean/Nociception.lean#L289) | 前值與快速可用比例在 [0,1]，步長與兩轉移率非負。未驗特定藥物或分期阻斷。 |
| 肺區 · Recruitment | 一次鬆弛會越過當期目標嗎？ | [`LungRecruitment.implicit_step`](../lean/Nociception.lean#L311) · [`LungRecruitment.no_overshoot`](../lean/Nociception.lean#L331) | 前值與目標在 [0,1]，步長非負且時間常數正。只驗證隱式步進，機械目標與時間常數另驗。 |
| 肺區 · Patency | 完全塌陷與上游阻斷如何影響有效通暢度？ | [`LungPatency.bounds`](../lean/Nociception.lean#L362) · [`LungPatency.endpoints`](../lean/Nociception.lean#L384) | 三個比例都在 [0,1]。塌陷時可留殘餘傳導，上游阻斷時為零。灌流與氧合另驗。 |
| 呼吸器 · Supply split | 未供流量和逸散流量如何分帳？ | [`RenalBalance.two_stage`](../lean/FluidKinetics.lean#L443) · [`RenalBalance.outage`](../lean/FluidKinetics.lean#L464) | 沿用 R1 實數分流式。指令流量非負，兩比例在 [0,1]。只就已供量計算逸散。限壓和病人端送達另驗。 |
| 體液 · Regional filtration | 多區共用血漿額度時，何時能保證收支閉合？ | [`BedGrant.regional_cap`](../lean/FluidKinetics.lean#L488) · [`BedGrant.total_budget`](../lean/FluidKinetics.lean#L497) · [`BedGrant.bank_balance`](../lean/FluidKinetics.lean#L514) | 非負份額之和至多為一。各區濾出有上限，回流不超過該區原庫存。未驗浮點與跨步延遲。 |
| 血流動力 · Resistance loss | 基礎阻力按比例下降後，結果在哪個範圍？ | [`RenalBalance.step`](../lean/FluidKinetics.lean#L311) · [`RenalBalance.endpoints`](../lean/FluidKinetics.lean#L328) | 沿用 R1，基礎阻力非負且降幅在 [0,1]。代入血流分母前須保持正阻力。未估計靜脈容量或通透性。 |
| 神經 · Cranial water | 腦區細胞和間質之間移水是否改變血管外水量？ | [`CranialWater.signed_change`](../lean/FluidKinetics.lean#L542) · [`CranialWater.transfer_invariant`](../lean/FluidKinetics.lean#L555) | 固定非負基準。W1 的合法單步維持總量。外部交換、其他佔位與顱內壓另驗。 |
| 腎臟 · Glucose excretion | 在指定回收容量下何時開始排糖？ | [`RenalGlucose.donor_balance`](../lean/FluidKinetics.lean#L583) · [`RenalGlucose.threshold`](../lean/FluidKinetics.lean#L599) | 濾糖量介於零和供體存量間。回收為濾糖與容量的較小值，均為當步 mmol。尿液載體需另驗。 |
| 代謝 · Lactate recycling | 指定回收比例時產糖上限與碳當量為何？ | [`LactateRecycling.allocation`](../lean/FluidKinetics.lean#L628) · [`LactateRecycling.carbon_balance`](../lean/FluidKinetics.lean#L646) | 只分配已移除的乳酸，兩分子對一分子。未校準能量代價或其餘碳去向。 |
| 肝臟 · Hepatic inlet | 只觀測混合糖濃度能判別門脈入流占比嗎？ | [`HepaticInlet.mixing`](../lean/FluidKinetics.lean#L673) · [`HepaticInlet.split_ambiguity`](../lean/FluidKinetics.lean#L700) | 兩路共用基準，門脈血漿量正，門脈另加一次吸收量。已知總量仍無法識別比例。未驗採樣同步。 |
| 肝臟 · Insulin first pass | 門脈胰島素經首渡後最多保留多少？ | [`RenalBalance.step`](../lean/FluidKinetics.lean#L311) · [`RenalBalance.endpoints`](../lean/FluidKinetics.lean#L328) | 只套用於首渡前內源分泌量，沿用 R1 實數比例界。靜脈注入及全身淨值不得再扣除。 |
| 靜脈 · Caval distribution | 上下腔區的應力容積如何保持非負與總額？ | [`LungRecruitment.implicit_step`](../lean/Nociception.lean#L311) · [`LungRecruitment.no_overshoot`](../lean/Nociception.lean#L331) · [`RenalBalance.step`](../lean/FluidKinetics.lean#L311) · [`RenalBalance.endpoints`](../lean/FluidKinetics.lean#L328) | 份額在 [0,1]，時間常數正，以同一時刻的非負總量分配。零總量時無法反推份額。未驗實際回流。 |
| 心室 · Septal coupling | 右減左充盈壓差如何影響平衡容積？ | [`SeptalShift.equilibrium`](../lean/CardiacOutput.lean#L174) · [`SeptalShift.direction`](../lean/CardiacOutput.lean#L188) · [`SeptalShift.bounded_pair`](../lean/CardiacOutput.lean#L201) | 正順應性與 [0,1] 增益。位移以兩側非負參考容積限幅一次。沒有血液跨室隔流動。 |
| 流變 · Low shear | 剪切增加時指定黏度倍率如何銜接參考值？ | [`LowShear.multiplier`](../lean/CardiacOutput.lean#L229) · [`LowShear.antitone`](../lean/CardiacOutput.lean#L253) · [`LowShear.transition`](../lean/CardiacOutput.lean#L264) | 血比容在 [0,1]，增益非負，交界剪切率正。高剪切側取一。僅證明指定曲線，未驗紅血球聚集參數。 |
| 心律 · Event frequency | 已知相鄰事件的最短間隔，固定秒窗內的計數頻率上限為何？ | [`BreathRate.command`](../lean/Ventilation.lean#L210) · [`BreathRate.event_window_bound`](../lean/Ventilation.lean#L251) | 正窗長 W，取左開右閉，間隔至少 r > 0。每秒上界為 ⌈W/r⌉ / W。尚需核對事件記錄和間距來源。 |
| 血紅素 · Methemoglobin | 非 COHb 中的 MetHb 比例在單步氧化還原後是否仍有界？ | [`JunctionState.implicit_step`](../lean/Nociception.lean#L244) | 母量正，前值在 [0,1]，時間與兩個速率非負。未驗庫間轉移及其他結合競爭。 |
| 血品 · Storage retention | 保存損失模型如何限制可流失鉀與 2,3-DPG 的保留比例？ | [`JunctionState.implicit_step`](../lean/Nociception.lean#L244) · [`JunctionState.recovery_only`](../lean/Nociception.lean#L277) | 取初值一與零進入率，各成分分別給定損失率。僅驗單步比例，未驗血袋實測與輸注結果。 |
| 血品 · Recipient DPG | 輸血後每克 Hb 的 2,3-DPG 含量有何界限？ | [`MixedLevel.balance`](../lean/FluidKinetics.lean#L729) · [`MixedLevel.source_bounds`](../lean/FluidKinetics.lean#L740) | 以受者留存和實際輸入的 Hb 質量加權，留存質量正。無輸入 Hb 時無輸入 DPG。未驗再合成和親和力。 |
| 體液 · Plasma phosphate | 混合濃度如何約束最終磷酸鹽存量及流出量？ | [`MixedLevel.balance`](../lean/FluidKinetics.lean#L729) · [`MixedLevel.stock_bounds`](../lean/FluidKinetics.lean#L761) | 終末血漿體積正，等效流出體積非負，採同一混合濃度。未驗腎臟調節或組織交換。 |
| 藥動 · Unbound lidocaine | 固定解離常數時未占用位點如何影響游離比例？ | [`UnboundFraction.as_level`](../lean/FluidKinetics.lean#L789) · [`UnboundFraction.site_dependence`](../lean/FluidKinetics.lean#L810) | 解離常數為正，競爭後未占用位點濃度非負，兩者單位一致。未求解競爭或評估毒性。 |
| 呼吸 · Wet gas volume | 濕氣體積可否還原標準乾量，分壓如何加回總壓？ | [`WetVolume.roundtrip`](../lean/FluidKinetics.lean#L836) · [`WetVolume.partial_pressures`](../lean/FluidKinetics.lean#L859) | 溫度為正絕對溫度，乾氣壓與標準壓皆正。分壓換算另需正樣本量與分量合計。未驗水汽或凝結。 |
| 血氣 · Capillary hydration | 有限接觸如何限制碳酸氫鹽與目標濃度的差距？ | [`CapillaryHydration.mixed_step`](../lean/FluidKinetics.lean#L892) · [`CapillaryHydration.residual`](../lean/FluidKinetics.lean#L911) | 非負濃度及接觸量。極限只在固定前值與目標下成立，未驗兩相迭代收斂。 |
| 腎臟 · Urinary bicarbonate | 濾過碳酸氫鹽有多少會在當步排出？ | [`RenalBalance.step`](../lean/FluidKinetics.lean#L311) · [`RenalBalance.endpoints`](../lean/FluidKinetics.lean#L328) | 共用 R1 的非負濾過量與 [0,1] 回收比例。鈉配對、碳量單筆換算與尿液載體另驗。 |
| 氣體 · Organ exchange | 組織與通過的血液可逆交換時，如何避免超出供體量？ | [`PerfusedExchange.donor_bounds`](../lean/FluidKinetics.lean#L948) · [`PerfusedExchange.regional_balance`](../lean/FluidKinetics.lean#L985) · [`PerfusedExchange.no_flow`](../lean/FluidKinetics.lean#L1004) | 以標準乾氣量配對等效血量。區域血流不可重疊。若僅血中氣量為零，仍可能由組織回流。 |
| 藥動 · Regional pass | 分區藥物交換在有限接觸下是否守恆？ | [`PerfusedExchange.donor_bounds`](../lean/FluidKinetics.lean#L948) · [`PerfusedExchange.regional_balance`](../lean/FluidKinetics.lean#L985) · [`PerfusedExchange.no_flow`](../lean/FluidKinetics.lean#L1004) | 通過及組織藥量用 mg，過床及等效容量用 L。正容量、非負載量及 [0,1] 接觸係數。未驗實際首過分配。 |
| 藥動 · Saturable pass | 單步代謝量與各產物的母藥當量如何核對？ | [`SaturablePass.removal_bounds`](../lean/FluidKinetics.lean#L1029) · [`SaturablePass.products`](../lean/FluidKinetics.lean#L1043) | 負荷正，驅動及母藥可用量非負，歸屬份額非負且和至多為一。未驗酵素參數或實際產物質量換算。 |
| 藥動 · Subcutaneous release | 皮下單步釋出後如何區分到達量與其餘去向？ | [`SaturablePass.removal_bounds`](../lean/FluidKinetics.lean#L1029) · [`SaturablePass.products`](../lean/FluidKinetics.lean#L1043) | 取負荷一及無單位接觸量，可用率為外部份額。未驗局部通透性或人體吸收曲線。 |
| 藥動 · Shared plasma | 多個局部庫同時交換時，共同血漿量是否仍非負且總量不變？ | [`MixedLevel.balance`](../lean/FluidKinetics.lean#L729) · [`MixedLevel.shared_plasma`](../lean/FluidKinetics.lean#L1069) | 所有局部庫使用同一個更新後血漿量。接觸量非負，庫存以 μmol 計。未驗解剖對應與藥效。 |
| 藥動 · Phase transfer | 兩相可逆交換如何保留供體界，何時能消去體積倒數？ | [`PhaseTransfer.donor_bounds`](../lean/FluidKinetics.lean#L1129) · [`PhaseTransfer.scaled`](../lean/FluidKinetics.lean#L1162) | 兩接觸量分別非負。逆向含體積倒數時，縮放要求體積嚴格正。零油相與實際輸入另驗。 |
| 藥效 · Receptor reserve | 單配體占據一半時，反應也會達到自身最大值的一半嗎？ | [`ReceptorReserve.response_bounds`](../lean/FluidKinetics.lean#L1215) · [`ReceptorReserve.single_ligand`](../lean/FluidKinetics.lean#L1241) | 儲備非負、解離常數正、效能在 (0,1]。半最大反應濃度等於解離常數除以一加儲備乘效能。未驗多配體競爭。 |
| 神經 · NET availability | 當游離抑制劑濃度上升時，可用轉運體比例如何改變？ | [`UnboundFraction.as_level`](../lean/FluidKinetics.lean#L789) · [`UnboundFraction.site_dependence`](../lean/FluidKinetics.lean#L810) | 抑制常數固定且為正，兩種濃度均用 nmol/L。可用比例嚴格下降，未驗神經傳遞物存量或雙向通量。 |
| 神經 · Vesicle retention | 兩條競爭的囊泡流出路徑怎樣避免重複扣除？ | [`MixedLevel.balance`](../lean/FluidKinetics.lean#L729) · [`MixedLevel.competing_exits`](../lean/FluidKinetics.lean#L1185) | 接觸量非負，兩條路徑使用相同步末留存量。守恆限於此次分配，合成與回收另記。 |
| 氣體 · Vapor split | 給定飽和蒸氣分率，何時存在唯一的沖洗前乾載氣分流比例？ | [`VaporSplit.split_bounds`](../lean/FluidKinetics.lean#L1300) · [`VaporSplit.outlet_iff`](../lean/FluidKinetics.lean#L1320) | 飽和分率在 (0,1)，目標在零與飽和之間。假定載氣正且液量充足，未驗實送濃度。 |
| 氣體 · APL spill | 單次排氣如何避免超出閾值以上的乾氣量？ | [`SaturablePass.removal_bounds`](../lean/FluidKinetics.lean#L1029) · [`SaturablePass.products`](../lean/FluidKinetics.lean#L1043) | 負載一，驅動為非負導通係數乘正步長再除以正順應性。氣體份額非負且合計至多為一，未驗實機閥動態。 |
| 液體 · Film retention | 額外水膜經過單次排水後，留存與排水量是否守恆？ | [`MixedLevel.balance`](../lean/FluidKinetics.lean#L729) · [`MixedLevel.stock_bounds`](../lean/FluidKinetics.lean#L761) | 產水折成體積後併入額外存量，排水接觸量非負。基礎膜不參與排水，未驗完全乾燥。 |
| 神經 · GABA gate | 固定正開態權重後，增加閉態權重會如何改變開態比例？ | [`UnboundFraction.as_level`](../lean/FluidKinetics.lean#L789) · [`UnboundFraction.site_dependence`](../lean/FluidKinetics.lean#L810) | 兩態權重無因次，閉態權重非負。歸一後的開態比例隨閉態權重嚴格遞減，未驗電流或鎮靜作用。 |
| 藥動 · Coronary site | 單步效應室濃度會越過游離血漿濃度嗎？ | [`CapillaryHydration.mixed_step`](../lean/FluidKinetics.lean#L892) · [`CapillaryHydration.residual`](../lean/FluidKinetics.lean#L911) | 目標濃度固定，灌流量非負，有效容積正。更新值介於兩者之間。未驗冠脈流量與藥效。 |
| 生理 · Fetal saturation | 功能性血紅素的飽和度混合後，氧分壓次序會保留嗎？ | [`FetalSaturation.mix_bounds`](../lean/FluidKinetics.lean#L1359) · [`FetalSaturation.strict_mono`](../lean/FluidKinetics.lean#L1376) | 容量分率固定，兩條曲線在同一區間嚴格遞增，包含純組分。未驗曲線本身、目標可達性或反解精度。 |
| 監測 · Optical span | 在兩個校正點之間，是否只有一個乾分率能還原吸光度？ | [`OpticalSpan.span_bounds`](../lean/FluidKinetics.lean#L1403) · [`OpticalSpan.inverse_iff`](../lean/FluidKinetics.lean#L1414) | 跨度與標準氣分率必須嚴格正。僅驗線性內插、兩端和唯一性，未驗交叉干擾或實機校正。 |
| 氣體 · HME release | 被動式熱濕交換器的單步可釋水量會超過額外蓄水嗎？ | [`SaturablePass.removal_bounds`](../lean/FluidKinetics.lean#L1029) · [`SaturablePass.products`](../lean/FluidKinetics.lean#L1043) | 負載一，驅動為吸氣量除以正交換容積。此上界適用於需求截斷前，冷凝、熱量與壓降另驗。 |
| 監測 · Baseline drift | 線性溫度漂移如何影響有限窗面積與反比估計？ | [`BaselineDrift.sample_window`](../lean/FluidKinetics.lean#L1435) · [`BaselineDrift.inverse_bounds`](../lean/FluidKinetics.lean#L1454) | 樣本時刻與寬度非負。校正面積整段嚴格正且分子正才給反比區間。背景漂移、感測延遲與窗外尾面積須分別確認。 |
| 藥動 · Membrane sorption | 藥物在膜內血液與材料間可逆轉移，單次會超過供體存量嗎？ | [`PerfusedExchange.donor_bounds`](../lean/FluidKinetics.lean#L948) | 兩庫用 mg，兩容積用 mL，材料等效分配容積嚴格正，接觸分率在 [0,1]。未驗材料飽和、競爭與化學消除。 |
| 體溫 · Bath exchange | 入口混合後再接觸浴槽，每一步都在當次兩個溫度之間嗎？ | [`CapillaryHydration.mixed_step`](../lean/FluidKinetics.lean#L892) | 溫度用 K，熱容比與導熱接觸量非負。兩次依序使用單步界，未驗整體能量守恆或回流。 |
| 凝血 · Calcium activation | 固定游離鈣時，單步轉成 Xa 的量會超過可用的因子 X 嗎？ | [`SaturablePass.removal_bounds`](../lean/FluidKinetics.lean#L1029) | 可用量用 nmol，負載一，非負活化速率乘時間為驅動。未驗鈣消耗或抑制反應。 |
| 凝血 · Wound seal | 單步形成與再開啟同時發生時，封閉面積比例是否仍在零與一之間？ | [`JunctionState.implicit_step`](../lean/Nociception.lean#L244) | 原比例在 [0,1]，速率和步長皆非負。只驗封閉比例，未驗纖維蛋白生成或實際失血。 |
| 電解質 · Citrate charge | 固定價態下，配對與排出枸櫞酸時如何維持局部電荷帳？ | [`CitrateCharge.pair_invariant`](../lean/FluidKinetics.lean#L1537) · [`CitrateCharge.neutral_removal`](../lean/FluidKinetics.lean#L1553) | 鈣鎂各為二價，枸櫞酸為三價陰離子。僅以鈉配平且鈉量足夠時，未配對 u、配對 p 的移出需同步移出 3u+p 的鈉。未驗全液電中性。 |
| 電解質 · Citrate pair | 同時移出未配對與鈣配對的枸櫞酸，如何不重複扣除鈣？ | [`CitratePair.unpaired_bounds`](../lean/FluidKinetics.lean#L1488) · [`CitratePair.transfer`](../lean/FluidKinetics.lean#L1503) | 每份複合物含等莫耳鈣和枸櫞酸，兩路分別受供體限制。以共同體積為基準，未驗結合常數。 |
| 腎臟 · Urinary citrate | 如何核對兩種枸櫞酸的尿中排出量？ | [`RenalBalance.step`](../lean/FluidKinetics.lean#L311) · [`RenalBalance.endpoints`](../lean/FluidKinetics.lean#L328) | 各成分的濾過量為非負且不大於可用量，重吸收比例在 [0,1]。需另外核對共同鈉、水與腎外清除。 |
| 氣體 · Wet resistance | 固定含水比例時，雙向氣流的壓降是否耗散且隨流量不減？ | [`WetResistance.passive`](../lean/FluidKinetics.lean#L1582) | 乾阻及增益非負，含水比例在 [0,1]。採用步初值，沒有驗證含水動力學或實測壓降。 |
| 氣體 · Valve flow | 截頂後的閥流量是否保序，何時共用壓力至多有一個解？ | [`ValveFlow.capped`](../lean/FluidKinetics.lean#L1609) · [`ValveFlow.residual_strict`](../lean/FluidKinetics.lean#L1626) | 非負導通度與有效正向壓差，固定非負流量上限。正順應性且各端流量滿足指定方向時，殘差嚴格遞增。未驗零點存在性。 |
| 氣體 · Junction leak | 同時有儲氣變化及向外漏氣時，如何由病人端位移回算機器端位移？ | [`JunctionLeak.balance`](../lean/FluidKinetics.lean#L1658) | 同一時間段及體積基準。病人端與儲量變化可正可負，漏氣非負。未驗混合氣體組成或斷線後的邊界。 |
| 氣體 · Phase volume | 定溫密閉容器內，何種總量可由飽和氣相與液相共同容納？ | [`PhaseVolume.inventory`](../lean/FluidKinetics.lean#L1688) | 容積正，固定液相莫耳密度大於正氣相密度，總量位於兩純相端點之間。全液相只作數學極限。 |
| 呼吸 · Breath load | 恆流吸氣時，給定末端壓力預算最多能達到多少容積？ | [`BreathLoad.feasible`](../lean/FluidKinetics.lean#L1728) | 順應性與吸氣時間嚴格正，阻力及可用壓力非負。未驗實際波形、死腔或氣體交換。 |
| 循環 · Vascular gain | 延遲後的張力如何限制一次增益後的血管阻力？ | [`VascularGain.bounds`](../lean/FluidKinetics.lean#L1767) | 使用當步正基準阻力、非負增益和 [0,1] 張力，只放大一次。未驗個別反射方向或效應大小。 |
| 氧供 · Bed uptake | 單一區域的需氧量和可提取供給同時受限時，攝取量的上限是多少？ | [`BedUptake.minimum`](../lean/FluidKinetics.lean#L1796) | 差距必須是同一時刻的需求與容量之差的絕對值。提取比例在 [0,1] 時，移除後輸送量非負。 |
| 氧供 · Pooling bias | 先合併各區的氧供需再算攝取量，何時會高估？ | [`PoolingBias.identity`](../lean/FluidKinetics.lean#L1834) | 各區獨立、同一時刻且需求與容量非負。同時存在缺額與餘裕時，偏差嚴格為正。未推定氧債。 |
| 代謝 · Bed glycolysis | 有限葡萄糖由多區共同使用時，如何限制各區提取量？ | [`BedGlycolysis.local_bounds`](../lean/FluidKinetics.lean#L1881) · [`BedGlycolysis.proportional`](../lean/FluidKinetics.lean#L1898) | 各區先取需求和可提取上限的較小值，總量超過共同庫才等比例縮小。未驗細胞內庫及實際反應。 |
| 代謝 · Muscle share | 先指定肌肉需氧份額，其他器官的需求如何保持總和不變？ | [`MuscleShare.allocation`](../lean/FluidKinetics.lean#L1939) | 肌肉份額在 [0,1]，其餘權重非負且和嚴格正。份額不代表實際灌流或耗氧。 |
| 代謝 · ATP recovery | 實際生成的 ATP 有多少可用來回補先前的儲量缺口？ | [`AtpRecovery.storage`](../lean/FluidKinetics.lean#L1982) | 氧化、糖解生成和水解都用 mmol。生成不超過水解加舊缺額時，淨儲存正部不超過舊缺額。未驗轉換效率。 |
| 氧供 · Bed recovery | 恢復請求連續未獲供應時，如何避免重複累加氧債？ | [`BedRecovery.fresh_deficit`](../lean/FluidKinetics.lean#L2015) · [`BedRecovery.credit`](../lean/FluidKinetics.lean#L2045) | 以同期間的氧量核對，延後部分不列為新缺額。抵扣需獨立確認實際回補氧當量，且不超過已服務的恢復請求。 |
| 氣體 · Route residual | 動靜脈兩側的氣體總量平衡，是否足以排除回流位置錯誤？ | [`RouteResidual.worst`](../lean/BloodGas.lean#L176) · [`RouteResidual.cancellation`](../lean/BloodGas.lean#L212) | 同一氣體、時段與體積基準。等量反向誤差在合計中相消，兩庫最大絕對誤差仍能檢出。預期路由及數值容許須另定。 |
| 血漿 · Carrier share | 只在血漿中的溶質，何時能用全血抽取比例換算移出量？ | [`CarrierShare.withdrawal`](../lean/FluidKinetics.lean#L2075) | 均勻腔內與抽取血的血漿分率相同且嚴格正，抽取不超過腔內容積。局部不均時需另列載體量。 |
| 血漿 · Mixing order | 先混合入口再抽取，與按原濃度計算的抽取量相差多少？ | [`MixingOrder.contrast`](../lean/FluidKinetics.lean#L2116) · [`MixingOrder.direction`](../lean/FluidKinetics.lean#L2145) | 以每 L 全血的量濃度比較。同一體積基準，入口與抽取皆正時，差值符號取決於兩個濃度的高低。比較值不重複出帳。 |
| 體溫 · Bypass enthalpy | 抽取與回流的熱容量不等，改變參考溫度對患者熱帳有何影響？ | [`BypassEnthalpy.reference_shift`](../lean/FluidKinetics.lean#L2178) · [`BypassEnthalpy.circuit_balance`](../lean/FluidKinetics.lean#L2193) | 各端採相同參考和同一筆實際轉移。患者單邊淨焓隨參考平移而變，合併患者、槽及膜血後只剩外浴熱。 |
| 體溫 · Core capacity | 體外循環改變血量時，如何核對核心溫升與能量收支？ | [`CoreCapacity.energy_balance`](../lean/FluidKinetics.lean#L2219) · [`CoreCapacity.mixing_bounds`](../lean/FluidKinetics.lean#L2242) | 抽取熱容量須嚴格小於原核心容量。無其他熱且僅抽血時，核心溫度不變。未驗理想混合或臨床測溫。 |
| 氣體 · Anion exchange | 兩相水合速度不同時，氯與碳酸氫根交換會有多個可行解嗎？ | [`AnionExchange.feasible_root`](../lean/FluidKinetics.lean#L2294) · [`AnionExchange.closed_form`](../lean/FluidKinetics.lean#L2339) · [`AnionExchange.unique_solution`](../lean/FluidKinetics.lean#L2366) · [`AnionExchange.phase_balance`](../lean/FluidKinetics.lean#L2389) | 固定水量與目標下，四庫非負的解唯一。轉移可正可負，總氯守恆。未驗整體酸鹼及氣體聯立解。 |
| 體液 · Erythrocyte transit | 紅血球與血漿有限接觸時，水移方向如何對應出口滲透濃度差？ | [`ErythrocyteTransit.coordinate_iff`](../lean/FluidKinetics.lean#L2437) · [`ErythrocyteTransit.phase_volumes`](../lean/FluidKinetics.lean#L2486) · [`ErythrocyteTransit.outlet_direction`](../lean/FluidKinetics.lean#L2505) | 入口與候選出口相水及有效量皆正。有限正接觸時細胞內有效滲透濃度較高則吸水，兩相總水守恆。未驗人體時間常數或整體聯立解。 |

## 尚未採用的外部來源

compare 表示待核對前提，其餘標記表示用途或授權待釐清。均未列為已驗。

- [Pereste-Health/clinlean · k3Not_involutive](https://github.com/Pereste-Health/clinlean/blob/24a8aa4deb073164d0182daf6be66deb2b92e73d/ClinLean/Proofs.lean#L5) — compare
- [Takeo140/Mathematical-Medicine · genome_structure_conserved](https://github.com/Takeo140/Mathematical-Medicine/blob/cb83a04b0e017d2b83bdc05443768fb5e56517d4/AGDR.lean#L89) — exploratory
- [hwenchi/mediLEAN · Urgency.rank_le_three](https://github.com/hwenchi/mediLEAN/blob/4be7024a91a9b4dd55459daf9e59803a892d464c/MediLean/Core/Urgency.lean#L22) — license-review
- [lyb2901624346-ui/open-physiology-lean · radiusRatioReverse](https://github.com/lyb2901624346-ui/open-physiology-lean/blob/1cd1ac22e859d3586e678318c3c256277d510e93/physiology-pilot/proofs/Circulation.lean#L150) — compare
- [lyb2901624346-ui/open-physiology-lean · equalPressure](https://github.com/lyb2901624346-ui/open-physiology-lean/blob/1cd1ac22e859d3586e678318c3c256277d510e93/physiology-pilot/proofs/Respiration.lean#L7) — compare
- [lyb2901624346-ui/open-physiology-lean · positiveGradient](https://github.com/lyb2901624346-ui/open-physiology-lean/blob/1cd1ac22e859d3586e678318c3c256277d510e93/physiology-pilot/proofs/Respiration.lean#L8) — compare
- [mark-hallam/stoodfast-lean · alpha_add_beta](https://github.com/mark-hallam/stoodfast-lean/blob/7b1c15a06b9442f39abb4b79c4e30c23312b3252/Stoodfast/Medicine/TwoCompartment.lean#L98) — compare
- [mark-hallam/stoodfast-lean · alpha_mul_beta](https://github.com/mark-hallam/stoodfast-lean/blob/7b1c15a06b9442f39abb4b79c4e30c23312b3252/Stoodfast/Medicine/TwoCompartment.lean#L103) — compare
- [mark-hallam/stoodfast-lean · biexp_hasDerivAt](https://github.com/mark-hallam/stoodfast-lean/blob/7b1c15a06b9442f39abb4b79c4e30c23312b3252/Stoodfast/Medicine/TwoCompartment.lean#L134) — compare
- [mark-hallam/stoodfast-lean · twoComp_solves](https://github.com/mark-hallam/stoodfast-lean/blob/7b1c15a06b9442f39abb4b79c4e30c23312b3252/Stoodfast/Medicine/TwoCompartment.lean#L153) — compare
- [mark-hallam/stoodfast-lean · conc_biexp](https://github.com/mark-hallam/stoodfast-lean/blob/7b1c15a06b9442f39abb4b79c4e30c23312b3252/Stoodfast/Medicine/TwoCompartment.lean#L224) — compare
- [mark-hallam/stoodfast-lean · twoComp_unique](https://github.com/mark-hallam/stoodfast-lean/blob/7b1c15a06b9442f39abb4b79c4e30c23312b3252/Stoodfast/Medicine/TwoCompartment.lean#L177) — compare
- [mark-hallam/stoodfast-lean · auc_twoComp](https://github.com/mark-hallam/stoodfast-lean/blob/7b1c15a06b9442f39abb4b79c4e30c23312b3252/Stoodfast/Medicine/TwoCompartment.lean#L258) — compare
- [mark-hallam/stoodfast-lean · mass_balance_twoComp](https://github.com/mark-hallam/stoodfast-lean/blob/7b1c15a06b9442f39abb4b79c4e30c23312b3252/Stoodfast/Medicine/TwoCompartment.lean#L264) — compare
- [richardsondx/lean-medicine · dose_response_monotone](https://github.com/richardsondx/lean-medicine/blob/a73cadef1100beb92ca9978b6d0e29623be716f0/lean/Medicine/Core.lean#L822) — compare
- [skoba/sanri · assessed_iff](https://github.com/skoba/sanri/blob/50c5a709f15e4f5deac6eb4484ea9930d3e3bbc4/Sanri/CaseStudies/OutpatientBloodTests.lean#L373) — administrative
- [takashi-ogawa-md/d2cc-lean · theorem1_general](https://github.com/takashi-ogawa-md/d2cc-lean/blob/491360f8bf6b86e7ebf16c2bc13044154d1f6699/D2cc/Theorems1to7.lean#L2054) — compare
