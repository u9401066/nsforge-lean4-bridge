# NSForge Lean Bridge

[引用方式 · Cite this software](CITING.md) · [BibTeX](CITATION.bib)

Searchable Lean 4 proofs for clinical mathematics. Each entry links to a formal statement, its assumptions, a source revision and the limits of the claim.

[Proof reuse · 查重與重播](docs/reuse-review.md) · [Clinical questions · 臨床問題](docs/clinical.md) · [Proof inventory](docs/proof-catalog.md) · [Physiology replays · 生理重播](docs/physiology-queue.md) · [Pressure and gas exchange](docs/physiology/136.md) · [Oxygen demand and tissue gain](docs/physiology/137.md) · [Delayed collection](docs/physiology/138.md) · [Pulse and water recovery](docs/physiology/139.md) · [Regional oxygen shortfall](docs/physiology/140.md) · [Pressure offset and oxygen bounds](docs/physiology/141.md) · [Upstream sources](docs/external-reuse.md) · [Open questions](docs/proof-gaps.md) · [Agent contract](agent-contract.json)

## Architecture and workflow

**What is searchable**

```mermaid
flowchart LR
    N1["Lean declarations"] --> N2["Proof reports"] --> N3["Catalog"]
    N3 --> N4["Clinical index"]
    N4 --> N7["Fixed histories and feedback envelopes"]
    N6 --> N8["Interval replays and counterexamples"]
    N5["External sources"] --> N6["Reuse review"]
```

**Before adding a proof**

```mermaid
flowchart LR
    N1["Search existing statements"] --> N2["Compare types and assumptions"]
    N2 --> N3["Reuse and cite"]
    N2 --> N4["Record the missing claim before proving"]
```

### Example output

The local Bayes search returns the declaration, source location and assumptions. No new Lean build runs here.

![The local Bayes search returns the declaration, source location and assumptions](docs/screenshots/bayes.png)

A local catalog query separates checked and pending declarations and lists the three declarations in Windkessel.

![A local catalog query separates checked and pending declarations and lists the three declarations in Windkessel.](docs/screenshots/proofs.png)

## Find a result

| Question | Start here |
|---|---|
| Can likelihood ratios be multiplied for two positive tests? | [Diagnostic tests and conditional dependence](lean/DiagnosticTests.lean) |
| Can two displays detect a common pressure drift? | [Sharp four-reading error bound and common-shift invariance](lean/Windkessel.lean#L26) · [reuse review](reviews/Windkessel.json) |
| Does pressure determine resistance and compliance? | [Windkessel scaling](lean/Windkessel.lean) |
| Can two exact concentrations identify clearance and volume? | [One-compartment bolus](lean/Convolution.lean#L199) |
| Can conductivity and electrode distance be recovered from voltage alone? | [Joint scale ambiguity](docs/physiology/124.md) |
| Can other leads predict a held-out lead as the heart vector changes? | [Simultaneous prediction, field mismatch and control-only bounds](docs/physiology/129.md) |
| How many mechanisms could survive a scalar reading? | [Worst overlap with repeated labels and unbounded predictions](docs/physiology/125.md) |
| Can one stroke identify elastance and filling volume? | [Unilateral ejection, inverse ambiguity and an inventory error bound](docs/physiology/126.md) |
| Can a fixed flow determine valve area without a pressure drop? | [Feasible areas for a square-root flow relation](docs/physiology/127.md) |
| Which weights preserve delivered amounts? | [Whole-product and supernatant carriers](docs/physiology/128.md) |
| What bounds apply to pulse pressure variation? | [Pulse variation](lean/PulseVariation.lean) |
| Which assumptions imply a unique infusion solution? | [Infusion and repeated dosing](lean/DosingKinetics.lean) |
| Does a change in fractionation preserve model BED? | [Radiobiology](lean/Fractionation.lean) |
| Can effect-site concentration stay above plasma after a drop? | [RK4 counterexample](lean/EffectSiteBoundedness.lean) |

The [clinical index](docs/clinical.md) maps questions to named mathematical results and explicit assumptions. It separates locally checked adaptations from unverified leads. Coverage counts refer to the published source snapshot. A proof about real arithmetic does not certify clinical efficacy, device software, a population assumption or a treatment decision.

## Search and verify locally

Use Python 3.11+ and the Lean version in [lean-toolchain](lean-toolchain). The queries below read local files. No service, database, patient data or API key is needed.

```sh
python3 scripts/clinical_index.py --find Bayes --status checked
python3 scripts/clinical_index.py --find 後驗
python3 scripts/clinical_index.py --find twoComp --status unverified
```

The authoritative sources are the `.lean` files. [Clinical JSONL](docs/clinical.jsonl) stores one record per curated result or lead. [TSV](docs/proofs.tsv) covers the wider source tree, including pending declarations and private helpers. Pending names are lexical, and absence from a search does not establish novelty.

For independent review, install Lean via [elan](https://lean-lang.org/install/), fetch the relevant Mathlib cache and replay just the selected module. Review its status, hypotheses and transitive axioms before citation.

```sh
lake exe cache get Mathlib.Tactic
lake env python3 scripts/check_proofs.py DiagnosticTests
```

[Verification rules](docs/responsibilities.md) explain source hashes, module selection, joint imports and local contribution checks. Cite the Git commit, module and fully qualified declaration. Retain clinical evidence and numerical error analyses separately.

## Licensing

Original contributions are released under [Apache-2.0](LICENSE). Selected third-party proofs retain their original terms. See [NOTICE](NOTICE), [licenses](licenses/) and [the source lock](docs/upstream.lock.json). The example Python package is independent of proof checking.
