# EDR Limits

**English** · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · [한국어](README.ko.md) · [Русский](README.ru.md)

A Lean 4 reduction from the halting problem to virus detection, with proofs of the limits of EDR and the conditions for blocking exact self-copies at runtime.

[From the Halting Problem to Virus Detection](paper/EDR.en.md) · [PDF](output/pdf/EDR.en.pdf) · [Lean proofs](EDR.lean) · [Axiom audit](Audit.lean) · [To the reader](TO_READERS.md)

**Can endpoint detection and response (EDR) decide once, before launch, which programs could ever copy themselves?** No algorithm can always answer correctly in this model, even if every program under inspection terminates on every input. A monitor can still block exactly the prohibited writes if it sees the true source and full output of every request and can intervene before the write takes effect.

## The reduction

The model has one empty target slot. An output of zero leaves it alone. A positive output installs the program whose code is one less than that value. The predicate $V(c)$ holds if some input makes program $c$ emit its own code plus one. The model prohibits all such copies and uses only mathematical objects. It requires no binaries or malware samples.

Given program $p$ and input $x$, construct a total program $f(p,x)$. Each input supplies a budget for a single bounded evaluation. Kleene’s second recursion theorem and the parameter theorem let the generated program obtain its exact tag. The transformation is a primitive recursive injection.

$$
\operatorname{Halts}(p,x)\ \Longleftrightarrow\ V(f(p,x)).
$$

| Original instance | Generated program | Required verdict |
| --- | --- | --- |
| Diverges | Returns zero on every input | Allow |
| Halts | Returns its own tag on all sufficiently large inputs | Block |

One perfect verdict would solve the halting problem. Even if dangerous programs can wait forever, eventually granting irrevocable permission to every silent program while never admitting a persistent copier would semi-decide nonhalting.

## What Lean checks

| Module | Results |
| --- | --- |
| [Model.lean](EDR/Model.lean) | `not_extensional` shows that two codes computing the same partial function can have different labels. Rice’s theorem cannot be applied directly. |
| [Reduction.lean](EDR/Reduction.lean) | `halting_zero_diagonal` gives a diagonal proof. `total_reduction` produces only total programs, and `halts_oneOne_virus` proves $H\leq_1 V$. |
| [Recognition.lean](EDR/Recognition.lean) | `virus_re`, `virus_complete` and `virus_not_co_re` establish completeness for computably enumerable predicates and show that the complement is not computably enumerable. |
| [SingleRun.lean](EDR/SingleRun.lean) | For a fixed input, the question is undecidable on arbitrary partial programs. Under a termination promise, `inspectRun_spec` gives a simulation test. |
| [Admission.lean](EDR/Admission.lean) | `no_perfect_release` rules out perfect admission. `unbounded_errors` gives infinitely many errors on total program codes for every total computable binary classifier. |
| [Enforcement.lean](EDR/Enforcement.lean) | `committed_iff` proves exact blocking under complete mediation. `output_only_impossible` shows why seeing the output alone is insufficient. |

Infinitely many errors imply neither a lower bound on a deployed system’s error rate nor a counterexample shared by all systems. Applying this result to a concrete product requires a faithful encoding of these instances and a policy that distinguishes the two classes. Restricted languages, finite benchmarks and revocable permissions require separate analysis.

## Verify the proofs

Install Git and [Elan](https://lean-lang.org/install/manual/). `lean-toolchain` pins Lean 4.37.1. `lake-manifest.json` locks mathlib v4.37.1 and its dependencies. The first build needs internet access. From the repository root run

```sh
lake exe cache get Mathlib.Computability.Halting Mathlib.Computability.Reduce
lake build
lake env lean Audit.lean
lake env leanchecker -v EDR
```

The first command fetches the relevant binary cache. `Audit.lean` checks both budgets in Section 3.3 and inspects the transitive axiom dependencies of public `EDR` declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The last command replays the project modules in Lean’s kernel. See the [verification workflow](.github/workflows/verify.yml).

If you use the portable Windows toolchain extracted under `.local`, first run this in the same PowerShell session.

```powershell
$env:Path = "$PWD\.local\lean-4.37.1-windows\bin;$env:Path"
```

## Rebuild the papers

The optional [PDF renderer](paper/render.py) uses Python 3.10 on Windows. The five editions use SimSun, Microsoft YaHei, Yu Gothic, Malgun Gothic, Segoe UI, Times New Roman, Consolas and Matplotlib’s STIX math fonts. Lean verification is independent of Python.

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r paper/requirements.txt
.\.venv\Scripts\python.exe paper/render.py
```

This builds all five PDFs. Use `python paper/render.py en` in the virtual environment for English alone. The accepted codes are `zh`, `ja`, `en`, `ko` and `ru`. See Section 7 of the [paper](paper/EDR.en.md) for references and the index of Lean declarations.
