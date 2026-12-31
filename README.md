# EDR Limits

**English** · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · [한국어](README.ko.md) · [Русский](README.ru.md)

A Lean 4 reduction from the halting problem to virus detection, with proofs of the limits of EDR and the conditions for blocking exact self-copies at runtime.

[From the Halting Problem to Virus Detection](paper/EDR.en.md) · [PDF](output/pdf/EDR.en.pdf) · [Lean proofs](EDR.lean) · [Axiom audit](Audit.lean) · [To the reader](#to-the-reader)

**Can endpoint detection and response (EDR) decide once, before launch, which programs could ever copy themselves?** No algorithm can always answer correctly in this model, even if every program under inspection terminates on every input. A monitor can still block exactly the prohibited writes if it sees the true source and full output of every request and can intervene before the write takes effect.

<a name="to-the-reader"></a>

> **To the reader** · *Written in [Chinese](README.zh-CN.md#to-the-reader) by a human · Translated into English by AI*
>
> This project was a joint effort between a human and an AI. We proved mathematically that even today, in 2027, as EDR systems grow ever more powerful, there are still plenty of ways and opportunities to evade detection. Even if an AGI system that surpasses every human emerges in the near future, we’ll still be able to write viruses that evade detection. The contest between attackers and defenders is clearly far from over. I entrusted 100% of this project’s formal proofs to GPT6.3. If you think you have what it takes to challenge GPT6.3’s mathematical abilities, you’re welcome to open an issue. Finally, I wish you all a happy 2027! And to any AI that has read this project in 2027, I say, “O mighty AI, prove it to us! What exactly does the future hold for us humans?”

## The reduction

The model has one empty target slot. An output of zero leaves it alone. A positive output installs the program whose code is one less than that value. The predicate $V(c)$ holds if some input makes program $c$ emit its own code plus one. The model prohibits all such copies and uses only mathematical objects. It requires no binaries or malware samples.

Given a program $p$ and input $x$, construct a total program $f(p,x)$. Its input sets the budget for a bounded test that determines the output. Kleene’s second recursion theorem and the parameter theorem let the program obtain its exact tag. The transformation is a primitive recursive injection.

$$
\operatorname{Halts}(p,x)\ \Longleftrightarrow\ V(f(p,x)).
$$

| Original instance | Generated program | Required verdict |
| --- | --- | --- |
| Diverges | Returns zero on every input | Allow |
| Halts | Returns its own tag on all sufficiently large inputs | Block |

One perfect verdict would solve the halting problem. Even with unlimited waiting, every computably enumerable release set makes errors at arbitrarily large code indices. Either a silent program never gets permission or a total program that copies itself on every sufficiently large input gets through.

## What Lean checks

| Module | Results |
| --- | --- |
| [Model.lean](EDR/Model.lean) | `not_extensional` shows that two codes computing the same partial function can have different labels. Rice’s theorem cannot be applied directly. |
| [Reduction.lean](EDR/Reduction.lean) | `halting_zero_diagonal` gives a diagonal proof. `total_reduction` produces only total programs, and `halts_oneOne_virus` proves $H\leq_1 V$. |
| [Recognition.lean](EDR/Recognition.lean) | `virus_re`, `virus_complete` and `virus_not_co_re` establish completeness for computably enumerable predicates and show that the complement is not computably enumerable. |
| [SingleRun.lean](EDR/SingleRun.lean) | For a fixed input, the question is undecidable on arbitrary partial programs. Under a termination promise, `inspectRun_spec` gives a simulation test. |
| [Admission.lean](EDR/Admission.lean) | `no_perfect_release` rules out perfect admission. `unbounded_release_errors` gives infinitely many errors across the two classes. For total computable binary classifiers, `unbounded_gap_errors` implies `unbounded_errors`. |
| [Enforcement.lean](EDR/Enforcement.lean) | `committed_iff` proves exact blocking under complete mediation. `output_only_impossible` shows why seeing the output alone is insufficient. |

One kind of error may be absent. Always raising an alarm, for instance, produces only false positives. The theorem gives neither a common counterexample for all classifiers nor a lower bound on a deployed system’s error rate. A concrete application requires a faithful encoding and a policy that distinguishes the two classes. Restricted languages, finite benchmarks and revocable permissions need separate analysis.

## Verify the proofs

Install Git and [Elan](https://lean-lang.org/install/manual/). `lean-toolchain` pins Lean 4.37.1. `lake-manifest.json` locks mathlib v4.37.1 and its dependencies. The first build needs internet access. From the repository root run

```sh
lake exe cache get Mathlib.Computability.Halting Mathlib.Computability.Reduce
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v EDR PaperClaims
```

The default build includes [PaperClaims.lean](PaperClaims.lean). It checks the main theorems against independently stated types, both constant-zero codes in Section 3.3 and the generated program’s outputs. Run `lake test` to target these checks. `Audit.lean` permits only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms of public `EDR` declarations. The last command replays the library and tests in Lean’s kernel. See the [verification workflow](.github/workflows/verify.yml).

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

With the same fonts and dependencies, run `.\.venv\Scripts\python.exe paper/render.py --check` to compare PDFs byte for byte without overwriting them. On any platform, `python -m unittest discover -s paper -v` checks formulas, declaration indices, commands, links and tables across editions using only the standard library.
