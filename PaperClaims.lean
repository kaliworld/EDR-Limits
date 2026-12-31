module

import EDR

/-!
Statement checks for EDR Limits. These examples consume the project results at
the types promised by the paper. Keep the independent type annotations when
editing proofs. This module runs in the default build and via `lake test`.
It is deliberately separate from the public EDR library.
-/

open Nat.Partrec (Code)
open Nat.Partrec.Code
open EDR

set_option warningAsError true

-- §2. Pin the meaning of the predicates as well as the names of the results.
example (c : Code) : tag c = Encodable.encode c + 1 := rfl
example (a : Instance) : Halts a ↔ (eval a.1 a.2).Dom := Iff.rfl
example (c : Code) : Virus c ↔ ∃ n, tag c ∈ eval c n := Iff.rfl
example (c : Code) : Total c ↔ ∀ n, (eval c n).Dom := Iff.rfl
example (c : Code) : Quiet c ↔ ∀ n, eval c n = Part.some 0 := Iff.rfl
example (c : Code) : PersistentCopy c ↔
    ∃ k, ∀ n, k ≤ n → eval c n = Part.some (tag c) := Iff.rfl

example : ∃ p q : Code, eval p = eval q ∧ Virus p ∧ ¬ Virus q := EDR.not_extensional
example : ¬ ComputablePred (fun c : Code => (eval c 0).Dom) := EDR.halting_zero_diagonal

-- §3. Theorem 1 and the stronger properties of the same construction used in §5.
example (a : Instance) (n : ℕ) :
    reached a n = (evaln n a.1 a.2).isSome := rfl
example :
    ∃ f : Instance → Code, Primrec f ∧ Function.Injective f ∧
      ∀ a n, eval (f a) n = Part.some (bif reached a n then tag (f a) else 0) :=
  EDR.uniform_specialization
example :
    ∃ f : Instance → Code, Primrec f ∧ Function.Injective f ∧
      ∀ a, Total (f a) ∧ (Halts a ↔ Virus (f a)) :=
  EDR.total_reduction
example :
    ∃ f : Instance → Code, Primrec f ∧ Function.Injective f ∧
      ∀ a, Total (f a) ∧ (Halts a → PersistentCopy (f a)) ∧ (¬ Halts a → Quiet (f a)) :=
  EDR.gap_reduction

-- §3.3. Check the exact option values and the two outputs for one and the same code.
private theorem budget_two : evaln 2 .zero 2 = none := by
  rw [evaln.eq_2]
  rfl

private theorem budget_three : evaln 3 .zero 2 = some 0 := by
  rw [evaln.eq_2]
  rfl

example : ∃ c, Total c ∧ eval c 2 = Part.some 0 ∧ eval c 3 = Part.some (tag c) := by
  obtain ⟨f, _, _, hf⟩ := uniform_specialization
  let a : Instance := (.zero, 2)
  have hn : reached a 2 = false := by
    change (evaln 2 .zero 2).isSome = false
    rw [budget_two]
    rfl
  have hy : reached a 3 = true := by
    change (evaln 3 .zero 2).isSome = true
    rw [budget_three]
    rfl
  exact ⟨f a, fun n => by rw [hf]; exact trivial,
    by rw [hf, hn]; rfl, by rw [hf, hy]; rfl⟩

-- A different constant-zero program needs more fuel. The intermediate value 3
-- becomes the input to the outer constant-zero operation.
example : (∀ n, eval (.comp .zero .succ) n = Part.some 0) ∧
    evaln 3 (.comp .zero .succ) 2 = none ∧
    evaln 4 (.comp .zero .succ) 2 = some 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    change (Part.some (n + 1)).bind (fun _ => Part.some 0) = Part.some 0
    simp
  · rw [evaln.eq_7, evaln.eq_3]
    change evaln 3 .zero 3 = none
    rw [evaln.eq_2]
    rfl
  · rw [evaln.eq_7, evaln.eq_3]
    change evaln 4 .zero 3 = some 0
    rw [evaln.eq_2]
    rfl

-- §4. Both sides of the recognition and fixed-input results.
example : Halts ≤₁ Virus := EDR.halts_oneOne_virus
example : ¬ ComputablePred Virus := EDR.virus_undecidable
example : REPred Virus := EDR.virus_re
example {α : Type} [Primcodable α] {P : α → Prop} (h : REPred P) : P ≤₁ Virus :=
  EDR.virus_complete h
example : ¬ REPred (fun c => ¬ Virus c) := EDR.virus_not_co_re
example (n : ℕ) (c : Code) : CopiesAt n c ↔ tag c ∈ eval c n := Iff.rfl
example (n : ℕ) : ¬ ComputablePred (CopiesAt n) := EDR.fixed_input_undecidable n
example (n : ℕ) : Partrec (inspectRun n) := EDR.inspectRun_partrec n
example (n : ℕ) (c : Code) :
    ((inspectRun n c).Dom ↔ (eval c n).Dom) ∧
    (true ∈ inspectRun n c ↔ CopiesAt n c) := EDR.inspectRun_spec n c

-- §5. Preserve the two admission guarantees and the lower bound in Corollary 4.1.
example {allow : Code → Prop} (he : REPred allow) :
    ¬ ((∀ c, Quiet c → allow c) ∧ (∀ c, Total c → PersistentCopy c → ¬ allow c)) :=
  EDR.no_perfect_release he
example {check : Code → ℕ → Bool} (hc : Computable₂ check) :
    ¬ PerfectRelease (fun c => ∃ w, check c w = true) :=
  EDR.no_release_certificates hc
example {d : Code →. Bool} (hd : Partrec d) :
    ¬ (∀ c, Total c → (false ∈ d c ↔ ¬ Virus c)) := EDR.no_partial_detector hd
example (k : ℕ) {allow : Code → Prop} (he : REPred allow) :
    ∃ c, k ≤ Encodable.encode c ∧
      ((Quiet c ∧ ¬ allow c) ∨ (Total c ∧ PersistentCopy c ∧ allow c)) :=
  EDR.unbounded_release_errors k he
example (k : ℕ) {d : Code → Bool} (hd : Computable d) :
    ∃ c, k ≤ Encodable.encode c ∧
      ((Quiet c ∧ d c = true) ∨ (Total c ∧ PersistentCopy c ∧ d c = false)) :=
  EDR.unbounded_gap_errors k hd
example (k : ℕ) {d : Code → Bool} (hd : Computable d) :
    ∃ c, k ≤ Encodable.encode c ∧ Total c ∧
      ((Virus c ∧ d c = false) ∨ (¬ Virus c ∧ d c = true)) :=
  EDR.unbounded_errors k hd
example {d : Code → Bool} (hd : Computable d) :
    ∃ c, Total c ∧ ((Virus c ∧ d c = false) ∨ (¬ Virus c ∧ d c = true)) :=
  EDR.detector_error hd

-- The two constant classifiers each make only one kind of error.
example (k : ℕ) : ∃ c, k ≤ Encodable.encode c ∧ Quiet c := by
  simpa using EDR.unbounded_gap_errors k (Computable.const true)

example (k : ℕ) : ∃ c, k ≤ Encodable.encode c ∧ Total c ∧ PersistentCopy c := by
  simpa using EDR.unbounded_gap_errors k (Computable.const false)

-- §6. Policy, mediation, and information.
example : Primrec₂ deny := EDR.deny_primrec
example (c : Code) (y : ℕ) : deny c y = true ↔ y = tag c := EDR.deny_iff c y
example (c : Code) (n y : ℕ) :
    y ∈ committed c n ↔ y ∈ eval c n ∧ y ≠ tag c := EDR.committed_iff c n y
example {c : Code} (hc : ¬ Virus c) (n : ℕ) :
    committed c n = eval c n := EDR.transparent_when_clean hc n
example {E O : Type} (obs : E → O) (bad : E → Prop) :
    (∃ guard : O → Prop, ∀ e, guard (obs e) ↔ bad e) ↔
    (∀ e e', obs e = obs e' → (bad e ↔ bad e')) :=
  EDR.observation_criterion obs bad
example : ¬ ∃ guard : ℕ → Prop, ∀ c n y, y ∈ eval c n → (guard y ↔ y = tag c) :=
  EDR.output_only_impossible

-- Two distinctions that matter in the proof of Theorem 4.
-- A constant positive result can be clean without being quiet.
example : ∃ c, Total c ∧ ¬ Virus c ∧ ¬ Quiet c := by
  let c := Code.const 1
  have ec (n : ℕ) : eval c n = Part.some 1 := eval_const 1 n
  have pos : 0 < Encodable.encode c := (encode_lt_comp .succ .zero).2
  have lt : 1 < tag c := Nat.succ_lt_succ pos
  refine ⟨c, fun n => by rw [ec]; exact trivial, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    rw [ec, Part.mem_some_iff] at hn
    exact (ne_of_gt lt) hn
  · intro h
    have eq := h 0
    simp [ec] at eq

-- Identity has a single witness, although it is total.
example : ∃ c, Total c ∧ Virus c ∧ ¬ PersistentCopy c := by
  refine ⟨Code.id, fun n => by rw [eval_id]; exact trivial,
    ⟨tag Code.id, Part.eq_some_iff.mp (eval_id _)⟩, ?_⟩
  rintro ⟨k, h⟩
  have eq := (h k le_rfl).trans (h (k + 1) (Nat.le_succ k)).symm
  simp at eq

-- §5.1 needs the computability hypothesis. Classical logic gives a total
-- mathematical truth function, with no claim that it is computable.
example : ∃ d : Code → Bool, ∀ c, d c = true ↔ Virus c := by
  classical
  exact ⟨fun c => decide (Virus c), fun _ => by simp⟩
