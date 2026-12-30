module

public import EDR.Recognition

/-!
# Irrevocable admission before execution

A release may take arbitrarily long. We assume only that the set of programs
that eventually receive a release is recursively enumerable. No assumption
about when, or even whether, a refusal is sent is needed.
-/

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace EDR

/-- Allow all silent programs and never allow a total persistent copier. -/
def PerfectRelease (allow : Code → Prop) : Prop :=
  (∀ c, Quiet c → allow c) ∧
  (∀ c, Total c → PersistentCopy c → ¬allow c)

/-- Even separating these two disjoint promises requires recognizing nonhalting. -/
theorem no_perfect_release {allow : Code → Prop} (he : REPred allow) :
    ¬PerfectRelease allow := by
  rintro ⟨hquiet, hcopy⟩
  obtain ⟨f, hf, _, hs⟩ := gap_reduction
  have hpair : Computable (fun c : Code => f (c, 0)) :=
    hf.to_comp.comp (Computable.id.pair (Computable.const 0))
  have ha : REPred (fun c => allow (f (c, 0))) := Partrec.comp he hpair
  apply halting_zero_diagonal
  apply ComputablePred.computable_iff_re_compl_re'.mpr
  refine ⟨ComputablePred.halting_problem_re 0, ?_⟩
  refine ha.of_eq fun c => ?_
  obtain ⟨ht, pos, neg⟩ := hs (c, 0)
  exact ⟨fun ha h => hcopy _ ht (pos h) ha, fun hn => hquiet _ (neg hn)⟩

/-- This also rules out any complete system of finite, computably checkable
release certificates for this pair of promises. -/
theorem no_release_certificates {check : Code → ℕ → Bool} (hc : Computable₂ check) :
    ¬PerfectRelease (fun c => ∃ w, check c w = true) :=
  no_perfect_release (search_re hc)

/-- A partial two-way detector uses false for release. It need only give
the right release behavior on total programs. -/
theorem no_partial_detector {d : Code →. Bool} (hd : Partrec d) :
    ¬(∀ c, Total c → (false ∈ d c ↔ ¬Virus c)) := by
  intro good
  have ha : REPred (fun c => false ∈ d c) := by
    have test : Partrec (fun b : Bool => bif b then (Part.none : Part Unit) else Part.some ()) :=
      Partrec.cond Computable.id Partrec.none (Computable.const ()).partrec
    have hb := hd.bind (test.comp Computable.snd).to₂
    refine hb.dom_re.of_eq fun c => ?_
    simp only [Part.dom_iff_mem, Part.mem_bind_iff]
    constructor
    · rintro ⟨_, b, h, hb⟩
      cases b
      · exact h
      · simp at hb
    · exact fun h => ⟨(), false, h, Part.mem_some _⟩
  apply no_perfect_release ha
  exact ⟨fun c h => (good c h.total).mpr h.clean,
    fun c ht h hv => (good c ht).mp hv h.virus⟩

/-- A true verdict means alarm (or deny). Either a total copier is missed
or a total non-copier is flagged. This makes the quantifier order explicit. -/
theorem detector_error {d : Code → Bool} (hd : Computable d) :
    ∃ c, Total c ∧ ((Virus c ∧ d c = false) ∨ (¬Virus c ∧ d c = true)) := by
  by_contra h
  apply no_partial_detector hd.partrec
  intro c ht
  change false ∈ Part.some (d c) ↔ ¬Virus c
  simp only [Part.mem_some_iff]
  constructor
  · exact fun he hv => h ⟨c, ht, Or.inl ⟨hv, he.symm⟩⟩
  · intro hn
    cases he : d c with
    | false => rfl
    | true => exact (h ⟨c, ht, Or.inr ⟨hn, he⟩⟩).elim

/-- Errors occur at arbitrarily large code indices. If a detector were wrong
only finitely often, those finitely many answers could be hard-coded.
This says nothing quantitative about the density of the errors. -/
theorem unbounded_errors (k : ℕ) {d : Code → Bool} (hd : Computable d) :
    ∃ c, k ≤ Encodable.encode c ∧ Total c ∧
      ((Virus c ∧ d c = false) ∨ (¬Virus c ∧ d c = true)) := by
  classical
  induction k generalizing d with
  | zero =>
    obtain ⟨c, ht, he⟩ := detector_error hd
    exact ⟨c, Nat.zero_le _, ht, he⟩
  | succ k ih =>
    let p := Denumerable.ofNat Code k
    let bit := decide (Virus p)
    let patch := fun c : Code => bif decide (Encodable.encode c = k) then bit else d c
    have hp : Computable patch :=
      (Primrec.eq.comp Primrec.encode (Primrec.const k)).decide.to_comp.cond
        (Computable.const bit) hd
    obtain ⟨c, hle, ht, he⟩ := ih hp
    by_cases hc : Encodable.encode c = k
    · have hcp : p = c := by simp [p, ← hc]
      simp [patch, hc, bit, hcp] at he
    · exact ⟨c, Nat.lt_of_le_of_ne hle (Ne.symm hc), ht, by simpa [patch, hc] using he⟩

end EDR
