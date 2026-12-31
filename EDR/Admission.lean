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

/-- Replacing a single answer by a fixed truth value preserves enumerability.
The assertion is existential. It provides no uniform decision procedure for b. -/
private theorem release_replace_one {allow : Code → Prop} (he : REPred allow) (k : ℕ) (b : Prop) :
    REPred (fun c => if Encodable.encode c = k then b else allow c) := by
  classical
  have hb : REPred (fun _ : Code => b) := by
    apply ComputablePred.to_re
    exact ComputablePred.computable_iff.mpr
      ⟨fun _ => decide b, Computable.const _, funext fun _ => propext (by simp)⟩
  have test : Computable (fun c : Code => decide (Encodable.encode c = k)) :=
    (Primrec.eq.comp Primrec.encode (Primrec.const k)).decide.to_comp
  unfold REPred at he hb ⊢
  refine (Partrec.cond test hb he).of_eq fun c => ?_
  refine Part.ext fun u => ?_
  by_cases h : Encodable.encode c = k <;> simp [Part.mem_assert_iff, h]

/-- At arbitrarily large code indices, a computably enumerable release set
violates one of the two promises. Non-release includes waiting forever. -/
theorem unbounded_release_errors (k : ℕ) {allow : Code → Prop} (he : REPred allow) :
    ∃ c, k ≤ Encodable.encode c ∧
      ((Quiet c ∧ ¬ allow c) ∨ (Total c ∧ PersistentCopy c ∧ allow c)) := by
  classical
  induction k generalizing allow with
  | zero =>
    by_contra h
    apply no_perfect_release he
    refine ⟨fun c hq => ?_, fun c ht hr ha =>
      h ⟨c, Nat.zero_le _, Or.inr ⟨ht, hr, ha⟩⟩⟩
    by_contra hn
    exact h ⟨c, Nat.zero_le _, Or.inl ⟨hq, hn⟩⟩
  | succ k ih =>
    let p := Denumerable.ofNat Code k
    obtain ⟨c, hle, err⟩ := ih (release_replace_one he k (¬ Virus p))
    by_cases hc : Encodable.encode c = k
    · have hp : p = c := by simp [p, ← hc]
      simp only [ite_eq_left hc, hp, not_not] at err
      rcases err with ⟨hq, hv⟩ | ⟨_, hr, hn⟩
      · exact (hq.clean hv).elim
      · exact (hn hr.virus).elim
    · exact ⟨c, Nat.lt_of_le_of_ne hle (Ne.symm hc), by simpa [hc] using err⟩

/-- For a total classifier the counterexamples may be confined to the two
classes of §5. This does not assert that each error type occurs. -/
theorem unbounded_gap_errors (k : ℕ) {d : Code → Bool} (hd : Computable d) :
    ∃ c, k ≤ Encodable.encode c ∧
      ((Quiet c ∧ d c = true) ∨ (Total c ∧ PersistentCopy c ∧ d c = false)) := by
  have hp : ComputablePred (fun c => d c = true) :=
    ComputablePred.computable_iff.mpr ⟨d, hd, rfl⟩
  simpa using unbounded_release_errors k hp.not.to_re

/-- Forgetting which promise holds gives the usual classifier error.
Unbounded indices imply no quantitative bound on the density of errors. -/
theorem unbounded_errors (k : ℕ) {d : Code → Bool} (hd : Computable d) :
    ∃ c, k ≤ Encodable.encode c ∧ Total c ∧
      ((Virus c ∧ d c = false) ∨ (¬Virus c ∧ d c = true)) := by
  obtain ⟨c, hk, err⟩ := unbounded_gap_errors k hd
  rcases err with ⟨hq, alarm⟩ | ⟨ht, hr, missed⟩
  · exact ⟨c, hk, hq.total, Or.inr ⟨hq.clean, alarm⟩⟩
  · exact ⟨c, hk, ht, Or.inl ⟨hr.virus, missed⟩⟩

/-- True means alarm. Every total computable classifier errs on a total program. -/
theorem detector_error {d : Code → Bool} (hd : Computable d) :
    ∃ c, Total c ∧ ((Virus c ∧ d c = false) ∨ (¬Virus c ∧ d c = true)) := by
  obtain ⟨c, _, ht, err⟩ := unbounded_errors 0 hd
  exact ⟨c, ht, err⟩

end EDR
