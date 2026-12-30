module

public import EDR.Reduction

/-!
# Positive evidence and completeness

A single natural number encodes a proposed input and a fuel bound. Searching
for a successful pair semi-decides the copy property. The same search lemma
is used later for certificates of safe release.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace EDR

/-- Unbounded search over a total effective test. -/
theorem search_re {α : Type} [Primcodable α] {test : α → ℕ → Bool}
    (ht : Computable₂ test) : REPred (fun x => ∃ w, test x w = true) := by
  refine (Partrec.rfind ht.partrec₂).dom_re.of_eq fun x => ?_
  simp [Nat.rfind_dom]

/-- The two components of a witness are the environment and the fuel. -/
def witness (c : Code) (w : ℕ) : Bool :=
  decide (evaln w.unpair.2 c w.unpair.1 = some (tag c))

theorem witness_primrec : Primrec₂ witness := by
  open Primrec in
    have hn : Primrec (fun t : Code × ℕ => t.2.unpair.1) := fst.comp (unpair.comp snd)
    have hk : Primrec (fun t : Code × ℕ => t.2.unpair.2) := snd.comp (unpair.comp snd)
    exact (Primrec.eq.comp (primrec_evaln.comp ((hk.pair fst).pair hn))
      (option_some.comp (tag_primrec.comp fst))).decide

theorem virus_iff_witness (c : Code) : Virus c ↔ ∃ w, witness c w = true := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := evaln_complete.mp hn
    exact ⟨Nat.pair n k, by simpa [witness] using (Option.mem_def.mp hk)⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.unpair.1, evaln_sound (of_decide_eq_true hw)⟩

theorem virus_re : REPred Virus :=
  (search_re witness_primrec.to_comp).of_eq fun c => (virus_iff_witness c).symm

/-- Every recursively enumerable predicate reduces injectively to halting.
Encode the input while keeping the recognizing code fixed. -/
theorem re_to_halts {α : Type} [Primcodable α] {P : α → Prop}
    (h : REPred P) : P ≤₁ Halts := by
  unfold REPred at h
  obtain ⟨p, hp⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  refine ⟨fun x => (p, encode x), (Computable.const p).pair Computable.encode,
    fun _ _ e => encode_injective (congrArg Prod.snd e), ?_⟩
  intro x
  change P x ↔ (eval p (encode x)).Dom
  simp [hp, Part.dom_iff_mem]

/-- Completeness is for one-one reductions, hence also for many-one reductions. -/
theorem virus_complete {α : Type} [Primcodable α] {P : α → Prop}
    (h : REPred P) : P ≤₁ Virus :=
  (re_to_halts h).trans halts_oneOne_virus

theorem virus_not_co_re : ¬REPred (fun c => ¬Virus c) :=
  fun h => virus_undecidable
    (ComputablePred.computable_iff_re_compl_re'.mpr ⟨virus_re, h⟩)

end EDR
