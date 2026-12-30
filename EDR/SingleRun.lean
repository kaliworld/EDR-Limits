module

public import EDR.Reduction
public import EDR.Enforcement

/-!
# A known environment

With one input fixed, undecidability needs a different reduction: waiting for
an arbitrary partial program may itself take forever. Under a termination
promise for that run, direct evaluation does give a decision.
-/

@[expose] public section

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace EDR

def CopiesAt (n : ℕ) (c : Code) : Prop := tag c ∈ eval c n

private def runTemplate (root : Code) (z : ℕ) : Part ℕ :=
  let i := z.unpair.1
  let a := ofNat Instance i
  (eval a.1 a.2).map fun _ => tag (curry root i)

private theorem runTemplate_partrec : Partrec₂ runTemplate := by
  open Computable in
    have hi : Computable (fun t : Code × ℕ => t.2.unpair.1) := fst.comp (unpair.comp snd)
    have ha := (Computable.ofNat Instance).comp hi
    have hv := eval_part.comp (fst.comp ha) (snd.comp ha)
    have ht := tag_primrec.to_comp.comp (primrec₂_curry.to_comp.comp fst hi)
    exact hv.map (ht.comp fst).to₂

/-- Here the run diverges if the simulated instance does. -/
theorem fixed_input_reduction (n : ℕ) : Halts ≤₁ CopiesAt n := by
  obtain ⟨root, he⟩ := fixed_point₂ runTemplate_partrec
  refine ⟨fun a => curry root (encode a),
    (primrec₂_curry.comp (Primrec.const root) Primrec.encode).to_comp,
    fun _ _ h => encode_injective (curry_inj h).2, ?_⟩
  intro a
  simp only [CopiesAt, eval_curry, he, runTemplate, Nat.unpair_pair, ofNat_encode]
  simp [Halts, Part.dom_iff_mem]

theorem fixed_input_undecidable (n : ℕ) : ¬ComputablePred (CopiesAt n) :=
  fun h => halts_undecidable
    (ComputablePred.computable_of_oneOneReducible (fixed_input_reduction n) h)

/-- The simulator is only a partial decision procedure on unrestricted programs. -/
def inspectRun (n : ℕ) (c : Code) : Part Bool := (eval c n).map (deny c)

theorem inspectRun_partrec (n : ℕ) : Partrec (inspectRun n) :=
  (eval_part.comp Computable.id (Computable.const n)).map deny_primrec.to_comp

theorem inspectRun_spec (n : ℕ) (c : Code) :
    ((inspectRun n c).Dom ↔ (eval c n).Dom) ∧
    (true ∈ inspectRun n c ↔ CopiesAt n c) := by
  simp [inspectRun, Part.mem_map_iff, deny, CopiesAt]

end EDR
