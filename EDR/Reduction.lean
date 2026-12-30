module

public import EDR.Model

/-!
# A one-one reduction whose image consists of total programs

Apply the recursion theorem once to a two-argument template. Its own index
lets the template compute the exact index of each specialization. No choice
of a different fixed point for each instance is needed.
-/

@[expose] public section

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace EDR

/-- The bounded evaluator has a result. The bound is fuel, not wall-clock time. -/
def reached (a : Instance) (n : ℕ) : Bool := (evaln n a.1 a.2).isSome

theorem reached_primrec : Primrec₂ reached := by
  open Primrec in
    exact option_isSome.comp (primrec_evaln.comp
      ((snd.pair (fst.comp fst)).pair (snd.comp fst)))

theorem reached_sound {a : Instance} {n : ℕ} (h : reached a n) : Halts a := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact Part.dom_iff_mem.mpr ⟨v, evaln_sound hv⟩

theorem reached_eventually {a : Instance} (h : Halts a) :
    ∃ k, ∀ n, k ≤ n → reached a n = true := by
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp h
  obtain ⟨k, hk⟩ := evaln_complete.mp hv
  exact ⟨k, fun _ hn => Option.isSome_iff_exists.mpr ⟨v, evaln_mono hn hk⟩⟩

/-- The input to the template pairs an encoded instance with a fuel value. -/
private def template (root : Code) (z : ℕ) : ℕ :=
  let i := z.unpair.1
  bif reached (ofNat Instance i) z.unpair.2 then tag (curry root i) else 0

private theorem template_primitive : Primrec₂ template := by
  open Primrec in
    have hi : Primrec (fun t : Code × ℕ => t.2.unpair.1) := fst.comp (unpair.comp snd)
    have hn : Primrec (fun t : Code × ℕ => t.2.unpair.2) := snd.comp (unpair.comp snd)
    exact Primrec.cond (reached_primrec.comp ((Primrec.ofNat _).comp hi) hn)
      (tag_primrec.comp (primrec₂_curry.comp fst hi)) (Primrec.const 0)

/-- Uniform self-reference. The specialization function is primitive recursive
and injective, and the displayed equation describes *every* input. -/
theorem uniform_specialization :
    ∃ f : Instance → Code, Primrec f ∧ Function.Injective f ∧
      ∀ a n, eval (f a) n = Part.some (bif reached a n then tag (f a) else 0) := by
  obtain ⟨root, hroot⟩ := fixed_point₂ template_primitive.to_comp.partrec₂
  refine ⟨fun a => curry root (encode a),
    primrec₂_curry.comp (Primrec.const root) Primrec.encode,
    fun _ _ h => encode_injective (curry_inj h).2, ?_⟩
  intro a n
  rw [eval_curry, hroot]
  change Part.some (template root (Nat.pair (encode a) n)) = _
  simp only [template, Nat.unpair_pair, ofNat_encode]

/-- A gap reduction: the negative cases are always silent, the positive cases
copy on every sufficiently large input. Both kinds terminate on every input. -/
theorem gap_reduction :
    ∃ f : Instance → Code, Primrec f ∧ Function.Injective f ∧
      ∀ a, Total (f a) ∧ (Halts a → PersistentCopy (f a)) ∧ (¬Halts a → Quiet (f a)) := by
  obtain ⟨f, hf, hinj, he⟩ := uniform_specialization
  refine ⟨f, hf, hinj, fun a => ⟨?_, ?_, ?_⟩⟩
  · intro n
    rw [he]
    exact trivial
  · intro h
    obtain ⟨k, hk⟩ := reached_eventually h
    exact ⟨k, fun n hn => by rw [he, hk n hn]; rfl⟩
  · intro h n
    have hn : reached a n = false := Bool.eq_false_iff.mpr (fun e => h (reached_sound e))
    rw [he, hn]
    rfl

/-- The explicit promise is useful when the detector need only work on
programs that terminate on all inputs. -/
theorem total_reduction :
    ∃ f : Instance → Code, Primrec f ∧ Function.Injective f ∧
      ∀ a, Total (f a) ∧ (Halts a ↔ Virus (f a)) := by
  obtain ⟨f, hf, hi, hs⟩ := gap_reduction
  refine ⟨f, hf, hi, fun a => ⟨(hs a).1, fun h => ((hs a).2.1 h).virus, ?_⟩⟩
  intro hv
  by_contra h
  exact ((hs a).2.2 h).clean hv

theorem halts_oneOne_virus : Halts ≤₁ Virus := by
  obtain ⟨f, hf, hi, hs⟩ := total_reduction
  exact ⟨f, hf.to_comp, hi, fun a => (hs a).2⟩

/-- A direct diagonal proof for input zero. The program chosen by the
recursion theorem terminates precisely when its predictor says it will not. -/
theorem halting_zero_diagonal : ¬ComputablePred (fun c : Code => (eval c 0).Dom) := by
  intro h
  obtain ⟨d, hd, he⟩ := ComputablePred.computable_iff.mp h
  have flip : Partrec₂ (fun c : Code => fun _ : ℕ =>
      bif d c then (Part.none : Part ℕ) else Part.some 0) :=
    (Partrec.cond (hd.comp Computable.fst) Partrec.none
      (Computable.const (0 : ℕ)).partrec).to₂
  obtain ⟨q, hq⟩ := fixed_point₂ flip
  have eq : (eval q 0).Dom = (d q = true) := congrFun he q
  cases hval : d q <;> simp [hq, hval] at eq

theorem halts_undecidable : ¬ComputablePred Halts := by
  have red : (fun c : Code => (eval c 0).Dom) ≤₀ Halts :=
    ⟨fun c => (c, 0), Computable.id.pair (Computable.const 0), fun _ => Iff.rfl⟩
  exact fun h => halting_zero_diagonal
    (ComputablePred.computable_of_manyOneReducible red h)

theorem virus_undecidable : ¬ComputablePred Virus :=
  fun h => halts_undecidable
    (ComputablePred.computable_of_oneOneReducible halts_oneOne_virus h)

end EDR
