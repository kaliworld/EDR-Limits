module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-!
# Abstract copy semantics

An output of zero leaves a fresh slot empty. A positive output is a proposed
installation of the program with index one less than that output. All slots
here are mathematical values. The model has no interface to a real machine.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace EDR

/-- The program and input of a halting instance. -/
abbrev Instance := Code × ℕ

def Halts (a : Instance) : Prop := (eval a.1 a.2).Dom

/-- Zero is reserved for no write. -/
def tag (c : Code) : ℕ := (encode c).succ

theorem tag_primrec : Primrec tag := Primrec.succ.comp Primrec.encode

theorem tag_injective : Function.Injective tag :=
  fun _ _ h => encode_injective (Nat.succ.inj h)

/-- A witness is one environment in which the exact source is copied. -/
def Virus (c : Code) : Prop := ∃ n, tag c ∈ eval c n

def Total (c : Code) : Prop := ∀ n, (eval c n).Dom

def Quiet (c : Code) : Prop := ∀ n, eval c n = Part.some 0

/-- This condition is stronger than a single copy witness. -/
def PersistentCopy (c : Code) : Prop :=
  ∃ k, ∀ n, k ≤ n → eval c n = Part.some (tag c)

theorem Quiet.total {c : Code} (h : Quiet c) : Total c := by
  intro n
  rw [h n]
  exact trivial

theorem Quiet.clean {c : Code} (h : Quiet c) : ¬Virus c := by
  rintro ⟨n, hn⟩
  simp [h n, tag] at hn

theorem PersistentCopy.virus {c : Code} (h : PersistentCopy c) : Virus c := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, Part.eq_some_iff.mp (hk k le_rfl)⟩

/-- Equality of input-output functions alone does not preserve this property.
A direct application of Rice's theorem to `Virus` would therefore be invalid. -/
theorem not_extensional :
    ∃ p q : Code, eval p = eval q ∧ Virus p ∧ ¬Virus q := by
  have h : Computable₂ (fun c : Code => fun _ : ℕ => tag c) :=
    (tag_primrec.comp Primrec.fst).to_comp
  obtain ⟨p, hp⟩ := fixed_point₂ h.partrec₂
  have he (n : ℕ) : eval p n = Part.some (tag p) := congrFun hp n
  let q := curry p 0
  have hq (n : ℕ) : eval q n = Part.some (tag p) :=
    (eval_curry p 0 n).trans (he _)
  refine ⟨p, q, funext fun n => (he n).trans (hq n).symm,
    ⟨0, Part.eq_some_iff.mp (he 0)⟩, ?_⟩
  rintro ⟨n, hn⟩
  rw [hq, Part.mem_some_iff] at hn
  have hlt : encode p < encode q := (encode_lt_comp p _).1
  exact (ne_of_lt hlt) (congrArg encode (tag_injective hn).symm)

end EDR
