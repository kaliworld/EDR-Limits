module

public import EDR.Model

/-!
# Complete mediation of a single proposed write

The policy below sees the source and the proposed output *before* the latter
takes effect. It illustrates a distinct specification from program admission.
-/

@[expose] public section

open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace EDR

/-- A decision about the current event. True means deny. -/
def deny (c : Code) (y : ℕ) : Bool := decide (y = tag c)

theorem deny_primrec : Primrec₂ deny :=
  (Primrec.eq.comp Primrec.snd (tag_primrec.comp Primrec.fst)).decide

theorem deny_iff (c : Code) (y : ℕ) : deny c y = true ↔ y = tag c := by
  simp [deny]

/-- The only changes to execution are suppressed self-copy outputs. -/
def committed (c : Code) (n : ℕ) : Part ℕ :=
  (eval c n).bind fun y => bif deny c y then Part.none else Part.some y

theorem committed_iff (c : Code) (n y : ℕ) :
    y ∈ committed c n ↔ y ∈ eval c n ∧ y ≠ tag c := by
  rw [committed, Part.mem_bind_iff]
  constructor
  · rintro ⟨z, hz, hy⟩
    by_cases h : z = tag c
    · simp [deny, h] at hy
    · have he : y = z := by simpa [deny, h] using hy
      exact he.symm ▸ ⟨hz, h⟩
  · rintro ⟨hy, h⟩
    exact ⟨y, hy, by simp [deny, h]⟩

theorem no_copy_committed (c : Code) (n : ℕ) : tag c ∉ committed c n := by
  simp [committed_iff]

theorem transparent_when_clean {c : Code} (hc : ¬Virus c) (n : ℕ) :
    committed c n = eval c n := by
  refine Part.ext fun y => ?_
  rw [committed_iff]
  exact and_iff_left_of_imp fun hy e => hc ⟨n, e ▸ hy⟩

/-- An exact guard on observations exists precisely when every observation
class is homogeneous. This is an information condition, not computability. -/
theorem observation_criterion {E O : Type} (obs : E → O) (bad : E → Prop) :
    (∃ guard : O → Prop, ∀ e, guard (obs e) ↔ bad e) ↔
    (∀ e e', obs e = obs e' → (bad e ↔ bad e')) := by
  constructor
  · rintro ⟨guard, h⟩ e e' he
    rw [← h e, ← h e', he]
  · intro h
    refine ⟨fun o => ∃ e, obs e = o ∧ bad e, fun e => ⟨?_, fun he => ⟨e, rfl, he⟩⟩⟩
    rintro ⟨e', he, hb⟩
    exact (h e' e he).mp hb

/-- Seeing the proposed number without the source is insufficient, even
if attention is restricted to proposals actually produced by some run. -/
theorem output_only_impossible :
    ¬∃ guard : ℕ → Prop, ∀ c n y, y ∈ eval c n → (guard y ↔ y = tag c) := by
  rintro ⟨guard, hg⟩
  obtain ⟨p, q, he, ⟨n, hn⟩, hq⟩ := not_extensional
  have hy : guard (tag p) := (hg p n _ hn).mpr rfl
  rw [he] at hn
  have heq := (hg q n _ hn).mp hy
  exact hq ⟨n, heq ▸ hn⟩

end EDR
