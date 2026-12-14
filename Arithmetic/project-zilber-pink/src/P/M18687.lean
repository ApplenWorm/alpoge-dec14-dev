module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

structure w771794 : Prop where
  arith : ∃ A : v746865, w230002 A
  degree : ∀ A : v746865, Nonempty (v622112 A)
  w727006 : ∀ (A : v746865) (d : v622112 A), d.w339979 2000
  w012600 : w356041

theorem w029978 (h : w771794) : Nonempty w178017 := by
  classical
  obtain ⟨A, hA⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  have hK : ∀ P : Nat.Primes, ∃ α : w637941 P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (A.res P) := fun P => (w483252 (hK P) (A.res P)).some
  let digits : ∀ P : Nat.Primes, v873289 (p := (P : ℕ)) (core P).W' := fun P =>
    (w480219 (W := (core P).W')).some
  exact ⟨⟨A, d, h.w727006 A d, hA, h.w012600, core, digits, fun P hP => (w357961.w560388.w187355 (digits P) hP).some⟩⟩

end w883580
