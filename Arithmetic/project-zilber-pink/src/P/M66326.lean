module
public import P.M18687
public import P.M05540
public import P.M94723
public import P.M33057

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w883580.Field

structure w568843 : Prop where
  arith : ∃ A : v746865, w230002 A ∧ w347031 A
  degree : ∀ A : v746865, Nonempty (v622112 A)
  w727006 : ∀ (A : v746865) (d : v622112 A), d.w339979 2000
  w012600 : w356041
  baseChange : w370318

def w135404 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₀ : ℝ, ∃ w : w178017 L, c₀ ≤ w.w809109

theorem w991270 (h : w568843) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : w135404 L := by
  classical
  intro c₀
  obtain ⟨A, hA, hF⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  obtain ⟨H, -, -⟩ := w343842 L A d (h.w727006 A d) hA hF h.baseChange
  obtain ⟨w809109, m0, hle, w947525⟩ := H.w736494 c₀
  have hK : ∀ P : Nat.Primes, ∃ α : w637941 P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (H.A.res P) := fun P => (w483252 (hK P) (H.A.res P)).some
  let digits : ∀ P : Nat.Primes, v873289 (p := (P : ℕ)) (core P).W' := fun P =>
    (w480219 (W := (core P).W')).some
  have hE : ∀ P : Nat.Primes, P ∉ (∅ : Set Nat.Primes) := fun P hP => hP
  refine ⟨
    { tov166225 := H
      w809109 := w809109
      m0 := m0
      w949725 := w947525
      w012600 := h.w012600
      core := core
      digits := digits
      sys := fun P hP => (w357961.w560388.w187355 (digits P) hP).some
      w467740 := ∅
      w564355 := fun P hP => absurd hP (hE P)
      ι := fun P hP => absurd hP (hE P)
      w834790 := fun P hP => absurd hP (hE P)
      w088361 := fun P hP => absurd hP (hE P)
      w850014 := fun P hP => absurd hP (hE P) }, hle⟩

end w883580.Field.v690086
