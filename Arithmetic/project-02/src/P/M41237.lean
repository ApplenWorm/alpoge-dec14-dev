import P.M32535
import P.M27785
import P.M04026

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w407756 : w431482 := by
  intro cl w733344 fl w691979 dg g k C hC hn hk
  obtain ⟨e, he⟩ := v059528 cl hC
  have hA := w733344.1 g C hC
  have w328243 : ∀ j, 2 * g ≤ j → j ∉ C.w658876 := fun j hj h => absurd (hC.range j h).2 (not_lt.2 hj)
  have w295639 : ∀ j (hj : 2 * g ≤ j), w371391 j (e ⟨j, w328243 j hj⟩).1 := fun j hj => by
    simpa using w592163 cl hC e he hj (w328243 j hj) 0
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := fl _ g k _ _ hA (by omega) (w295639 k (by omega)) (w295639 (k + 1) (by omega))
  obtain ⟨a, ha⟩ := w278811 w691979 e _ hb₀.w153105 ((Finset.range k).subtype (· ∉ C.w658876))
    ⟨k, w328243 k (by omega)⟩
  have hφ := w592163 cl hC e he (by omega) (w328243 k (by omega)) a
  refine ⟨_, hφ, fun β => ?_⟩
  by_contra hβ
  obtain ⟨⟨b, hb⟩, -⟩ := fl _ g k _ _ hA (by omega) hφ (w295639 (k + 1) (by omega))
  obtain ⟨hr, hd⟩ := dg _ k _ b β hb hn
  obtain ⟨x, x', h | h⟩ := hd (by omega)
  · have h₃ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 3 * RingHom.ker x ^ 0) = (2 + 1 : ℕ) := by
      rw [pow_zero, mul_one]
      exact (hr x x).1
    exact ha x x 3 0 2 h₃ (by simp)
      (w020598 cl w733344 hC e he _ (w676006 h₃) (by omega) (by omega)) β (by simpa using h)
  · have h₄ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = (3 + 1 : ℕ) := (hr x x').2
    exact ha x x' 2 2 3 h₄ ((ncard_insert_le _ _).trans_lt (by simp))
      (w020598 cl w733344 hC e he _ (w676006 h₄) (by omega) (by omega)) β h

end w439130.w705092.w742786
