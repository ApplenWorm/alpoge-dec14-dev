import P.M72626
import P.M01723

namespace w439130.w078010
open Fintype (card)

namespace w790334

private def w308158 {s r W : ℕ} (c : w367455.w582073 s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem w841282 {s r W : ℕ} (κ : v088177 (Fin s ⊕ Fin r)) (hκ : κ.w225876 W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : w367455.w582073 s r W, c.v022429 = κ ∧ w308158 c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have w354342 : w367455.w582073.v495401
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : w367455.w582073 s r W) = κ.e := by
      funext l
      simp only [w367455.w582073.v495401]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [w367455.w582073.v022429, w367455.w582073.kind, w354342]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [w308158]

end w790334

theorem w429348 : w790334 := by
  intro s r K W hs hK hW
  refine ⟨w367455.w582073 s r W, inferInstance, w367455.w582073.v022429,
    w790334.w308158, w367455.w399036 hs hK hW,
    w367455.w582073.w981148, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := w790334.w841282 κ hκ τ
  exact ⟨c, hc, hτ⟩

end w439130.w078010
