import P.M79335

noncomputable section
namespace w439130.v274497
open NumberField Module w439130.One

namespace w251135

private lemma w706267 {k : Type} [Field k] [NumberField k] {d s : ℕ} (t : Fin d → k) (c : Fin s → k)
    (v : Matrix (Fin s) (Fin d) k) (f : MvPolynomial (Fin d) ℚ) :
    w481404 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * w481404 t (v b) f := by
  simp only [w481404, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

private lemma w494987 {k F L ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [NumberField L] [Algebra k L] {d s e : ℕ} {x₀ : F} {v : Matrix (Fin s) (Fin d) k} {x : ι → k}
    {V : Matrix (Fin s) ι k} (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k)
    (hSB : w780319) (hG : w757128 k d s e x₀ v x V)
    (hW : ∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) (b a : Fin s) :
    W (ψ a (v739766 x₀ ((C * v) b))) ≤ (4 * d * 4 ^ d) ^ d * min (W (ψ a x₀)) (W (1 - ψ a x₀)) := by
  obtain ⟨hd, h0, h1, -, w636541, w350212⟩ := hG
  have w908846 : (C * v) b = fun l => ∑ b', C b b' * v b' l := by
    ext l
    simp [Matrix.mul_apply]
  obtain ⟨γ, hγ⟩ := w636541 (C b)
  rw [← w908846] at hγ
  let w : AbsoluteValue F ℝ := W.1.comp (ψ a).toRingHom.injective
  have hw : ∀ z, w z = W (ψ a z) := fun z => rfl
  let τ : F →+* ℂ := W.embedding.comp (ψ a).toRingHom
  have hτ : ∀ z, w z = ‖τ z‖ := fun z => by
    rw [hw]
    exact (InfinitePlace.norm_embedding_eq W (ψ a z)).symm
  have w463900 : ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (w481404 (w913974 k d x₀) ((C * v) b) f)) ≤ 1 := by
    intro f hf
    by_cases hz : MvPolynomial.aeval (w913974 k d x₀) f = 0
    · simp [w481404, hz]
    obtain ⟨l, -, hV⟩ := w350212 f hf hz
    have hsum : w481404 (w913974 k d x₀) ((C * v) b) f = (C * V) b l / x l := by
      rw [w908846, w706267]
      simp only [← hV, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [hsum, hw, AlgHom.commutes]
    exact hW b l
  have hfac : max 1 (w (d.factorial : F))⁻¹ = 1 := by
    rw [hτ, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos d)))
  have key := (hSB k F w d x₀ ((C * v) b) γ hd h0 h1 hγ (Or.inr ⟨τ, hτ⟩) w463900).1
  rw [hfac, mul_one, hw, hw, hw, map_sub, map_one] at key
  exact key

end w251135

open w251135 in
theorem w605808 : w251135 := by
  intro hSB w437969 k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ W C hG hW
  have hK : (0 : ℝ) ≤ (4 * d * 4 ^ d) ^ d := by positivity
  have w557112 := w437969 s ((W.embedding).mapMatrix (Matrix.of fun b a => ψ a (v739766 x₀ ((C * v) b))))
    ((4 * d * 4 ^ d) ^ d) (fun a => min (W (ψ a x₀)) (W (1 - ψ a x₀))) hK fun b a => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, InfinitePlace.norm_embedding_eq]
      exact w494987 ψ W C hSB hG hW b a
  rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq, ← pow_mul] at w557112
  exact w557112

end w439130.v274497
