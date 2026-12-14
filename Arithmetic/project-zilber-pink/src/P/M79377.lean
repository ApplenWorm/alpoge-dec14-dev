import P.M79335

noncomputable section
namespace w439130.v274497
open NumberField Module w439130.One

namespace w305203

variable {k : Type} [Field k] {d s : ℕ}


theorem w399914 (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem w244696 {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k) (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem w509669 (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    w481404 t ((C * v) b) f = ∑ b', C b b' * w481404 t (v b') f := by
  simp only [w481404, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem v816390 {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : w088899) (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ) (hW : v354363 (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : v367619 P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : v354363 (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end w305203

open w305203 in
theorem w915424 : w305203 := by
  intro w437969 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ w630835 W w P m C hG w377618 hW hψ w493687
  obtain ⟨-, -, -, -, w636541, w350212⟩ := hG
  have hentry : ∀ b a, P a (v739766 x₀ ((C * v) b)) ≤ Real.exp (w630835 (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, w005232⟩ := w493687 b
    refine w377618 (P a) w ((C * v) b) c e (v816390 hB (ψ a) W w (P a) (m a) hW (hψ a)) (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := w636541 fun b' => t * C b b'
      exact ⟨γ, by rwa [w399914]⟩
    · intro f hf w029106
      obtain ⟨l, hxl, hVl⟩ := w350212 f hf w029106
      have h1 : (C * V) b l / x l = w481404 (w913974 k d x₀) ((C * v) b) f := by
        rw [w244696, w509669]
        simp only [hVl]
      have h2 := w005232 l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine w437969 L W.val s (Matrix.of fun b a => ψ a (v739766 x₀ ((C * v) b)))
    (fun a => (Real.exp (w630835 (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (v739766 x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end w439130.v274497
