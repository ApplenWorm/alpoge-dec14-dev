import P.M40050

noncomputable section

namespace w439130.w902588.v581810

open scoped Classical

namespace w649611

variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

theorem v007601 (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : w076961 d a)
    (c : k) (f : F) : v056009 X n a (c • f) = c • v056009 X n a f + d c • f := by
  rw [v056009, v056009, Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h, Algebra.smul_def,
    Algebra.smul_def]
  ring

theorem v146260 (X : Frame k F) (n : ℤ) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (h : w076961 d a)
    (c : Fin r → k) (q : Fin r → F) : v056009 X n a (∑ j, c j • q j) = ∑ j, (c j • v056009 X n a (q j) + d (c j) • q j) := by
  have w081924 : ∀ f g, v056009 X n a (f + g) = v056009 X n a f + v056009 X n a g := fun f g => by
    simp only [v056009, map_add]; ring
  have hs := map_sum (AddMonoidHom.mk' (v056009 X n a) w081924) (fun j => c j • q j) Finset.univ
  simp only [AddMonoidHom.mk'_apply] at hs
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => v007601 X n h (c j) (q j)

theorem w793572 (M M' : Matrix (Fin r) (Fin r) k) (q : Fin r → F) (i : Fin r) :
    ∑ j, M i j • ∑ l, M' j l • q l = ∑ l, (M * M') i l • q l := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable [w030724 k F]

theorem w968697 (hC : w186646) (X : Frame k F) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) (n l : ℤ) :
    ∃ L : F →ₗ[k] k, ∀ f, v325187 X n z P l f = L f := by
  obtain ⟨w081924, w239453, -⟩ := hC k F X P z hz
  refine ⟨{ toFun := v325187 X n z P l, map_add' := fun f g => ?_, map_smul' := fun c f => ?_ }, fun _ => rfl⟩
  · simp only [v325187, add_div]
    exact w081924 _ _ _
  · simp only [v325187, smul_div_assoc, RingHom.id_apply, smul_eq_mul]
    exact w239453 _ _ _

theorem w455495 (hC : w186646) (X : Frame k F) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) (n : ℤ) (j : ℕ)
    {f : F} (hf : f ∈ X.R n 0) : v325187 X n z P (w571971 j) f = 0 := by
  obtain ⟨L, hL⟩ := w968697 hC X P hz n (w571971 j)
  obtain ⟨-, -, -, -, w112245, -, -, -, hK, -⟩ := hC k F X P z hz
  rw [hL, ← LinearMap.mem_ker]
  refine (Submodule.span_le.mpr fun g hg => ?_) hf
  have h0 : P.v494659 0 (g / X.D z ^ n) := (hK n 0 g).mp (by simpa using hg P)
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← hL]
  exact (w112245 0 _).mp h0 _ (by simp [w571971]; omega)

end w649611

open w649611

theorem w912612 : w269567 := by
  intro _ hC w513829 k F _ _ _ _ X d a D z N n r q g τ hl hz hq hg hH
  obtain ⟨e, he, m, w908846, hτ⟩ := hH
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  refine ⟨e, he, (g * m + g.map d) * g⁻¹, fun i => ?_, ?_⟩
  · beta_reduce at w908846 ⊢
    have hc : ∀ x ∈ D, ∀ j : ℕ, v325187 X n (z x) x (w571971 j) (v056009 X n a (∑ l, g i l • q l)) =
        ∑ l, g i l * v325187 X n (z x) x (w571971 j) (v056009 X n a (q l)) := by
      intro x hx j
      obtain ⟨L, hL⟩ := w968697 hC X x (hz x hx) n (w571971 j)
      have h0 : ∀ l, L (q l) = 0 := fun l => (hL _).symm.trans (w455495 hC X x (hz x hx) n j (hq l))
      simp only [hL, v146260 X n hl, map_sum, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
    have hp : ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a (∑ l, g i l • q l)) • e x j =
        ∑ l, g i l • ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a (q l)) • e x j := by
      rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => by rw [hc x hx j, Finset.sum_smul]]
      simp only [Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hr : ∑ l, g i l • v056009 X n a (q l) = ∑ l, g i l • (∑ j, m l j • q j +
        ∑ x ∈ D, ∑ j ∈ Finset.range N, v325187 X n (z x) x (w571971 j) (v056009 X n a (q l)) • e x j) :=
      Finset.sum_congr rfl fun l _ => congrArg _ (w908846 l)
    rw [hp, w793572, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, v146260 X n hl]
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, Matrix.map_apply]
    rw [← w793572 g m, hr]
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  · rw [hτ, Matrix.add_mul, Matrix.trace_add, w513829 k d r g hg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    ring

end w439130.w902588.v581810
