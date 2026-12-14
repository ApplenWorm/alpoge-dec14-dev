import P.M65570

noncomputable section

namespace w439130.w611278.w949397

open Complex Matrix w242173.K w595962 MvPolynomial

theorem w040948 (g N k : ℕ) (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (w935068 g N) ℂ) (hτ : w137641 τ) (hG : G.IsHomogeneous k)
    (w307406 : ∀ p q, eval (w352600 N τ (w030968 τ (N * k.factorial) p q)) G = 0) (z : Fin g → ℂ) :
    eval (w352600 N τ z) G = 0 := by
  have h : w421579 τ := hτ
  by_contra hz
  set G' : MvPolynomial (w935068 g N) ℂ :=
    bind₁ (fun c => C (ex (w991742 N c ⬝ᵥ w042242 N c)) * X c) G with w415821
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (w991742 N c ⬝ᵥ w042242 N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (v779970 N τ a) G' =
      ex (w040329 a.1 ⬝ᵥ w443008 τ a) ^ k * eval (w352600 N τ (w443008 τ a)) G := by
    intro a
    rw [← w310208 hG, w415821]
    change eval₂Hom (RingHom.id ℂ) (v779970 N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (v779970 N τ a)
      (C (ex (w991742 N c ⬝ᵥ w042242 N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, w352600, w668848 h,
      ← mul_assoc, ← w340837]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := w839084 h z
  set H : MvPolynomial (Fin 1 × w529675 (Fin g) N) ℂ := rename (fun c : w935068 g N => ((0 : Fin 1), c)) G'
    with w736681
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × w529675 (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := w111656 g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' w837062
      rw [Finset.mem_singleton] at w837062
      subst w837062
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [w736681, eval_rename]
      change eval (v779970 N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (w384488 _)) hz)
  have w308160 := hl H (Finset.mem_singleton_self _)
  rw [w736681, eval_rename] at w308160
  change eval (v779970 N τ (v422919 (N * k.factorial) (l 0))) G' ≠ 0 at w308160
  rw [ev, w996344, w307406, mul_zero] at w308160
  exact w308160 rfl

end w439130.w611278.w949397

