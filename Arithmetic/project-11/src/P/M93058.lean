import P.M61093
import P.M20233

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

private theorem w310208 {K : Type} [Field K] {n : ℕ} {P : w387038 K}
    (hP : P.IsHomogeneous n)
    (c x z : K) : MvPolynomial.eval ![c * x, c * z] P = c ^ n * MvPolynomial.eval ![x, z] P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := w697161 hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [← h, pow_add]
  ring

private theorem w541129 {K : Type} [Field K] {n : ℕ} {H : (w387038 K)[X]}
    (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i)) (hz : ∀ i, n < i → H.coeff i = 0) (c x y z : K) :
    v080867 H (c * x) (c * y) (c * z) = c ^ n * v080867 H x y z := by
  have hd : H.natDegree < n + 1 := Nat.lt_succ_of_le
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 hz)
  unfold v080867
  rw [Polynomial.eval₂_eq_sum_range' _ hd, Polynomial.eval₂_eq_sum_range' _ hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [w310208 (hH i), mul_pow,
    show c ^ n = c ^ (n - i) * c ^ i by rw [← pow_add, Nat.sub_add_cancel hi]]
  ring

private theorem w974256 {K : Type} [Field K] [Algebra F K] {n : ℕ} {H : (w387038 F)[X]}
    (hH : ∀ i, (H.coeff i).IsHomogeneous (n - i)) (hz : ∀ i, n < i → H.coeff i = 0) (c x y z : K) :
    v080867 (lift K H) (c * x) (c * y) (c * z) = c ^ n * v080867 (lift K H) x y z :=
  w541129 (fun i => by rw [lift, Polynomial.coeff_map]; exact (hH i).map _)
    (fun i hi => by rw [lift, Polynomial.coeff_map, hz i hi, map_zero]) c x y z

private theorem w191065 (K : Type) [Field K] [Algebra F K] (G : (w387038 F)[X]) (α β : F)
    (lam : w387038 F)
    (x y z : K) :
    v080867 (lift K (w900527 G α β lam)) x y z = algebraMap F K α * v080867 (lift K (w269440 0 G)) x y z +
      algebraMap F K β * v080867 (lift K (w269440 1 G)) x y z +
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F K) lam) * v080867
          (lift K (derivative G)) x y z := by
  simp only [v080867, lift, w900527, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C]

private theorem w749066 {K : Type} [Field K] (P : w387038 K) (t : K) :
    (w295700 P).eval t = MvPolynomial.eval ![1, t] P := by
  have h : (Polynomial.evalRingHom t).comp w295700 = MvPolynomial.eval ![1, t] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [w295700]
    · intro i
      fin_cases i <;> simp [w295700]
  exact RingHom.congr_fun h P

private theorem v708517 (N : ℕ) : (N * (1 * (N - 1)) + 1) * (N * 2) ≤ 2 * N ^ 3 := by
  rcases N with _ | M
  · simp
  · simp only [one_mul, Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (M * M), Nat.zero_le M]

theorem w963491 [CharZero F] {N : ℕ} {G : (w387038 F)[X]} (hF : w042895 1 N G)
    (hΔ : v163401 G (derivative G) ≠ 0)
    (w387345 : ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
      v080867 (lift _ (w269440 0 G)) x y z ≠ 0 ∨ v080867 (lift _ (w269440 1 G)) x y z ≠ 0 ∨
        v080867 (lift _ (derivative G)) x y z ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ x y z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) (v163401 G (derivative G))) = 0 →
      v080867 (lift _ G) x y z = 0 → v080867 (lift _ (w900527 G 1 j (MvPolynomial.C ((j : F) ^ 2)))) x y z
          ≠ 0 := by
  classical
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap
      (algebraMap F _).injective
  have w594103 : (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
      (v163401 G (derivative G))).IsHomogeneous
      (N * (1 * (N - 1))) := (w897473.w560924 hF).map _
  have w647932 : MvPolynomial.map (algebraMap F (AlgebraicClosure F)) (v163401 G (derivative G)) ≠ 0 := by
    intro h
    apply hΔ
    apply MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
    rw [map_zero]
    exact h
  obtain ⟨p, hp⟩ : ∃ p : (AlgebraicClosure F)[X],
      p = w295700 (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
          (v163401 G (derivative G))) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := by
    intro h
    refine w647932 (w169036 w594103 (MvPolynomial.isHomogeneous_zero _ _ _) ?_)
    rw [← hp, h, map_zero]
  have hT : p.roots.toFinset.card ≤ N * (1 * (N - 1)) :=
    (Multiset.toFinset_card_le _).trans ((card_roots' p).trans
      (hp ▸ (w077864 _).trans (w594103.totalDegree w647932).le))
  obtain ⟨B, hB⟩ : ∃ B : Finset (AlgebraicClosure F × AlgebraicClosure F),
      B = insert (0, 1) (p.roots.toFinset.image fun t => (1, t)) := ⟨_, rfl⟩
  have hBc : B.card ≤ N * (1 * (N - 1)) + 1 := by
    rw [hB]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hT) 1)
  have w723505 : (lift (AlgebraicClosure F) G).Monic := hF.monic.map _
  obtain ⟨w660904, w336925⟩ : ∃ w660904 : AlgebraicClosure F × AlgebraicClosure F → Finset (AlgebraicClosure F),
      ∀ b, w660904 b = ((lift (AlgebraicClosure F) G).map
          (MvPolynomial.eval ![b.1, b.2])).roots.toFinset :=
    ⟨_, fun _ => rfl⟩
  have w097407 : ∀ b, (w660904 b).card ≤ N := fun b => by
    rw [w336925]
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (le_of_eq ?_))
    rw [w723505.natDegree_map, lift, hF.monic.natDegree_map, hF.deg]
  obtain ⟨Q, hQ⟩ : ∃ Q : AlgebraicClosure F × AlgebraicClosure F → AlgebraicClosure F →
      (AlgebraicClosure F)[X],
      ∀ b y, Q b y = C (v080867 (lift _ (derivative G)) b.1 y b.2) * X ^ 2 +
        C (v080867 (lift _ (w269440 1 G)) b.1 y b.2) * X + C (v080867 (lift _ (w269440 0 G)) b.1 y b.2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨J, w513829⟩ : ∃ J : Finset (AlgebraicClosure F),
      J = B.biUnion fun b => (w660904 b).biUnion fun y => (Q b y).roots.toFinset := ⟨_, rfl⟩
  have w380577 : J.card ≤ B.card * (N * 2) := by
    rw [w513829]
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (N * 2) fun b _ => ?_).trans (le_of_eq (smul_eq_mul _ _))
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 2 fun y _ => ?_).trans ?_
    · rw [hQ]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_quadratic_le)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right 2 (w097407 b)
  have hlt : J.card < ((Finset.range (2 * N ^ 3 + 1)).image fun j : ℕ =>
      (j : AlgebraicClosure F)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (w380577.trans ((Nat.mul_le_mul_right _ hBc).trans (v708517 N)))
  obtain ⟨e, he, w039821⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), fun x y z hxz w310492 hG hf => w039821 ?_⟩
  obtain ⟨c, hc, hb⟩ : ∃ c : AlgebraicClosure F, c ≠ 0 ∧ (c * x, c * z) ∈ B := by
    rw [hB]
    by_cases hx : x = 0
    · have hz : z ≠ 0 := hxz.resolve_left (not_not.2 hx)
      refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
      rw [hx, mul_zero, inv_mul_cancel₀ hz]
      exact Finset.mem_insert_self _ _
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [inv_mul_cancel₀ hx]
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x⁻¹ * z, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hp, w749066]
      have h := w310208 w594103 x⁻¹ x z
      rw [inv_mul_cancel₀ hx, w310492, mul_zero] at h
      exact h
  have w263837 : ∀ i, (G.coeff i).IsHomogeneous (N - i) := fun i => by
    by_cases hi : i ≤ N
    · have h := hF.hom i hi
      rwa [one_mul] at h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; omega)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  have w137131 : ∀ i, N < i → G.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hF.deg]; exact hi)
  have w239607 : ∀ i, ((w900527 G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i).IsHomogeneous
      (N - 1 - i) :=
    fun i => by
      have h := w897473.w906552 ⟨hF.monic, hF.deg, hF.hom⟩ le_rfl
        (MvPolynomial.isHomogeneous_C (Fin 2) ((j : F) ^ 2)) 1 (j : F) i
      rwa [show N - 1 - i = 1 * N - 1 - 1 * i by omega]
  have hfz : ∀ i, N - 1 < i → (w900527 G 1 (j : F) (MvPolynomial.C ((j : F) ^ 2))).coeff i = 0 :=
      fun i hi => by
    exact w897473.w303007 ⟨hF.monic, hF.deg, hF.hom⟩ (by omega)
  have w075897 : v080867 (lift _ G) (c * x) (c * y) (c * z) = 0 := by
    rw [w974256 w263837 w137131, hG, mul_zero]
  have hfb := w974256 (K := AlgebraicClosure F) w239607 hfz c x y z
  rw [hf, mul_zero, w191065] at hfb
  simp only [map_one, map_natCast, map_pow, one_mul] at hfb
  have w713276 : c * x ≠ 0 ∨ c * y ≠ 0 ∨ c * z ≠ 0 := by
    rcases hxz with h | h
    · exact Or.inl (mul_ne_zero hc h)
    · exact Or.inr (Or.inr (mul_ne_zero hc h))
  have w307765 : Q (c * x, c * z) (c * y) ≠ 0 := by
    intro h0
    rw [hQ] at h0
    rcases w387345 _ _ _ w713276 with h | h | h
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 0) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 1) h0
    · apply h
      simpa using congrArg (fun q => Polynomial.coeff q 2) h0
  have hy : c * y ∈ w660904 (c * x, c * z) := by
    rw [w336925, Multiset.mem_toFinset, mem_roots ((w723505.map _).ne_zero), IsRoot.def,
        Polynomial.eval_map]
    exact w075897
  have w432456 : (Q (c * x, c * z) (c * y)).IsRoot (j : AlgebraicClosure F) := by
    rw [hQ, IsRoot.def]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination hfb
  rw [w513829]
  exact Finset.mem_biUnion.2 ⟨_, hb, Finset.mem_biUnion.2
      ⟨_, hy, Multiset.mem_toFinset.2 ((mem_roots w307765).2 w432456)⟩⟩

end w403962.w180618.w683542
