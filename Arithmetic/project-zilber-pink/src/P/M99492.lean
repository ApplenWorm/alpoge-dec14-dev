import P.M91479
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w274090 {G : ℕ} (a n : Fin G) : w300491 G := single a n 1 + single n a 1
theorem w011082 {G : ℕ} (a n : Fin G) : (w274090 a n).IsSymm := by
  rw [w274090, IsSymm, transpose_add, transpose_single, transpose_single, add_comm]

theorem w499190 {M L : ℕ} (hL : 0 < L) (h : M ∣ L) : ∃ ι : w529675 g M → w529675 g L, ∀ (T : w300491 (g + r)) o c,
    co M T (o, c) = co L T (o, ι c) := by
  obtain ⟨q, rfl⟩ := h
  have hq : 0 < q := Nat.pos_of_mul_pos_left hL
  have e : ∀ a : ℕ, ((a * q : ℕ) : ℚ) / (M * q : ℕ) = (a : ℚ) / M := fun a => by
    push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hq.ne')
  exact ⟨fun c i => ⟨c i * q, Nat.mul_lt_mul_of_pos_right (c i).2 hq⟩, fun T o c => by simp only [co, e]⟩

theorem w626171 (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) {γ : w467740 (g + r)} (hγ : w419489 γ) : ∃ γ₀ : w467740 g, γ₀.1 = w769232 γ.1 ∧
    ∀ T ∈ w982834 g r, v918804 (v089970 γ.1 T) = v089970 γ₀.1 (v918804 T) ∧ v089970 γ₀.1 (v918804 T) ∈ w499241 g ∧ (den γ.1 T).det ≠ 0 ∧
      (den γ₀.1 (v918804 T)).det ≠ 0 ∧ (∀ i a, den γ.1 T (Fin.natAdd g i) a = (1 : w300491 (g + r)) (Fin.natAdd g i) a) ∧
      ∀ a b, den γ.1 T (Fin.castAdd r a) (Fin.castAdd r b) = den γ₀.1 (v918804 T) a b := by
  obtain ⟨w087246, γ₀, -, -, w105579, -⟩ := (w066881 g r).2.2.1 γ hγ
  obtain ⟨w456038, -, w475049⟩ := (w066881 g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (w456038 _).1 w087246
  have h5 : γ' = v886128 γ₀.1 := by rw [← (w475049 γ' h1 b c).1, ← h3, w105579]; rfl
  subst h5
  have row : ∀ i x, γ.1 (.inr (Fin.natAdd g i)) x = (1 : v460876 (g + r) ℤ) (.inr (Fin.natAdd g i)) x := fun i x => by
    obtain ⟨x, rfl⟩ := (w694113 g r).surjective x
    have h4 := congrFun (congrFun h3 (w694113 g r (.inr (.inr i)))) (w694113 g r x)
    change γ.1 (w694113 g r (.inr (.inr i))) _ = (1 : v460876 (g + r) ℤ) (w694113 g r (.inr (.inr i))) _
    apply Int.cast_injective (α := ℚ)
    refine h4.trans ?_
    simp only [v453658, w683382, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rcases x with x | x | x <;> simp [Matrix.one_apply]
  have col : ∀ a j, γ.1 (.inr a) (.inl (Fin.natAdd g j)) = 0 := fun a j => by
    simpa [low] using congrFun (hγ j) (.inr a)
  refine ⟨γ₀, w105579, fun T hm => ?_⟩
  have hτ : v918804 T ∈ w499241 g := hm.2
  have d := (((w079641 g).2.1 γ₀).2 _ hτ).1
  refine ⟨?_, ?_, by rwa [(w894543 g r).2.2.1 γ hγ, ← w105579], d, fun i a => ?_, fun a b => ?_⟩
  · obtain ⟨a1, a2, -⟩ := (w894543 g r).1 T hm
    rw [(w079641 g).1]
    conv_lhs => rw [(w079641 _).1, h3, ← a1, ((w894543 g r).2.1 _ hτ _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [v918804, v749107]
  · rw [(w079641 g).1]
    exact (((w079641 g).2.2.2 _ h1).2 _ hτ).1
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, row, Matrix.one_apply]
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, col, w105579, w769232, v918804]

theorem w742606 : w451056 := by
  intro w079641 w066881 w894543 w367541 w399601 w747348 w841755 w382937 w050705 g r M L c 𝒯 good hM h2 hL c₀ y k
  have B := w841755 g r L c 𝒯 good
  obtain ⟨op, -, 𝓗, hH, -, -, w734129, -⟩ := w382937 g r
  obtain ⟨ι, hι⟩ := w499190 (g := g) (r := r) good.w441847.1 ((dvd_pow_self M two_ne_zero).trans hL)
  have nu : ∀ T ∈ w982834 g r, co M T (none, c₀) = w814753 M (v918804 T) c₀ :=
    fun T hT => (((w747348 g r).1 T hT).2.2.2 M (none, c₀)).2
  have w309973 : ∀ v ∈ w679305 g r, w814753 M (v918804 (sym v)) c₀ ≠ 0 → ∀ κ,
      DifferentiableAt ℂ (fun x => F.v343061 (co M) (none, c₀) (sym x) κ) v := fun v w573381 h0 κ =>
    (AnalyticAt.div (g := fun v => co M (sym v) (none, c₀)) (((hH _).1 (w734129 M κ)).1 v w573381)
      (((hH _).1 (w734129 M (none, c₀))).1 v w573381) ((nu _ w573381).trans_ne h0)).differentiableAt
  have st : ∀ γ ∈ w457624 g r L, ∀ v ∈ w679305 g r, sym (w177209 γ v) = v089970 γ.1 (sym v) ∧ w177209 γ v ∈ w679305 g r ∧
      ∃ s : ℂ, s ≠ 0 ∧ co L (v089970 γ.1 (sym v)) = s • co L (sym v) ∧
        ∀ κ, co M (sym (w177209 γ v)) κ = s * co M (sym v) κ := fun γ hγ v w573381 => by
    obtain ⟨p1, p2⟩ := (B.mem γ).1 hγ
    obtain ⟨γ₀, -, h⟩ := w626171 w079641 w066881 w894543 p1
    obtain ⟨a1, a2, a3, -⟩ := h _ w573381
    have e := ((w367541 _ v).2 γ a3).2.1
    obtain ⟨s, s0, s1⟩ := p2 _ w573381
    refine ⟨e, ⟨w143684 _, ?_⟩, s, s0, s1, fun κ => ?_⟩
    · change v918804 _ ∈ _
      rwa [e, a1]
    · rw [e, ← Prod.mk.eta (p := κ), hι, hι, s1]; rfl
  refine ⟨fun γ hγ => ?_, fun v w573381 h0 hk hw => ?_, ?_⟩
  · obtain ⟨γ₀, q, h⟩ := w626171 w079641 w066881 w894543 ((B.mem γ).1 hγ).1
    obtain ⟨ε, e1, e2, w694113⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ w217070 (2 * M ^ 2) γ₀.1 (ε • 1) ∧ (0 < r → ε = 1) := by
      have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ (2 * L : ℕ) := Int.natCast_dvd_natCast.2 (mul_dvd_mul_left 2 hL)
      rcases (B.w602365 γ hγ).1 with h1 | ⟨h0, h1⟩
      · exact ⟨1, .inl rfl, fun i j => d.trans (by rw [q, one_smul]; exact h1 i j), fun _ => rfl⟩
      · exact ⟨-1, .inr rfl, fun i j => d.trans (by rw [q, neg_one_smul]; exact h1 i j), fun h => absurd h0 h.ne'⟩
    refine ⟨ε, by rcases e1 with rfl | rfl <;> simp, fun v w573381 h0 => ?_⟩
    obtain ⟨a1, -, a3, w560602, w531508, w142267⟩ := h _ w573381
    obtain ⟨s1, s2, s, s0, -, w624511⟩ := st γ hγ v w573381
    have n0 : w814753 M (v918804 (sym (w177209 γ v))) c₀ ≠ 0 := by
      rw [← nu _ s2, w624511, nu _ w573381]; exact mul_ne_zero s0 h0
    ext a b
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    induction b using Fin.addCases with
    | left b =>
      induction a using Fin.addCases with
      | left a =>
        have t1 : sym (w074208 (v918804 (sym v))) = v918804 (sym v) := w809892 w573381.2.1
        have t2 := congrFun ((w050705 g M hM h2).2 γ₀ ε e1 e2 (w074208 (v918804 (sym v))) (by
          change sym _ ∈ w499241 g
          rw [t1]; exact w573381.2) c₀ (y b)) a
        rw [((w367541 _ _).2 γ₀ (by rwa [t1])).2.1, t1, ← a1, ← s1] at t2
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at t2
        simp only [w310518, of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero, w142267, ← mul_div_assoc, ← Finset.sum_div]
        rw [div_eq_div_iff n0 h0]
        linear_combination t2
      | right a =>
        simp only [w531508]
        rw [← Matrix.mul_apply, Matrix.one_mul]
        simp only [w310518, of_apply, Fin.addCases_left, Fin.addCases_right, mul_zero]
    | right i =>
      simp only [w310518, of_apply, Fin.addCases_right, w694113 i.pos, Int.cast_one, one_mul]
      generalize ((some ⟨(i, i), le_rfl⟩, k i) : w247873 g r M) = κ
      have t1 : (fun x => F.v343061 (co M) (none, c₀) (sym x) κ) =ᶠ[𝓝 v]
          (fun x => F.v343061 (co M) (none, c₀) (sym x) κ) ∘ w177209 γ :=
        (op.eventually_mem w573381).mono fun x hx => by
          obtain ⟨-, -, s, s0, -, w624511⟩ := st γ hγ x hx
          simp only [Function.comp_apply, F.v343061, w624511, mul_div_mul_left _ _ s0]
      have t2 : ∑ x, den γ.1 (sym v) a x • w074208 (w274090 x (Fin.natAdd g i)) =
          w074208 ((den γ.1 (sym v))ᵀ * w274090 a (Fin.natAdd g i) * den γ.1 (sym v)) := by
        generalize den γ.1 (sym v) = j at w531508
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, w074208, w274090, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
          vecMulVec_apply]
        simp [w531508, Pi.single_apply, Matrix.one_apply, eq_comm]
      have w823203 := w399601 _ γ v (w074208 ((den γ.1 (sym v))ᵀ * w274090 a (Fin.natAdd g i) * den γ.1 (sym v))) a3
      have u := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 a3)
      have u' : IsUnit (den γ.1 (sym v))ᵀ := by rwa [Matrix.isUnit_transpose]
      rw [w809892 (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (w011082 _ _).eq,
        Matrix.mul_assoc]), u.mul_left_inj, u'.mul_right_inj] at w823203
      have w748634 := congrArg (fderiv ℂ (fun x => F.v343061 (co M) (none, c₀) (sym x) κ) v) t2
      simp only [map_sum, map_smul, smul_eq_mul] at w748634
      refine Eq.trans ?_ w748634.symm
      rw [t1.fderiv_eq, fderiv_comp v (w309973 _ s2 n0 κ) ((w367541 _ v).2 γ a3).1.differentiableAt,
        ContinuousLinearMap.comp_apply, ← w016746 (fderiv ℂ (w177209 γ) v _), w823203]
      rfl
  · have t1 : ∀ i' i : Fin r, w310518 M c₀ y k v (Fin.natAdd g i') (Fin.natAdd g i) =
        F.v343061 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I * (w274090 i' i i i / 2)) := by
      intro i' i
      have e : ∀ t : ℂ, F.v343061 (co M) (none, c₀) (sym (v + t • w074208 (w274090 (Fin.natAdd g i') (Fin.natAdd g i))))
          (some ⟨(i, i), le_rfl⟩, k i) = F.v343061 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) *
            exp (2 * Real.pi * I * (w274090 i' i i i / 2) * t) := fun t => by
        obtain ⟨-, a2, -, w560602⟩ := (w894543 g r).1 _ w573381
        have w531508 : t • w274090 (Fin.natAdd g i') (Fin.natAdd g i) = v394629 g (t • w274090 i' i) := by
          have ne : ∀ (j : Fin r) (p : Fin g), Fin.natAdd g j ≠ Fin.castAdd r p := fun j p e =>
            Sum.inr_ne_inl (finSumFinEquiv.injective (a₁ := .inr j) (a₂ := .inl p) e)
          ext p q
          induction p using Fin.addCases <;> induction q using Fin.addCases <;>
            simp [v394629, w274090, Matrix.single_apply, ne, mul_add]
        obtain ⟨c1, c2, w915672, w905775, -⟩ := (w894543 g r).2.1 (v918804 (sym v)) w573381.2 (w340883 (sym v)) _ (a2.add ((w011082 i' i).smul t))
        have w341183 : (fun j => (v821038 (some ⟨(i, i), le_rfl⟩) j : ℂ)) = Pi.single i 1 := funext fun j => by
          simp [v821038, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        rw [w578274, w809892 (w011082 _ _), w531508, w560602, F.v343061, F.v343061, nu _ c1, nu _ w573381, (((w747348 g r).1 _ c1).2.2.2 M _).1,
          (((w747348 g r).1 _ w573381).2.2.2 M _).1, c2, w915672, w905775, w341183, ex, ex, div_mul_eq_mul_div _ (w814753 M _ _), mul_assoc (v892529 _ _ _ _),
          ← exp_add]
        congr 3
        simp
        ring
      have d1 := (w309973 v w573381 h0 (some ⟨(i, i), le_rfl⟩, k i)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        (((hasDerivAt_id (0 : ℂ)).smul_const (w074208 (w274090 (Fin.natAdd g i') (Fin.natAdd g i)))).const_add v) (by simp)
      have d2 := ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * I * (w274090 i' i i i / 2))).cexp).const_mul
        (F.v343061 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i))).congr_of_eventuallyEq (.of_forall e)
      have d3 := d1.unique d2
      simp only [one_smul, id, mul_zero, exp_zero, mul_one, one_mul] at d3
      simp only [w310518, of_apply, Fin.addCases_right]
      exact d3
    have t2 : (w310518 M c₀ y k v).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks
        ((w814753 M (v918804 (sym v)) c₀)⁻¹ • of fun j a => w901389 (v918804 (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j)
        ((w310518 M c₀ y k v).submatrix (Fin.castAdd r) (Fin.natAdd g)) 0
        (diagonal fun i => F.v343061 (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I)) := by
      ext (a | a) (b | b)
      · simp [w310518, div_eq_inv_mul]
      · rfl
      · simp [w310518]
      · refine (t1 a b).trans ?_
        by_cases e : a = b
        · simp [e, w274090]
        · simp [e, w274090]
    rw [← det_submatrix_equiv_self finSumFinEquiv, t2, det_fromBlocks_zero₂₁, det_smul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hw) (Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (div_ne_zero (hk i) (by rwa [nu _ w573381])) two_pi_I_ne_zero)
  · obtain ⟨e, e0, he⟩ := B.mono
    have n0 : 0 < e * Fintype.card (Equiv.Perm (w529675 g L)) := Nat.mul_pos e0 Fintype.card_pos
    refine ⟨_, n0, fun γ hγ v w573381 => ?_⟩
    obtain ⟨π, ζ, w617143, -, w020316⟩ := he γ ((B.mem γ).1 hγ).1
    obtain ⟨s₀, w209388, w574720⟩ := w020316 _ w573381
    obtain ⟨-, s2, s, -, s1, w624511⟩ := st γ hγ v w573381
    have it : ∀ (j : ℕ) c, (s ^ e) ^ j * co L (sym v) (none, ((show Equiv.Perm (w529675 g L) from π none) ^ j) c) ^ e =
        (s₀ ^ e) ^ j * co L (sym v) (none, c) ^ e := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro c
        have h1 := congrArg (· ^ e) (w574720 (none, c))
        simp only [s1, Pi.smul_apply, smul_eq_mul, mul_pow, w617143, mul_one] at h1
        rw [pow_succ' (s ^ e), pow_succ (show Equiv.Perm (w529675 g L) from π none), Equiv.Perm.mul_apply, mul_assoc, ih,
          mul_left_comm, h1, pow_succ, mul_assoc]
    have h1 := it (Fintype.card (Equiv.Perm (w529675 g L))) (ι c₀)
    rw [pow_card_eq_one, Equiv.Perm.one_apply, ← hι] at h1
    rw [← nu _ s2, ← nu _ w573381, w624511, mul_pow]
    by_cases h0 : co M (sym v) (none, c₀) = 0
    · rw [h0, zero_pow (by omega), mul_zero, mul_zero]
    rw [pow_mul' s, pow_mul s, mul_right_cancel₀ (pow_ne_zero e h0) h1, pow_mul (det _), ← w209388, pow_mul' s₀,
      pow_right_comm]

end w228282.w468798.w799655
