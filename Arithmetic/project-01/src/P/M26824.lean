import P.M99357
import P.M91580

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
namespace v286093
open w581521.L
variable {n : ℕ} {D : w063846} {U : w508236 D.n} {x y : w295602 D.n ℝ}

theorem w939227 {ι κ : Type} [Finite ι] [Finite κ] (B : ℝ) : {v : ι → κ → ℤ | ∀ i j, |(v i j : ℝ)| ≤ B}.Finite :=
  (Set.Finite.pi' fun _ : ι => Set.Finite.pi' fun _ : κ => Set.finite_Icc (-⌈B⌉) ⌈B⌉).subset fun v h i j =>
    abs_le.1 (by exact_mod_cast (h i j).trans (Int.le_ceil B))
theorem w252162 {W : w508236 n} (h : ∀ a, w684624 a ∈ W) (a : w295602 n ℚ) : a ∈ W := by
  rw [pi_eq_sum_univ' a]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h (Pi.single i 1) using 1
  funext j; simp [w684624, Pi.single_apply]
theorem find (w222901 : w112019) : F.w298796 := by
  intro D P c N c0
  obtain ⟨C, hC⟩ := w222901 D P c c0
  refine ((w939227 (C * N ^ 2)).image fun v : w427199 D.n ℤ =>
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin).subset ?_
  rintro U ⟨d, y, r, o⟩
  obtain ⟨v, b, h⟩ := hC U y N r o d
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := w252162 (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← w680328]; exact (h a).1
  refine ⟨v, b, le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩⟩
  have z := w458269 o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := w252162 (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (w825663 D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h a).2 w hw
        rw [w680328] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 d.1.ne')]

theorem w257306 {Q : w427199 n ℝ} (h : Q.PosDef) (u v : w295602 n ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial, h.1.eq, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * (u ⬝ᵥ Q *ᵥ v)) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, s] at this
    linarith
  rw [discrim] at this; linarith
theorem w038713 (h : x ∈ D.X) (u v : w295602 D.n ℝ) :
    (u ⬝ᵥ w825663 D.L ℝ *ᵥ v) ^ 2 ≤ (u ⬝ᵥ D.w569409 x *ᵥ u) * (v ⬝ᵥ D.w569409 x *ᵥ v) := by
  have := w257306 (w716345 h) u (w178655 D.L x *ᵥ v)
  rwa [w928618 u (_ *ᵥ v), w928618 (_ *ᵥ v), mulVec_mulVec v (w178655 D.L x), w310680 (w409743 h).1, one_mulVec, neg_sq,
    w198395 (_ *ᵥ v), ← w928618 v] at this
def w283547 (a : w295602 n ℤ) : w295602 n ℝ := w729349 (w684624 a)
theorem w454314 (γ : w473129 n) (a : w295602 n ℤ) : w283547 (γ.1 *ᵥ a) = w656176 ℝ γ *ᵥ w283547 a := by
  funext i; simp [w283547, w729349, w684624, mulVec, dotProduct]
theorem w375114 (s2 : w810138.w649985) (P : w473129 D.n) {c : ℝ} (c0 : 0 < c) {ν : ℝ} (n0 : 0 ≤ ν) : ∃ B : ℝ, ∀ x, D.v035323 P c x →
    ∀ (ι : Type) (b : ι → w295602 D.n ℤ), (∀ l, w283547 (b l) ⬝ᵥ D.w569409 x *ᵥ w283547 (b l) ≤ ν) →
      (∀ l, w178655 D.L x *ᵥ w283547 (b l) ∈ Submodule.span ℝ (Set.range fun l => w283547 (b l))) →
        ∀ l j, |((P⁻¹.1 *ᵥ b l) j : ℝ)| ≤ B := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  refine ⟨√(C * ν * ((ν + 1) / c)), ?_⟩
  rintro x ⟨hx, χ, w⟩ ι b hb st l j
  have e : w656176 ℝ P *ᵥ w283547 (P⁻¹.1 *ᵥ b l) = w283547 (b l) := by rw [w454314, mulVec_mulVec, (w619373 P).1, one_mulVec]
  have q : ∀ u v, u ⬝ᵥ ((w656176 ℝ P)ᵀ * D.w569409 x * w656176 ℝ P) *ᵥ v = (w656176 ℝ P *ᵥ u) ⬝ᵥ D.w569409 x *ᵥ w656176 ℝ P *ᵥ v := fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
  have := hC _ χ (w283547 (P⁻¹.1 *ᵥ b l)) ((ν + 1) / c) ν w (by positivity) (by rw [q, e]; exact hb l) (fun i hi => by
    have s1 : w283547 (Pi.single i 1 : w295602 D.n ℤ) = Pi.single i 1 := by
      funext j; simp only [w283547, w729349, w684624, Pi.single_apply]; split_ifs <;> simp
    refine ((one_mul _).symm.trans (single_dotProduct _ 1 i).symm).trans ?_
    rw [q, e, w928618, neg_eq_zero]
    refine (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans ((Submodule.span_le (p := LinearMap.ker
      (Matrix.toLinearMap₂' ℝ (w825663 D.L ℝ) (w656176 ℝ P *ᵥ Pi.single i 1)))).2 ?_ (st l))
    rintro _ ⟨m, rfl⟩
    refine (Matrix.toLinearMap₂'_apply' _ _ _).trans ?_
    have a := w038713 hx (w656176 ℝ P *ᵥ Pi.single i 1) (w283547 (b m))
    have a1 : c * ((w656176 ℝ P *ᵥ Pi.single i 1) ⬝ᵥ D.w569409 x *ᵥ w656176 ℝ P *ᵥ Pi.single i 1) ≤ χ i := by
      rw [← q]
      exact le_trans (mul_le_mul_of_nonneg_left (by simpa using le_abs_self _) c0.le) (w.2.2.1 i i)
    have a2 := (w716345 hx).posSemidef.dotProduct_mulVec_nonneg (w656176 ℝ P *ᵥ Pi.single i 1)
    rw [star_trivial] at a2
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (w656176 ℝ P *ᵥ Pi.single i 1) ⬝ᵥ w825663 D.L ℝ *ᵥ w283547 (b m) = z :=
      ⟨(P.1 *ᵥ Pi.single i 1) ⬝ᵥ w825663 D.L ℤ *ᵥ b m, by
        rw [← s1, ← w454314]; simp [w283547, w729349, w684624, w825663, dotProduct, mulVec]⟩
    rw [hz] at a ⊢
    rw [div_mul_eq_mul_div, div_lt_one c0] at hi
    have a3 : (z : ℝ) ^ 2 < 1 := lt_of_mul_lt_mul_left (a := c) (by
      nlinarith [mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left (hb m) a2)) c0.le,
        mul_le_mul_of_nonneg_right a1 n0, w.2.1 i]) c0.le
    have w560602 : z ^ 2 < 1 := by exact_mod_cast a3
    exact_mod_cast (by nlinarith : z = 0)) j
  exact Real.abs_le_sqrt (by simpa [w283547, w729349, w684624] using this)
theorem w053906 (V : w508236 n) : ∃ (s : ℕ) (z : Fin s → w295602 n ℤ), (∀ i, w684624 (z i) ∈ V) ∧
    w398963 V ≤ Submodule.span ℝ (Set.range fun i => w283547 (z i)) := by
  obtain ⟨s, t, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian V)
  choose d hd using fun i => IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (t i)
  choose z hz using hd
  have e : ∀ i, w684624 (z i) = ((d i : ℤ) : ℚ) • t i := fun i => funext fun j => by simpa [w684624] using hz i j
  refine ⟨s, z, fun i => e i ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ha
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun i => (r i : ℝ) / ((d i : ℤ) : ℝ), funext fun j => ?_⟩
  simp only [w283547, e, w729349, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ((d i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero (d i))
  field_simp
theorem w329292 {a z : w295602 D.n ℝ} (ha : a ∈ w398963 U) (hz : z ∈ w398963 (D.w481399 U)) : ad D.L ℝ a *ᵥ z = 0 := by
  rw [w605519, neg_eq_zero]
  refine w211200 (ad D.L ℝ z).mulVecLin ⊥ (fun b hb => ?_) ha
  rw [Submodule.mem_bot, mulVecLin_apply, w605519, neg_eq_zero]
  refine w211200 (ad D.L ℝ (w729349 b)).mulVecLin ⊥ (fun w hw => ?_) hz
  have : ad D.L ℚ b *ᵥ w = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hw b) hb
  rw [Submodule.mem_bot, mulVecLin_apply, w691207, ← w149188, this]
  funext i; simp [w729349]
theorem w344376 (o : D.w496948 (D.w481399 U) y) (h : x - y ∈ w398963 U) {z : w295602 D.n ℝ} (hz : z ∈ w398963 (D.w481399 U)) :
    w178655 D.L x *ᵥ z = w178655 D.L y *ᵥ z := by
  have e : ∀ z ∈ w398963 (D.w481399 U), ad D.L ℝ x *ᵥ z = ad D.L ℝ y *ᵥ z := fun z hz => by
    rw [← sub_eq_zero, ← sub_mulVec, ← w550753]; exact w329292 h hz
  simp only [w178655, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  rw [e z hz, e _ (w807714 o hz)]

theorem w290067 (s2 : w810138.w649985) (lv : F.w249175) (w924829 : F.w311857) (w497427 : F.w973823) (w599009 : F.w997614) (fd : F.w298796) : F.w194522 := by
  intro D P c U y c0 o
  obtain ⟨⟨N, d⟩, -, ⟨a, ha, hz⟩, w138154, -⟩ := w924829 D U y o
  obtain ⟨s, z, w622489, sp⟩ := w053906 (D.w481399 U)
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (sp hz)
  obtain ⟨B, hB⟩ := w375114 s2 P c0 (ν := ∑ i, |w283547 (z i) ⬝ᵥ D.w569409 y *ᵥ w283547 (z i)|) (by positivity)
  refine ((fd D P c N c0).image2 (fun U' (w : Fin s → w295602 D.n ℤ) => D.v460018 U' (∑ i, r i • w283547 (P.1 *ᵥ w i)))
    (w939227 B)).subset ?_
  rintro _ ⟨⟨γ, h, rfl⟩, _, ⟨x, hx, rfl⟩, w293067⟩
  have hm : w954675 D.L (w656176 ℝ γ) := w787498 h
  have w456816 : ∀ i, w178655 D.L (v089970 γ x) *ᵥ w283547 (γ.1 *ᵥ z i) = w656176 ℝ γ *ᵥ w178655 D.L y *ᵥ w283547 (z i) := fun i => by
    rw [w454314, show v089970 γ x = w656176 ℝ γ *ᵥ x from rfl, hm.w178655 (w619373 γ).1, mulVec_mulVec, mul_assoc, (w619373 γ).2, mul_one,
      ← mulVec_mulVec, w283547, w344376 w138154 hx.2 (w990276 (w622489 i))]
  refine ⟨_, ⟨w497516 h d, _, w293067, (v159054 lv w599009 h ((w497427 D U y o).1 x hx).1).1⟩, fun i => P⁻¹.1 *ᵥ γ.1 *ᵥ z i,
    hB _ w293067 _ _ (fun i => ?_) fun i => ?_, ?_⟩
  · rw [w928618, w456816, w454314, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec _ (w656176 ℝ γ)ᵀ,
      mulVec_mulVec _ (_ * _) (w656176 ℝ γ), w924887 h, ← w928618]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |w283547 (z i) ⬝ᵥ D.w569409 y *ᵥ w283547 (z i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · rw [w456816]
    refine (Submodule.span_le (p := Submodule.comap (w656176 ℝ γ).mulVecLin
      (Submodule.span ℝ (Set.range fun l => w283547 (γ.1 *ᵥ z l))))).2 ?_ (sp (w443828 w138154 (w990276 (w622489 i))))
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l, w454314 _ _⟩
  · rw [(v159054 lv w599009 h o).2.1]
    refine (w898133 ?_).symm
    have : ∑ i, r i • w283547 (P.1 *ᵥ P⁻¹.1 *ᵥ γ.1 *ᵥ z i) = w656176 ℝ γ *ᵥ (y - a) := by
      rw [← hr, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_mulVec _ P.1, Units.mul_inv, one_mulVec, w454314, mulVec_smul]
    rw [this, mulVec_sub, show v089970 γ y = w656176 ℝ γ *ᵥ y from rfl, sub_sub_cancel]
    exact w035153 ha

theorem w600845 {K : Set (w295602 D.n ℝ)} (kX : K ⊆ D.X) (w484959 : IsCompact K) : ∃ c, 0 < c ∧ ∀ x ∈ K, D.v035323 1 c x := by
  have w032096 : Continuous fun x : w295602 D.n ℝ => ad D.L ℝ x := (w447472 D.L ℝ).continuous_of_finiteDimensional
  have cm : Continuous D.w569409 := (continuous_const.mul (continuous_const.add ((w032096.pow 2).const_smul (2 : ℝ)))).neg
  obtain ⟨a, a0, ha⟩ := (w484959.prod (isCompact_sphere (0 : w295602 D.n ℝ) 1)).exists_forall_le'
    (f := fun p => p.2 ⬝ᵥ D.w569409 p.1 *ᵥ p.2) (a := 0)
    (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd)).continuousOn fun p hp =>
      (w716345 (kX hp.1)).dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  obtain ⟨B, hB⟩ := w484959.exists_bound_of_continuousOn (f := fun x i j => D.w569409 x i j) cm.continuousOn
  refine ⟨min (a / (D.n + 1)) (|B| + 1)⁻¹, by positivity, fun x hx => ⟨kX hx, fun _ => 1, ?_⟩⟩
  rw [show (1 : w473129 D.n).1.map (Int.cast : ℤ → ℝ) = 1 from w533388, transpose_one, one_mul, mul_one]
  refine ⟨(conjTranspose_eq_transpose_of_trivial _).symm.trans (w716345 (kX hx)).1, fun _ => one_pos, fun i j => ?_,
    fun m => ?_⟩
  · have : |D.w569409 x i j| ≤ |B| + 1 := (((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => D.w569409 x i j) i)).trans
      ((hB x hx).trans (le_abs_self B))).trans (lt_add_one _).le
    exact (mul_le_mul (min_le_right _ _) this (abs_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  · by_cases m0 : m = 0
    · simp [m0]
    have p := norm_pos_iff.2 m0
    have := ha (x, ‖m‖⁻¹ • m) ⟨hx, by simp [norm_smul, p.ne']⟩
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos p p)] at this
    have s : ∑ i, 1 * m i ^ 2 ≤ (D.n + 1) * (‖m‖ * ‖m‖) :=
      (Finset.sum_le_card_nsmul _ _ (‖m‖ * ‖m‖) fun i _ => by
        rw [one_mul, ← sq_abs, sq]; exact mul_self_le_mul_self (abs_nonneg _) (norm_le_pi_norm m i)).trans (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith)
    refine (mul_le_mul (min_le_left _ _) s (by positivity) (by positivity)).trans (le_trans (le_of_eq ?_) this)
    field_simp
theorem w511153 (lv : F.w249175) (w497427 : F.w973823) (w599009 : F.w997614) (ch : v568754.w832119) (o : D.w496948 U y)
    (f : ∀ K ⊆ D.X, IsCompact K → (D.w537560 (D.v460018 U y) K).Finite) {U' : w508236 D.n} (o' : D.w496948 U' x) {O : Set (w295602 D.n ℝ)}
    (op : IsOpen O) (w726451 : x ∈ O) (p : w473129 D.n → Prop) (a : ∀ γ, p γ → w323984 D.L D.y₀ γ)
    (h : ∀ v ∈ O ∩ D.v460018 U' x, ∃ γ, p γ ∧ v ∈ v089970 γ '' D.v460018 U y) : ∃ γ, p γ ∧ D.v460018 U' x ⊆ v089970 γ '' D.v460018 U y := by
  obtain ⟨_, ⟨-, γ, b, rfl⟩, c⟩ := (w497427 D U' x o').2.2 _ _ (op.inter Metric.isOpen_ball) ⟨w726451, Metric.mem_ball_self one_pos⟩
    ((f _ Set.inter_subset_right ((isCompact_closedBall x 1).inter_right (ch D).2.2.1)).subset
      (Set.sep_subset _ fun Z => ∃ γ, p γ ∧ Z = v089970 γ '' D.v460018 U y))
    (by rintro _ ⟨-, γ, b, rfl⟩; exact ⟨_, _, (v159054 lv w599009 (a γ b) o).1, (v159054 lv w599009 (a γ b) o).2.1⟩) fun v w573381 => by
      obtain ⟨γ, b, c⟩ := h v ⟨w573381.1.1, w573381.2⟩
      exact ⟨_, ⟨⟨⟨γ, a γ b, rfl⟩, v, c, Metric.ball_subset_closedBall w573381.1.2, w573381.2.1⟩, γ, b, rfl⟩, c⟩
  exact ⟨γ, b, c⟩
theorem w409841 (lv : F.w249175) (w497427 : F.w973823) (w599009 : F.w997614) (ch : v568754.w832119) (w665339 : F.w194522) : F.w410663 := by
  intro D U y o
  have f : ∀ K ⊆ D.X, IsCompact K → (D.w537560 (D.v460018 U y) K).Finite := fun K a b =>
    let ⟨c, c0, h⟩ := w600845 a b
    (w665339 D 1 c U y c0 o).subset fun _ m => ⟨m.1, m.2.mono (Set.inter_subset_inter_right _ h)⟩
  exact ⟨f, fun M U' y' o' s => w511153 lv w497427 w599009 ch o f o' isOpen_univ trivial (· ∈ D.w499190 M)
    (fun γ h => (((lv D M).1 γ).1 h).1) fun v w573381 => let ⟨γ, a, w, b, e⟩ := s w573381.2; ⟨γ, a, w, b, e.symm⟩⟩
theorem w307534 (lv : F.w249175) (w497427 : F.w973823) (w599009 : F.w997614) (ch : v568754.w832119) (w331580 : F.w410663) : F.w078834 := by
  rintro D U y O o op ⟨x, w726451, hx⟩
  by_contra ne
  have w109143 : ∀ γ ∈ D.w499190 3, w323984 D.L D.y₀ γ := fun γ h => (((lv D 3).1 γ).1 h).1
  obtain ⟨o', em⟩ := (w497427 D U y o).1 x hx
  obtain ⟨γ, ⟨a, b⟩, c⟩ := w511153 lv w497427 w599009 ch o (w331580 D U y o).1 o' op w726451
    (fun γ => γ ∈ D.w499190 3 ∧ v089970 γ '' D.v460018 U y ≠ D.v460018 U y) (fun γ h => w109143 γ h.1) fun v w573381 => by
      rw [w898133 hx.2] at w573381
      by_contra z
      refine ne ⟨v, w573381.1, w573381.2, fun γ a m => by_contra fun e => z ⟨γ⁻¹, ⟨inv_mem a, fun e' => e ?_⟩, _, m, ?_⟩⟩
      · conv_lhs => rw [← e', Set.image_image]
        simp only [← w963817, mul_inv_cancel, v834731, Set.image_id']
      · rw [← w963817, inv_mul_cancel, v834731]
  obtain ⟨t1, t2, w823203⟩ := v159054 lv w599009 (w109143 γ a) o
  rw [t2] at b c
  have m := c (w529582 hx.1)
  obtain ⟨w538570, e2⟩ := (w497427 D _ _ t1).1 x m
  rw [← w898133 m.2] at b c
  exact b ((((w497427 D U x o').2.1 _ w538570 c).2 (by rw [e2, w823203, em])).symm.trans (w898133 hx.2))
end v286093

end w581521
