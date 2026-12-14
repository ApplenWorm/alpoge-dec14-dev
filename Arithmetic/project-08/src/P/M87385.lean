module
public import P.M07818
public import P.M93627

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 Finset

section w991617
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w552000 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w451246 {x : F} (h : x = 0 ∨ x = 1) : ht x ≤ 0 := by
  rcases h with rfl | rfl <;> simp [ht]

private theorem w645148 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w318764 i j).trans hH, fun j => (w081617 j).trans hH, he⟩

private theorem w697993 {t y f : K} {g : ℕ} {H : ℝ} (h : v208099 F t y g H f) : 0 ≤ H := by
  obtain ⟨A, -, -, -, -, w318764, -, -⟩ := h
  have := w318764 (A.natDegree + 1) 0
  rwa [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), coeff_zero, ht, Height.logHeight₁_zero,
    zero_div] at this

private theorem w906848 (t y : K) : v208099 F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => w451246 ?_,
    fun j => w451246 ?_, by simp⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_X]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem w734028 (t y : K) : v208099 F t y 1 0 y := by
  refine ⟨X, 1, one_ne_zero, ⟨natDegree_X_le, fun i => ?_⟩, by simp, fun i j => w451246 ?_,
    fun j => w451246 ?_, by simp⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_X]; split_ifs
    · rw [coeff_one]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem w642139 {t y f : K} {g j : ℕ} {H : ℝ} (h : v208099 F t y g H f) (hj : j ≤ g) :
    v208099 F t y (2 * g) H (t ^ j * f) := by
  have hH : 0 ≤ H := w697993 h
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  refine ⟨C (X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, w259668.trans (by omega), fun i l => ?_, w081617, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := hA.2 i
    omega
  · rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · exact w318764 _ _
    · rw [ht, Height.logHeight₁_zero, zero_div]; exact hH
  · rw [eval₂_mul, eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
    ring

omit [NumberField F] in
private theorem w713358 (O : v566686 F K) {t : K} (w686547 : t ∈ O.1) (p : F[X]) : aeval t p ∈ O.1 :=
    by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (O.2.1 c) (O.1.pow_mem w686547 n)

omit [NumberField F] in
private theorem eval₂_mem (O : v566686 F K) {t y : K} (w686547 : t ∈ O.1) (w598112 : y ∈ O.1) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n c => rw [eval₂_monomial]; exact mul_mem (w713358 O w686547 c) (O.1.pow_mem w598112 n)

private theorem w108040 (hV : w189488) {t y f : K} {g : ℕ} {H : ℝ} (h : v208099 F t y g H f)
    (ht : Transcendental F t) : ∃ b : K, b ≠ 0 ∧ v208099 F t y g H b ∧
      ∀ O : v566686 F K, t ∈ O.1 → y ∈ O.1 → v080867 O b ≠ 0 → f ∈ O.1 := by
  have hH : 0 ≤ H := w697993 h
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  have w068587 : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
  refine ⟨aeval t B, w068587, ⟨C B, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i l => ?_,
    fun l => ?_, by simp⟩, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp [w259668]
  · rw [coeff_C]; split_ifs
    · exact w081617 l
    · rw [coeff_zero, w351061.ht, Height.logHeight₁_zero, zero_div]; exact hH
  · exact (w451246 (by rw [coeff_one]; split_ifs <;> simp)).trans hH
  · intro O w686547 w598112 hb
    obtain ⟨-, -, -, hinv⟩ := (hV F K).1 O
    have hf : f = (aeval t B)⁻¹ * A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← he, inv_mul_cancel_left₀ w068587]
    rw [hf]
    exact mul_mem (hinv _ hb) (eval₂_mem O w686547 w598112 A)

end w991617

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w289981 (hV : w189488) (O : v566686 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    :
    v080867 O (a * b) = v080867 O a * v080867 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨a, ha⟩ ⟨b, hb⟩
  rw [hφ, hφ, hφ] at h
  exact h

private theorem w927960 (hV : w189488) (O : v566686 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    (w055743 : v080867 O b ≠ 0) : b⁻¹ ∈ O.1 ∧ v080867 O (a / b) = v080867 O a / v080867 O b := by
  obtain ⟨-, -, hc, hinv⟩ := (hV F K).1 O
  have w521748 : b⁻¹ ∈ O.1 := hinv b w055743
  refine ⟨w521748, ?_⟩
  have hb' : b ≠ 0 := by
    rintro rfl
    apply w055743
    simpa using hc 0
  have hv1 : v080867 O (1 : K) = 1 := by simpa using hc 1
  have h1 := w289981 hV O hb w521748
  rw [mul_inv_cancel₀ hb', hv1] at h1
  rw [div_eq_mul_inv, w289981 hV O ha w521748, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1.symm]

end Values

section Counting

private theorem v237381 {ι α : Type} (T : Finset ι) (s : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ T, (s i).encard ≤ c) : (⋃ i ∈ T, s i).encard ≤ T.card * c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc (s a ∪ ⋃ i ∈ T, s i).encard
        ≤ (s a).encard + (⋃ i ∈ T, s i).encard := Set.encard_union_le _ _
      _ ≤ c + T.card * c := add_le_add (h a (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      _ = ((T.card + 1 : ℕ) : ℕ∞) * c := by push_cast; ring

private theorem w250281 {F n : Type} [Field F] [Fintype n] [DecidableEq n] (M : Matrix n n
    F[X]) (e : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ Fintype.card n * e := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : n, e := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * e := by simp

end Counting


section Bounds

private theorem w580864 (w482950 : w648276) {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) :
    (∀ i j x, i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b) ∧
    (∀ i x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧
      x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ 4 ≤ G^[1] b := by
  obtain ⟨-, -, -, hmono, w682047, -⟩ := w482950 G hG
  refine ⟨fun i j x hij hx => hx.trans (hmono i j b b hij le_rfl), fun i x y hx hy => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -, w911673⟩ := w682047 i b x y hx hy
    exact ⟨h1, h2, h3, w911673⟩
  · rw [Function.iterate_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b

private theorem v708517 (w482950 : w648276) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) + G (G (G (2 *
        g))) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := w580864 w482950 hG g
  have w586492 : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) w586492
  have a1 : G g ≤ G^[1] g := (cl 0 g g w586492 w586492).2.2.2
  have w461590 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have a2 : g * G g ≤ G^[2] g := (cl 1 g (G g) g1 a1).2.1
  have w593284 : 2 * g ≤ G^[2] g := (cl 1 2 g w461590 g1).2.1
  have w969461 : 2 * g * g ≤ G^[3] g := (cl 2 (2 * g) g w593284 (up 0 2 g (by norm_num) w586492)).2.1
  have w560602 : 2 * g * g * (2 * g) ≤ G^[4] g := (cl 3 _ _ w969461 (up 2 3 _ (by norm_num) w593284)).2.1
  have w531508 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ w593284 w593284).2.2.2
  have w355749 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ w531508 w531508).2.2.2
  have w142267 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ w355749 w355749).2.2.2
  have s1 : G g + g * G g ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) a1) (up 2 5 _ (by norm_num)
      a2)).1
  have s2 : G g + g * G g + g * G g ≤ G^[7] g := (cl 6 _ _ s1 (up 2 6 _ (by norm_num) a2)).1
  have w624511 : G g + g * G g + g * G g + 2 * g * g * (2 * g) ≤ G^[8] g :=
    (cl 7 _ _ s2 (up 4 7 _ (by norm_num) w560602)).1
  have w886459 : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) ≤ G^[9] g :=
    (cl 8 _ _ w624511 (up 3 8 _ (by norm_num) w531508)).1
  have w407511 : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) ≤ G^[10] g
      :=
    (cl 9 _ _ w886459 (up 5 9 _ (by norm_num) w142267)).1
  have w215507 := (cl 10 _ _ w407511 (up 5 10 _ (by norm_num) w142267)).1
  exact (up 11 99 _ (by norm_num) w215507).trans (hG' g)

private theorem v159485 (w482950 : w648276) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    2 * G (G (G (2 * g))) * (2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := w580864 w482950 hG g
  have w586492 : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) w586492
  have a1 : G g ≤ G^[1] g := (cl 0 g g w586492 w586492).2.2.2
  have w461590 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have w261492 : 1 ≤ G^[1] g := le_trans (by norm_num) h4
  have w315924 : 3 ≤ G^[1] g := le_trans (by norm_num) h4
  have w593284 : 2 * g ≤ G^[2] g := (cl 1 2 g w461590 g1).2.1
  have w531508 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ w593284 w593284).2.2.2
  have w355749 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ w531508 w531508).2.2.2
  have w142267 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ w355749 w355749).2.2.2
  have c1 : 2 * G (G (G (2 * g))) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) w461590) w142267).2.1
  have c2 : 1 + G (2 * g) ≤ G^[4] g := (cl 3 _ _ (up 1 3 _ (by norm_num) w261492) w531508).1
  have w915672 : G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[5] g := (cl 4 _ _ w355749 c2).2.1
  have w905775 : 2 + G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) w461590)
      w915672).1
  have w383179 : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g ≤ G^[7] g :=
    (cl 6 _ _ w905775 (up 1 6 _ (by norm_num) a1)).1
  have w550517 : G g ^ 3 ≤ G^[2] g := (cl 1 _ _ a1 w315924).2.2.1
  have w548892 : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3 ≤ G^[8] g :=
    (cl 7 _ _ w383179 (up 2 7 _ (by norm_num) w550517)).1
  have w421463 := (cl 8 _ _ (up 6 8 _ (by norm_num) c1) w548892).2.1
  exact (up 9 99 _ (by norm_num) w421463).trans (hG' g)

private theorem w111083 (w482950 : w648276) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) : G g ≤ G' g :=
    by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, -, -⟩ := w580864 w482950 hG g
  have a1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
  exact (up 1 99 _ (by norm_num) a1).trans (hG' g)

end Bounds


section w459132
variable {L F : Type} [Field L] [Field F]

private theorem v511997 (z : v294081 L F) : z.val 1 = 1 := by
  simp only [v294081.val, z.A.one_mem, dite_true]
  exact map_one z.φ

private theorem v939105 (z : v294081 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [v294081.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private theorem v122144 (z : v294081 L F) {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ = (z.val x)⁻¹ := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← v939105 z hx hx', mul_inv_cancel₀ h0, v511997]
  exact eq_inv_of_mul_eq_one_right h

private theorem v834441 (z : v294081 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, v939105 z hx hy', v122144 z hy hy' h0, div_eq_mul_inv]

end w459132

theorem w238760 : w848543 := by
  classical
  intro w482950 hV w477261 G G' hlift hrep hcov F K _ _ _ _ 𝓑 P₀ y g H₀ hS hgen
  have hK := hS.w482450
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have w004413 : 0 ≤ H₀ := by
    have h0 : 0 ≤ v319926 P₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => w552000 _
    exact h0.trans hS.height_le
  obtain ⟨hlt, -, -, -, -⟩ := w482950 G hlift.1
  obtain ⟨hli, -, w053551, -, -⟩ := w477261 F K 𝓑
  have w132578 : 1 < Fintype.card 𝓑.v185394 := lt_of_lt_of_le (by norm_num) (hgen.trans w053551)
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card w132578
  have w346229 : 𝓑.s a₀ ≠ 0 := hli.ne_zero a₀
  have hr : Transcendental F (𝓑.s a₁ * (𝓑.s a₀)⁻¹) := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 _ halg
    have h2 : LinearIndependent F ![𝓑.s a₀, 𝓑.s a₁] := by
      have := hli.comp ![a₀, a₁] (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
          [eq_comm])
      convert this using 1
      ext i; fin_cases i <;> rfl
    have := (LinearIndependent.pair_iff.1 h2 c (-1) (by
      rw [Algebra.smul_def, hc, inv_mul_cancel_right₀ w346229, neg_one_smul, add_neg_cancel])).2
    norm_num at this
  have w378662 : 𝓑.D (𝓑.s a₁ * (𝓑.s a₀)⁻¹) ≠ 0 := w912874 hK 𝓑.D 𝓑.w308399 hr
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hg2 : 2 ≤ g := (hgen.trans w053551).trans hS.card_le
  have w218695 : ∀ a, v208099 F 𝓑.t y (2 * g) H₀ (𝓑.s a) := fun a =>
    w642139 (hS.basis a.1).2 (by have := a.2.isLt; have := hS.w119525 a.1; omega)
  have w154355 : v208099 F 𝓑.t y (2 * g) H₀ 𝓑.t := w645148 (w906848 _ _) (by omega) w004413
  have w176903 : v208099 F 𝓑.t y (2 * g) H₀ y := w645148 (w734028 _ _) (by omega) w004413
  have w795580 : ∀ n, g ≤ n → w027929 P₀ n := fun n hn =>
    ⟨hS.degree.1.trans hn, fun i => (hS.degree.2 i).trans hn⟩
  have hR := fun (n : ℕ) (H : ℝ) (hn : g ≤ n) (hH : H₀ ≤ H) =>
    hrep F K P₀ 𝓑.t y 𝓑.D n H hS.model 𝓑.w308399 (w795580 n hn) (hS.height_le.trans hH)
  have hg₂ : 2 * g ≤ G (2 * g) := (hlt _).le
  have hg₃ : G (2 * g) ≤ G (G (2 * g)) := (hlt _).le
  have hG₂ : (1 : ℝ) ≤ G (2 * g) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt (2 * g)))
  have w579846 : (1 : ℝ) ≤ G (G (2 * g)) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt _))
  have hH₂ : H₀ ≤ G (2 * g) * (1 + H₀) := by nlinarith
  have w374471 : G (2 * g) * (1 + H₀) ≤ G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) := by nlinarith
  have hinv : v208099 F 𝓑.t y (G (2 * g)) (G (2 * g) * (1 + H₀)) (𝓑.s a₀)⁻¹ :=
    ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (w218695 a₀) (w218695 a₀)).1 _ (Or.inr (Or.inr (Or.inl
        rfl)))
  have w227885 : v208099 F 𝓑.t y (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)))
      (𝓑.s a₁ * (𝓑.s a₀)⁻¹) :=
    ((hR (G (2 * g)) (G (2 * g) * (1 + H₀)) (by omega) hH₂).2 _ _
      (w645148 (w218695 a₁) hg₂ hH₂) hinv).1 _ (Or.inr (Or.inl rfl))
  have w791105 := hR (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀))) (by omega) (hH₂.trans
      w374471)
  have w553300 := (w791105.2 _ _ w227885 (w645148 w154355 (hg₂.trans hg₃) (hH₂.trans w374471))).2.2 w378662
  have w554858 := (w791105.2 _ _ w227885 (w645148 w176903 (hg₂.trans hg₃) (hH₂.trans w374471))).2.2 w378662
  have w901225 := ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (w218695 a₀) (w218695 a₀)).2.1 w346229
  have hR₁ := hR g H₀ le_rfl le_rfl
  choose w330351 w190233 w619382 w699958 using fun l => w108040 hV (hS.basis l).1 𝓑.transcendental
  choose w236842 w712295 w196955 w506190 using fun l => w108040 hV (hS.basis l).2 𝓑.transcendental
  obtain ⟨Ξ, S, hcard, w943557, hSc, hcov'⟩ := hcov F K 𝓑 P₀ y g H₀ hS
  set Δ := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hΔ
  set r' := 𝓑.s a₁ * (𝓑.s a₀)⁻¹ with hr'
  set g₃ := G (G (2 * g)) with w750135
  set H₃ : ℝ := G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) with w775788
  let B₁ : Set (v566686 F K) := {O | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  let B₂ : Set (v566686 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | v080867 O (w330351 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (v080867 O 𝓑.t) + ht (v080867 O y)) < ht (v080867 O (w330351 l))}
  let B₃ : Set (v566686 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | v080867 O (w236842 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (v080867 O 𝓑.t) + ht (v080867 O y)) < ht (v080867 O (w236842 l))}
  let B₄ : Set (v566686 F K) := {O | Δ.eval (v080867 O 𝓑.t) = 0}
  let w026298 : Set (v566686 F K) := {O | v080867 O (𝓑.s a₀) = 0 ∨
    (G (2 * g) : ℝ) * (1 + H₀ + ht (v080867 O 𝓑.t) + ht (v080867 O y)) < ht (v080867 O (𝓑.s a₀))}
  let w903183 : Set (v566686 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (v080867 O r')) < ht (v080867 O 𝓑.t)}
  let w349256 : Set (v566686 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (v080867 O r')) < ht (v080867 O y)}
  have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hc₁ : B₁.encard ≤ G g := hR₁.1
  have hc₂ : B₂.encard ≤ (g : ℕ∞) * G g := by
    refine (v237381 _ _ _ fun l _ => (hR₁.2 _ _ (w619382 l) (w619382 l)).2.1 (w190233 l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₃ : B₃.encard ≤ (g : ℕ∞) * G g := by
    refine (v237381 _ _ _ fun l _ => (hR₁.2 _ _ (w196955 l) (w196955 l)).2.1 (w712295 l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₄ : B₄.encard ≤ ((2 * g * g * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : B₄ ⊆ ⋃ c ∈ Δ.roots.toFinset, {O : v566686 F K | v080867 O 𝓑.t = c} := by
      intro O hO
      have w494166 : Δ.eval (v080867 O 𝓑.t) = 0 := hO
      exact Set.mem_biUnion (Multiset.mem_toFinset.2 ((mem_roots (v354052.w764477 𝓑)).2
          w494166)) rfl
    have w824709 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * g) := by
      have := w250281 (Matrix.of fun l l' => 𝓑.table l l' 0) (2 * g) (by
        intro l l'
        by_cases h0 : 𝓑.table l l' 0 = 0
        · simp [h0]
        · have h1 := 𝓑.w495396 l l' 0 h0
          have h2 := hS.w119525 l
          have h3 := hS.w119525 l'
          simp only [Matrix.of_apply]
          omega)
      rwa [Fintype.card_fin] at this
    have hroots : Δ.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans w824709)
    refine (Set.encard_le_encard hsub).trans ((v237381 _ _ _ fun c _ => (hV F K).2 _
      𝓑.transcendental hfin c).trans ?_)
    rw [hrank]
    have : Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ 2 * g * g * (2 * g) := by
      calc Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ ((𝓑.m + 1) * (2 * g)) * (2 * (𝓑.m + 1)) :=
            Nat.mul_le_mul_right _ hroots
        _ ≤ (g * (2 * g)) * (2 * g) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (by omega)
        _ = 2 * g * g * (2 * g) := by ring
    exact_mod_cast this
  have w462591 : w026298.encard ≤ G (2 * g) := w901225
  have w857313 : w903183.encard ≤ G g₃ := w553300
  have w037858 : w349256.encard ≤ G g₃ := w554858
  have w547274 := w111083 w482950 hlift g
  have hN1 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.zero_lt_of_lt (hlt g))
  refine ⟨Ξ, S, B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ w026298 ∪ w903183 ∪ w349256, hcard.trans w547274, fun u hu => ⟨(w943557 u hu).1,
    w645148 (w943557 u hu).2 w547274 (mul_le_mul_of_nonneg_right (by exact_mod_cast w547274) (by
        linarith))⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast w547274) (by linarith))⟩, ?_, ?_⟩
  · have hu : ∀ (s t : Set (v566686 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤
      a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    refine le_trans ?_ (Nat.cast_le.2 (v708517 w482950 hlift g))
    push_cast
    push_cast at hc₄
    exact hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ hc₁ hc₂) hc₃) hc₄)
        w462591) w857313) w037858
  · intro L _ _ D ι z O S' E hO w490566 w100591 hD w078838 w319505 hS' hE w740289
    simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, w911673⟩, h7⟩ := hO
    obtain ⟨w686547, w598112, w886360⟩ : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := not_not.1 h1
    have w124650 : ∀ l, 𝓑.ω l ∈ O.1 := fun l =>
      w699958 l O w686547 w598112 fun hz => h2 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have w924089 : ∀ l, 𝓑.dual l ∈ O.1 := fun l =>
      w506190 l O w686547 w598112 fun hz => h3 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have w008085 : Δ.eval (v080867 O 𝓑.t) ≠ 0 := h4
    have w876161 : v080867 O (𝓑.s a₀) ≠ 0 := fun hz => h5 (Or.inl hz)
    have w060244 : ht (v080867 O 𝓑.t) ≤ G g₃ * (1 + H₃ + ht (v080867 O r')) := not_lt.1 w911673
    have w967089 : ht (v080867 O y) ≤ G g₃ * (1 + H₃ + ht (v080867 O r')) := not_lt.1 h7
    have w290170 : ∀ a, 𝓑.s a ∈ O.1 := fun a => show 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1 ∈ O.1 from
      O.1.toSubring.mul_mem (O.1.toSubring.pow_mem w686547 _) (w924089 _)
    have w406717 : w712604 𝓑 y (ht (v080867 O 𝓑.t) + ht (v080867 O y) + ∑ l, ht (v080867 O (𝓑.ω l)) +
        ∑ l, ht (v080867 O (𝓑.dual l))) O := by
      have w038838 : 0 ≤ ∑ l, ht (v080867 O (𝓑.ω l)) := Finset.sum_nonneg fun _ _ => w552000 _
      have w579870 : 0 ≤ ∑ l, ht (v080867 O (𝓑.dual l)) := Finset.sum_nonneg fun _ _ => w552000 _
      have w846707 := w552000 (v080867 O 𝓑.t)
      have hy0 := w552000 (v080867 O y)
      refine ⟨w886360, w008085, ?_⟩
      rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨w686547, by linarith⟩
      · exact ⟨w598112, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (v080867 O (𝓑.ω l))) (fun _ _ => w552000 _)
          (Finset.mem_univ l)
        exact ⟨w124650 l, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (v080867 O (𝓑.dual l))) (fun _ _ => w552000
          _)
          (Finset.mem_univ l)
        exact ⟨w924089 l, by linarith⟩
    have hq : ∀ u ∈ Ξ, v080867 O (𝓑.D u / u) = v080867 O (𝓑.D u) / v080867 O u := fun u hu =>
      (w927960 hV O (w319505 u hu).2.1 (w319505 u hu).1 (w319505 u hu).2.2).2
    have w135205 : v080867 O (0 : K) = 0 := by
      obtain ⟨-, -, hc0, -⟩ := (hV F K).1 O
      have := hc0 0
      rwa [map_zero] at this
    have hc := hcov' O _ w406717 fun u hu => (w319505 u hu).2.2
    have w502249 := w430133 Ξ (fun u => v080867 O (𝓑.D u) / v080867 O u) (fun u w => w
        (v080867 O u) = 1)
      (x₁ := v080867 O (𝓑.s a₁)) w876161 S (N := G g) (Nat.zero_lt_of_lt (hlt g)) E
      (fun w ν hν w789863 => by
        obtain ⟨u, hu, hb⟩ := (hc w).1 ν hν w789863
        refine ⟨u, hu, ?_, ?_⟩ <;> rw [← hq u hu] <;> exact hb _)
      (fun w hw hS1 => by
        obtain ⟨u, hu, hu1, hb⟩ := (hc w).2 hw hS1
        refine ⟨u, hu, ?_, ?_, hu1⟩ <;> rw [map_div₀, hu1, div_one] <;> exact (hb _ a₀).1)
      (fun a b ha hb hU => by
        have w904699 : ∀ u ∈ Ξ, z.val (D (ι u) / ι u) = v080867 O (𝓑.D u) / v080867 O u := by
          intro u hu
          obtain ⟨w204069, w140141, hu0⟩ := w319505 u hu
          have e1 := w490566 u w204069
          have e2 := w490566 _ w140141
          have w235109 : u ≠ 0 := fun h => hu0 (by rw [h, w135205])
          have w886568 : ι u ≠ 0 := (map_ne_zero ι).2 w235109
          rw [hD u, v834441 z e2.1 e1.1 (w078838 _ e1.1 (by rw [e1.2]; exact hu0)) w886568, e1.2, e2.2]
        have w387345 := w740289 (fun _ v => ι (a v)) (fun _ w => ι (b w))
          (fun _ v => Finset.mem_map_of_mem _ (ha v)) (fun _ w => Finset.mem_map_of_mem _ (hb w))
              (by
            intro w hw _
            have hu := hU w fun c hc => by
              have := hw _ (hS' c hc)
              rw [(w100591 c).2] at this
              exact this.le
            rw [(w490566 _ (w319505 _ (hb w)).1).2]
            exact hu)
        simp only [Finset.univ_unique, Finset.sum_singleton] at w387345
        convert w387345 using 2 <;> funext v
        · exact (w904699 _ (ha v)).symm
        · exact (w904699 _ (hb v)).symm)
    have hrv : v080867 O r' = v080867 O (𝓑.s a₁) / v080867 O (𝓑.s a₀) := by
      rw [hr', ← div_eq_mul_inv]
      exact (w927960 hV O (w290170 a₁) (w290170 a₀) w876161).2
    have w595136 : (0 : ℝ) ≤ G g := by positivity
    have w956764 : ∑ c ∈ S, ht c ≤ G g * (G g * (1 + H₀)) := by
      calc ∑ c ∈ S, ht c ≤ ∑ c ∈ S, ((G g : ℝ) * (1 + H₀)) := Finset.sum_le_sum fun c hc => (hSc c
          hc).2
        _ = S.card * (G g * (1 + H₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ G g * (G g * (1 + H₀)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.le_add_left S.card Ξ.card).trans hcard) (mul_nonneg w595136 (by
                linarith))
    have w463900 : Real.log (G g) ≤ G g := (Real.log_le_sub_one_of_pos (by linarith)).trans (by
        linarith)
    have w831384 : ht (v080867 O r') ≤ G g + G g * (G g * (G g * (1 + H₀))) + E := by
      rw [hrv]
      nlinarith [mul_le_mul_of_nonneg_left w956764 w595136]
    have hconst' : (2 : ℝ) * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
      exact_mod_cast v159485 w482950 hlift g
    have w801478 : (0 : ℝ) ≤ g₃ := by positivity
    have w157352 : (0 : ℝ) ≤ G (2 * g) := by positivity
    have w671926 : (0 : ℝ) ≤ G g₃ := by positivity
    have key : 1 + H₃ + ht (v080867 O r') ≤ (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)
        := by
      rw [w775788]
      nlinarith [mul_nonneg w801478 w004413, mul_nonneg w801478 hE, mul_nonneg (mul_nonneg w801478 w157352) hE,
        mul_nonneg w595136 w004413, mul_nonneg w595136 hE, mul_nonneg (pow_nonneg w595136 3) hE]
    calc ht (v080867 O 𝓑.t) + ht (v080867 O y) ≤ 2 * G g₃ * (1 + H₃ + ht (v080867 O r')) := by linarith
      _ ≤ 2 * G g₃ * ((2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2 * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E) := by ring
      _ ≤ G' g * (1 + H₀ + E) := mul_le_mul_of_nonneg_right hconst' (by linarith)

end w387988.w897473
