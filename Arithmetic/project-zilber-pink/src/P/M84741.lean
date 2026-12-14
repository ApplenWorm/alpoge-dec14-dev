import P.M58639
import P.M32556
import P.M95602
import P.M79144
import P.M70020
import P.M87296

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w810138.w645496.T (w798397 w009280 w351777 up)
open w581521.w926680.T (v185148 clear)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y v : w295602 D.n ℝ} {T : ℝ}

theorem w405995 {P : ℕ → ℕ → Prop} (h : ∀ m, ∃ c, P m c) (n : ℕ) : ∃ c₀, ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c hc using h
  exact ⟨(Finset.range (n + 1)).sup c, fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩⟩
theorem w023054 (t : 2 ≤ T) {a b : ℝ} {i j : ℕ} (h : a ≤ T ^ i) (h' : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) :=
  (mul_le_mul h h' z (by positivity)).trans_eq (pow_add _ _ _).symm
theorem w860834 (t : 2 ≤ T) (C : ℕ) : (C : ℝ) ≤ T ^ C := by simpa using v185148 C 0 t
theorem w697016 {a : ℝ} {i : ℕ} (t : 2 ≤ T) (h : a ^ 2 ≤ T ^ (i + i)) : |a| ≤ T ^ i :=
  abs_le_of_sq_le_sq (by rwa [sq (T ^ i), ← pow_add]) (by positivity)
def v558972 (J A : v460876 g ℝ) : ℝ := (J * A * J * A).trace
theorem w415748 {σ : w300491 g} (h : σ ∈ w499241 g) {A : v460876 g ℤ} (s : w238469 (w163463 A)) (c : w040329 σ * w163463 A = w163463 A * w040329 σ) :
    v558972 (w040329 σ) (w163463 A) = (w576462 A : ℤ) := by
  have j := ((w550940 g).1 σ h).1
  replace s : _ = _ := s
  rw [w576462, Int.cast_neg, ← Rat.cast_intCast, ← w810138.w645496.T.w340817, ← w810138.w645496.T.w378253, w351777, w798397, w798397, w798397, v558972,
    ← trace_neg, show w163463 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show w163463 Aᵀ = (w163463 A)ᵀ from rfl]
  exact congrArg trace (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (c * w040329 σ + w163463 A * j + J (Fin g) ℝ * s - J_squared (Fin g) ℝ * w163463 A) * w163463 A)
theorem w917554 {A : v460876 g ℤ} : w238469 (w163463 A) ↔ w238469 A := by
  rw [w238469, w238469, ← show w163463 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show (w163463 A)ᵀ = w163463 Aᵀ from rfl,
    ← w798397, ← w798397, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [w163463, Matrix.add_apply, map_apply, Matrix.zero_apply, ← Int.cast_add, Int.cast_eq_zero]
theorem v879284 (w293067 : w810138.w883958) (g : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ σ ∈ w499241 g, ∀ (𝒜 : Set (v460876 g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, w238469 (w163463 A) ∧ v558972 (w040329 σ) (w163463 A) ≤ ν) → w040329 σ ∈ Submodule.span ℝ (w163463 '' 𝒜) → ∃ δ : w810138.w467740 g,
      (∀ i j, |w040329 (w810138.v089970 δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, w238469 A → ∀ i j, (w163463 δ.1 * A * w163463 δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * v558972 (w040329 σ) A := by
  obtain ⟨c, hc, w293067⟩ := w293067 g
  obtain ⟨a, ha, H⟩ := w810138.w314442 g c hc
  obtain ⟨b, hb, H'⟩ := w810138.w449285 (w613553 g) a ha
  have m0 := lt_min ha hb
  obtain ⟨R, w588463, w678882, w355143, w886707⟩ : ∃ R : ℕ, 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    obtain ⟨R, hR⟩ := exists_nat_ge (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨R, by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν w450665 h hs => ?_⟩
  obtain ⟨δ, r⟩ := w293067 σ hσ
  have e := w810138.w645496.T.w982188 w465531 δ hσ
  obtain ⟨χ, x1, w838305⟩ : ∃ χ : w613553 g → ℝ, (∀ i, χ (.inl i) = ((w810138.v089970 δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (w810138.v089970 δ.1 σ i i).im) ∧
    w810138.w654877 a (w810138.w814766 (w810138.v089970 δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((w810138.w650836 _ _ _ _ _ m0 ((w810138.w650836 _ Unit _ _ _ ha w838305).1 _ m0 (min_le_left _ _))).2 _ _
    ((w810138.w650836 _ Unit _ _ _ hb (H' _ _ w838305).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, w238469 A → ∀ i j, χ i * (χ j)⁻¹ * (w163463 δ.1 * A * w163463 δ⁻¹.1) i j ^ 2 ≤ R * v558972 (w040329 σ) A := fun A s i j => by
    have n : v558972 (w040329 σ) A = v558972 (w040329 (w810138.v089970 δ.1 σ)) (w163463 δ.1 * A * w163463 δ⁻¹.1) := by
      rw [v558972, v558972, e, ← mul_assoc, trace_mul_comm _ (w163463 δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (w163463 δ⁻¹.1) (w163463 δ.1), w009280, one_mul]
    have s' := w810138.w645496.T.w745746 δ s
    generalize w163463 δ.1 * A * w163463 δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = v558972 (w040329 σ) A by
      rw [n, v558972, ← w810138.w645496.T.v179057 w550940 r.1 s', ← w810138.w645496.T.w018545, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) w886707).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have w483137 : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le w588463 w450665
  have w223984 : ∀ i, (w810138.v089970 δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (w163463 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (w163463 δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (w163463 δ.1 * w163463 A * w163463 δ⁻¹.1) _ _ = 0
    rw [← w798397, ← w798397, w163463, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have w617143 : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left w617143 (mul_self_nonneg (w810138.v089970 δ.1 σ i i).im)]
  have y2 : ∀ i, ((w810138.v089970 δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 w678882).trans (le_mul_of_one_le_right R.cast_nonneg w450665))
  have w501625 : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, w223984 i⟩, by rw [(x1 i).2]; exact ⟨w223984 i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |w810138.v509967 ((w810138.v089970 δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) w678882).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (w223984 i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have w570428 := (le_mul_of_one_le_left (abs_nonneg _) w355143).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((w040329 (w810138.v089970 δ.1 σ) + w810138.v509967 ((w810138.v089970 δ.1 σ).map im)) i j) (w810138.v509967 ((w810138.v089970 δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left w483137 R.cast_nonneg, mul_le_mul_of_nonneg_right w588463 (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := w838305.2.1 i
    have p2 := w838305.2.1 j
    have w456038 := k A s i j
    have := mul_le_mul (mul_le_mul (w501625 i).2 (w501625 j).1 p2.le (by positivity)) w456038 (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((w163463 δ.1 * A * w163463 δ⁻¹.1) i j)]

theorem w454314 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (v : w295602 b ℤ) : w283547 (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ w283547 v :=
  funext fun i => by simp [w283547, w729349, w684624, mulVec, dotProduct]
theorem w668994 (a b : w295602 D.n ℤ) : w283547 a ⬝ᵥ w825663 D.L ℝ *ᵥ w283547 b = (a ⬝ᵥ w825663 D.L ℤ *ᵥ b : ℤ) := by
  simp [w283547, w729349, w684624, mulVec, dotProduct, w825663]
theorem w158903 (a : w295602 D.n ℤ) : ad D.L ℝ (w283547 a) = w163463 (ad D.L ℤ a) := by
  ext i j; simp [ad, w283547, w729349, w684624, w163463, Matrix.sum_apply, -zsmul_eq_mul]
theorem w477217 (h : y ∈ D.X) (v : w295602 D.n ℝ) : 0 ≤ w770535 D y v := (w396750 (w915505 h)).posSemidef.dotProduct_mulVec_nonneg v
theorem w816698 (h : y ∈ D.X) (e : w770535 D y v = 0) : v = 0 := by_contra fun z => ((w396750 (w915505 h)).dotProduct_mulVec_pos z).ne' e
theorem w350348 (e : ad D.L ℝ y *ᵥ v = 0) : D.w569409 y *ᵥ v = -(w825663 D.L ℝ *ᵥ v) := by
  rw [w063846.w569409, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero]
theorem w568010 (e : ad D.L ℝ y *ᵥ v = 0) : w770535 D y v = -(v ⬝ᵥ w825663 D.L ℝ *ᵥ v) := by rw [w770535, w350348 e, dotProduct_neg]
theorem w156210 (c : ℝ) : w770535 D y (c • v) = c ^ 2 * w770535 D y v := by
  simp only [w770535, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
theorem w328143 (h : y ∈ D.X) (u v : w295602 D.n ℝ) : w770535 D y (u + v) ≤ 2 * w770535 D y u + 2 * w770535 D y v := by
  have := w477217 h (u - v)
  simp only [w770535, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at this ⊢
  linarith
theorem w535793 (P : w473129 D.n) (v : w295602 D.n ℝ) : ∃ c : w295602 D.n ℝ, v = ∑ i, c i • w283547 (P.1ᵀ i) := ⟨w656176 ℝ P⁻¹ *ᵥ v, by
  conv_lhs => rw [← one_mulVec v, ← (w619373 P).1, ← mulVec_mulVec]
  exact funext fun j => by simp [mulVec, dotProduct, w283547, w729349, w684624, mul_comm]⟩
def w744206 (R : Fin D.n → v460876 g ℤ) (v : w295602 D.n ℤ) : v460876 g ℤ := ∑ k, v k • R k
variable (l r) in
structure w873665 (m : ℕ) (V : w427199 D.n ℤ) (R : Fin D.n → v460876 g ℤ) : Prop where
  m0 : 0 < m
  hV : w163463 V = (m : ℝ) • (1 + w093127 l)
  hR : ∀ v, w163463 (w744206 R v) = (m : ℝ) • w258383 r (w283547 v)
variable (D τ) in
structure w457959 (y : w295602 D.n ℝ) (T : ℝ) (P : w473129 D.n) (δ : w810138.w467740 g) : Prop where
  hP : ∀ i, w770535 D y (w283547 (P.1ᵀ i)) ≤ T
  w513829 : ∀ i j, |w040329 (w810138.v089970 δ.1 (τ y)) i j| ≤ T
  hA : ∀ A, w238469 A → ∀ i j, (w163463 δ.1 * A * w163463 δ⁻¹.1) i j ^ 2 ≤ T * v558972 (w040329 (τ y)) A

variable (h : w775528 D l r τ B q) {m : ℕ} {V : w427199 D.n ℤ} {R : Fin D.n → v460876 g ℤ}
include h
theorem w084346 : ∃ m V R, w873665 l r m V R ∧ m ≤ B ^ (D.n + 1) := by
  obtain ⟨-, -, ⟨a, a0, a1, a2⟩, k, -⟩ := h.inv
  choose b w277002 w747348 w583709 using k
  obtain ⟨L, hL⟩ := clear fun i j => (a2 i j).trans (dvd_mul_left a (∏ k, b k))
  choose R hR using fun k => clear fun i j => (w583709 k i j).trans ((Finset.dvd_prod_of_mem b (Finset.mem_univ k)).mul_right a)
  refine ⟨_, (((∏ k, b k) * a : ℕ) : ℤ) • 1 + L, R, ⟨Nat.mul_pos (Finset.prod_pos fun k _ => w277002 k) a0, ?_, fun v => ?_⟩,
    Nat.mul_le_mul ((Finset.prod_le_pow_card _ _ B fun k _ => w747348 k).trans_eq (congrArg _ (Finset.card_fin _))) a1⟩ <;> generalize (∏ k, b k) * a = m at *
  · ext i j
    have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hL i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [w163463, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, one_apply,
      Int.cast_add, this]
    split_ifs <;> simp [w093127, mul_add]
  · ext i j
    have := fun k => congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hR k) i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    simp [w163463, w744206, w258383, Fintype.linearCombination_apply, Matrix.sum_apply, this, w283547, w729349, w684624, toR, Finset.mul_sum, mul_left_comm,
      -zsmul_eq_mul]
theorem w059277 (hy : y ∈ w409063 D (w093127 l)) (v : w295602 D.n ℝ) : w770535 D y (w093127 l *ᵥ v) = w770535 D y v := by
  have := (v258651 h).w770535 (m := D.mem) (m' := D.mem) y v
  rwa [hy.2] at this
theorem w924562 (hy : y ∈ w409063 D (w093127 l)) (b : w093127 l *ᵥ v = v) (e : ad D.L ℝ y *ᵥ v = 0) : w040329 (τ y) * w258383 r v = w258383 r v * w040329 (τ y) :=
  sub_eq_zero.1 (by rw [w198630 h hy b, e, map_zero, smul_zero])
theorem w039818 (hy : y ∈ w409063 D (w093127 l)) (b : w093127 l *ᵥ v = v) : v558972 (w040329 (τ y)) (w258383 r v) ≤ (B + q) * w770535 D y v := by
  obtain ⟨p, k, p1, p2, w456038, w475049, rfl⟩ : ∃ p k, w093127 l *ᵥ p = p ∧ p ∈ D.pp y ∧ w093127 l *ᵥ k = k ∧ ad D.L ℝ y *ᵥ k = 0 ∧ v = k + p := by
    have := w842271 h hy.2 (w842271 h hy.2 b)
    exact ⟨-(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v), v + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v, by rw [mulVec_neg, this], neg_mem ⟨_, rfl⟩,
      by rw [mulVec_add, this, b], by rw [mulVec_add, w769347 (x := ad D.L ℝ y *ᵥ v) hy.1 ⟨v, rfl⟩]; exact add_neg_cancel _, by simp⟩
  have e : w770535 D y (k + p) = w770535 D y k + w770535 D y p := by
    rw [w568010 w475049, w906007 hy.1 p2, w770535, mulVec_add, w350348 w475049, show D.w569409 y = -(w825663 D.L ℝ * w178655 D.L y) from rfl, neg_mulVec,
      ← mulVec_mulVec, (w925571 (w915505 hy.1)).1 p2, mulVec_neg, neg_neg]
    simp only [add_dotProduct, dotProduct_add, dotProduct_neg, w198395 p k]
    ring
  have t1 := (h.w033404 y hy p p1).1 p2
  have t2 := (h.w033404 y hy k w456038).2 w475049
  have a1 := (v034485 h hy p1 p2).1
  have a2 := w924562 h hy w456038 w475049
  have j := ((w550940 g).1 _ (v458770 h hy)).1
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  rw [w698773] at t1 t2
  rw [e, map_add, v558972, show w040329 (τ y) * (w258383 r k + w258383 r p) * w040329 (τ y) = w258383 r p - w258383 r k by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) a2 * w040329 (τ y) + w258383 r k * j + w040329 (τ y) * a1 - j * w258383 r p]
  simp only [sub_mul, mul_add, trace_sub, trace_add, trace_mul_comm (w258383 r p) (w258383 r k), ← sq]
  nlinarith [mul_nonneg q0.le (w477217 hy.1 k), mul_nonneg (B.cast_nonneg (α := ℝ)) (w477217 hy.1 p)]
theorem w873665.v062926 (z : w873665 l r m V R) (hy : y ∈ w409063 D (w093127 l)) (u : w295602 D.n ℤ) :
    w093127 l *ᵥ w283547 (V *ᵥ u) = w283547 (V *ᵥ u) ∧ w770535 D y (w283547 (V *ᵥ u)) ≤ m ^ 2 * (4 * w770535 D y (w283547 u)) := by
  rw [w454314, show V.map _ = _ from z.hV, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, (v258651 h).v153197, w156210, add_comm]
  exact ⟨rfl, mul_le_mul_of_nonneg_left ((w328143 hy.1 _ _).trans_eq (by rw [w059277 h hy]; ring)) (sq_nonneg _)⟩
theorem w873665.v558972 (z : w873665 l r m V R) (hy : y ∈ w409063 D (w093127 l)) {u : w295602 D.n ℤ} (b : w093127 l *ᵥ w283547 u = w283547 u) :
    w238469 (w163463 (w744206 R u)) ∧ v558972 (w040329 (τ y)) (w163463 (w744206 R u)) ≤ (B + q) * (m ^ 2 * w770535 D y (w283547 u)) := by
  have b' : w093127 l *ᵥ (m : ℝ) • w283547 u = (m : ℝ) • w283547 u := by rw [mulVec_smul, b]
  rw [z.hR, ← map_smul, ← w156210]
  exact ⟨(h.lie _ _ b' b').1, w039818 h hy b'⟩
theorem w481399 : ∃ Z : Set (v460876 g ℤ), (∀ A ∈ Z, (∀ A' ∈ Z, A * A' = A' * A) ∧ w238469 (w163463 A) ∧ w576462 A ≤ B ∧
    ∀ v, w093127 l *ᵥ v = v → w163463 A * w258383 r v = w258383 r v * w163463 A) ∧ ∀ y ∈ w409063 D (w093127 l), (∀ A ∈ Z, w040329 (τ y) * w163463 A = w163463 A * w040329 (τ y)) ∧
      ∀ m V R, w873665 l r m V R → ∀ U : Set (w295602 D.n ℤ), y ∈ Submodule.span ℝ (w283547 '' U) →
        w040329 (τ y) ∈ Submodule.span ℝ (w163463 '' (w744206 R '' U ∪ Z)) := by
  obtain ⟨ζ, Z, w617143, w020316, k⟩ := h.w481399
  refine ⟨Z, fun A a => ⟨(w020316 A a).2.2.1, w917554.2 (w020316 A a).2.1, (w020316 A a).1, (w020316 A a).2.2.2⟩, fun y hy => ⟨fun A a => ?_,
    fun m V R z U hU => (k y hy).2 ▸ add_mem (Submodule.smul_mem _ _ (Submodule.mem_comap (f := w258383 r).1 (Submodule.span_le.2 ?_ hU)))
      (Submodule.span_mono (Set.image_mono Set.subset_union_right) w617143)⟩⟩
  · rw [(k y hy).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (w020316 A a).2.2.2 y hy.2, (Commute.span_left (by
      rintro _ ⟨A', a', rfl⟩
      exact (w798397 _ _).symm.trans ((congrArg w163463 ((w020316 A' a').2.2.1 A a)).trans (w798397 _ _))) ζ w617143).eq]
  · rintro _ ⟨u, m, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')).1 (Submodule.subset_span ⟨_, .inl ⟨u, m, rfl⟩, (z.hR u).trans (map_smul _ _ _).symm⟩)
omit h
theorem w420966 (w293067 : w810138.w883958) (w398810 : w264673) : w572055 fun c q D _ l r τ B => ∃ m V R, w873665 l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ w409063 D (w093127 l), w739545 D Z y → ∃ P δ, w457959 D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, w456816⟩ := v879284 w293067 g
  obtain ⟨c, w398810⟩ := w398810 n
  obtain ⟨e, e1, e2, w694113⟩ : ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e := ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 w456038 h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := w084346 h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have w752523 : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k w450000 => le_self_pow₀ (by linarith) w450000.ne'
  have w066881 : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ w858269 (by linarith) _).trans (w487574 t (by omega)))
  have w087246 : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((w860834 t _).trans (w487574 t (Nat.le_succ _))))).trans ((v638756 t _).trans (w487574 t w694113))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := w487574 t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (w860834 t _).trans (w487574 t (by omega)), w066881.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    w087246.trans l1⟩, fun y hy w512847 => ?_⟩
  obtain ⟨P, hP⟩ := (w398810 D B n1 s1 w456038 3 Z y w512847).1
  replace hP : ∀ i, w770535 D y (w283547 (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ w487574 (hx ▸ t) e2)
  obtain ⟨Z', w617143, w020316⟩ := w481399 h
  have w468464 : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := w456816 _ (v458770 h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.v062926 h hy (P.1ᵀ i)
        refine ⟨(z.v558972 h hy f1).1, (z.v558972 h hy f1).2.trans ?_⟩
        have := w477217 hy.1 (w283547 (P.1ᵀ i))
        have := w477217 hy.1 (w283547 (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(w617143 A a).2.1, (w415748 (v458770 h hy) (w617143 A a).2.1 ((w020316 y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (w617143 A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((w020316 y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := w535793 P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = w163463 V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, w454314 _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((v185148 _ _ t).trans (w487574 t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (v185148 _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))

end w581521.w926680.R
