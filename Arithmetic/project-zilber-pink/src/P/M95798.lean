import P.M77903
import P.M77392
import P.M06671
import P.M96144

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w265173
open w581521 w581521.w063846 w581521.w399875.w497977 Matrix Complex Filter Topology Metric Asymptotics
open w399838.K (Sc w219439 o097893 w407511 w294069 w102175)
open w581521.L (w656176 w954675)
open w581521.N (v298013)
open w810138.w468798 (v017302 w946119)
variable {n : ℕ}

theorem v989340 {γ : w427199 n ℤ} (h : w217210 3 γ 1) (k : ℕ) : ∃ W : w427199 n ℤ, W.det ≠ 0 ∧ γ ^ 3 ^ k - 1 = (3 : ℤ) ^ k • (W * (γ - 1)) := by
  choose A hA using h
  have e : γ - 1 = (3 : ℤ) • Matrix.of A := Matrix.ext hA
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨W, w, f⟩ := ih
    obtain ⟨c, hc⟩ : ∃ c, c = (3 : ℤ) ^ k • (W * Matrix.of A) := ⟨_, rfl⟩
    have f' : γ ^ 3 ^ k = 1 + (3 : ℤ) • c := by rw [← sub_eq_iff_eq_add', f, e, hc, mul_smul_comm, smul_comm]
    refine ⟨(1 + (3 : ℤ) • (c + c * c)) * W, ?_, ?_⟩
    · rw [det_mul, det_one_add_smul]
      exact mul_ne_zero (by omega) w
    · rw [pow_succ 3 k, pow_mul, pow_succ' (3 : ℤ) k, mul_smul, mul_assoc, ← mul_smul_comm ((3 : ℤ) ^ k), ← f, f']
      simp only [pow_succ, pow_zero, one_mul, add_sub_cancel_left, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, mul_one,
        mul_assoc]
      module
theorem w215329 {γ M : w427199 n ℤ} (h : w217210 3 γ 1) {k : ℕ} (e : (γ ^ 3 ^ k - 1) * M = 0) : (γ - 1) * M = 0 := by
  obtain ⟨W, w, f⟩ := v989340 h k
  rw [f, smul_mul_assoc, mul_assoc] at e
  have := congrArg (W.adjugate * ·) ((smul_eq_zero.1 e).resolve_left (by positivity))
  beta_reduce at this
  rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, mul_zero] at this
  exact (smul_eq_zero.1 this).resolve_left w
def w333723 (f : ℕ → w427199 n ℤ) : Prop := ∀ i j, (fun k => (f k i j : ℝ)) =O[atTop] fun k => (9 : ℝ) ^ k
theorem w333723.v121055 {f g : ℕ → w427199 n ℤ} (h : w333723 f) (h' : w333723 g) : w333723 fun k => f k - g k := fun i j =>
  ((h i j).sub (h' i j)).congr_left fun _ => (Int.cast_sub _ _).symm
theorem w778835 {P : w427199 n ℤ → Prop} (q : ∀ a, P a → w217210 3 a 1 ∧ w333723 fun k => a ^ 3 ^ k) (o : P 1) (m : ∀ {a b}, P a → P b → P (a * b))
    {a b c : w427199 n ℤ} (ha : P a) (hb : P b) (hc : P c) (w085426 : Commute a b) (ac : Commute a c) (w910061 : Commute b c) :
    (c - 1) * ((b - 1) * (a - 1)) = 0 := by
  have h := (((q _ (m (m ha hb) hc)).2.v121055 (q _ (m ha hb)).2).v121055 ((q _ (m ha hc)).2.v121055 (q _ ha).2)).v121055
    (((q _ (m hb hc)).2.v121055 (q _ hb).2).v121055 ((q _ hc).2.v121055 (q _ o).2))
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => ((h i j).trans_isLittleO
    (isLittleO_pow_pow_of_lt_left (r₂ := 27) (by norm_num) (by norm_num))).bound one_half_pos).exists
  have e0 : (a * b * c) ^ 3 ^ k - (a * b) ^ 3 ^ k - ((a * c) ^ 3 ^ k - a ^ 3 ^ k) - ((b * c) ^ 3 ^ k - b ^ 3 ^ k - (c ^ 3 ^ k - 1 ^ 3 ^ k)) =
      (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) := by
    rw [(ac.mul_left w910061).mul_pow, w085426.mul_pow, ac.mul_pow, w910061.mul_pow, one_pow]
    simp only [mul_sub, sub_mul, one_mul, mul_one, mul_assoc]
    abel
  obtain ⟨E, e1⟩ : ∃ E, (a ^ 3 ^ k - 1) * ((b ^ 3 ^ k - 1) * (c ^ 3 ^ k - 1)) = (27 : ℤ) ^ k • E := by
    obtain ⟨_, -, f1⟩ := v989340 (q _ ha).1 k
    obtain ⟨_, -, f2⟩ := v989340 (q _ hb).1 k
    obtain ⟨_, -, w207706⟩ := v989340 (q _ hc).1 k
    rw [f1, f2, w207706, smul_mul_smul_comm, smul_mul_smul_comm, ← mul_pow, ← mul_pow]
    exact ⟨_, rfl⟩
  obtain rfl : E = 0 := Matrix.ext fun i j => by_contra fun z => by
    have l := hk i j
    have p : (0 : ℝ) < 27 ^ k := by positivity
    have u : (1 : ℝ) ≤ |(E i j : ℝ)| := by exact_mod_cast Int.one_le_abs z
    beta_reduce at l
    rw [e0, e1, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, norm_mul, Real.norm_of_nonneg p.le,
      Real.norm_eq_abs] at l
    nlinarith
  have cm : ∀ {x y : w427199 n ℤ}, Commute x y → Commute (x - 1) (y ^ 3 ^ k - 1) := fun h =>
    ((h.pow_right _).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have e2 := w215329 (q _ ha).1 (e1.trans (smul_zero _))
  rw [(cm w085426).left_comm] at e2
  have w694113 := w215329 (q _ hb).1 e2
  rw [(cm ac).eq, (cm w910061).left_comm] at w694113
  exact w215329 (q _ hc).1 w694113

theorem w553964 {L : w148367 n} {y : w295602 n ℝ} (h : y ∈ w715738 L) {U : w427199 n ℚ} (a : w954675 L (1 + U)) (z : U * (U * U) = 0) :
    ∃ N, U - (2 : ℚ)⁻¹ • (U * U) = ad L ℚ N := w581521.L.w492796 h fun x => by
  have st : ∀ s t : ℚ, w954675 L (1 + s • U + t • (U * U)) → w954675 L (1 + (s + 1) • U + (t + s) • (U * U)) := fun s t b => by
    convert a.mul b using 1
    simp only [mul_add, add_mul, mul_smul_comm, one_mul, mul_one, z]
    module
  have h1 : w954675 L (1 + (1 : ℚ) • U + (0 : ℚ) • (U * U)) := by rwa [one_smul, zero_smul, add_zero]
  have e1 := h1 x
  have e2 := st _ _ h1 x
  have w694113 := st _ _ (st _ _ h1) x
  have w033666 := st _ _ (st _ _ (st _ _ h1)) x
  generalize U * U = W at e1 e2 w694113 w033666 ⊢
  simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, w581521.L.w512220, w581521.L.w550753, w581521.L.w758509, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at e1 e2 w694113 w033666 ⊢
  linear_combination (norm := module) (-4 : ℚ) • e1 + (3 : ℚ) • e2 - (4 / 3 : ℚ) • w694113 + (1 / 4 : ℚ) • w033666

variable {D : w063846}
theorem w870350 (w303567 : w946119) {β : ℂ → w295602 D.n ℝ} (m : Set.MapsTo β v017302 D.X) (a : DifferentiableOn ℂ (fun u => D.co D.y₀ (β u)) v017302) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ v017302, ‖β u + D.y₀‖ ≤ C * w810138.w468798.w927159 u := by
  obtain ⟨b, hb⟩ : ∃ b : ℂ → w295602 D.n ℝ, ∀ u, b u = fun i => (D.co D.y₀ (β u) i).re := ⟨_, fun _ => rfl⟩
  have h : ∀ u ∈ v017302, b u ∈ L.w283160 D.L D.y₀ ∧ (1 - ad D.L ℝ (b u)) *ᵥ (β u + D.y₀) = (2 : ℝ) • D.y₀ := fun u hu => by
    obtain ⟨c, hc, e⟩ := (L.w062206 D.mem).1.subset (m hu)
    have : b u = c := by rw [hb, ← e, L.w258724 D.mem hc]; exact L.w497102 _ _
    rw [this, mulVec_add, (L.w392670 hc).1 e.symm, ← add_mulVec, add_add_sub_cancel, add_mulVec, one_mulVec, two_smul]
    exact ⟨hc, rfl⟩
  obtain ⟨s, s0, hs⟩ := v783488.w309628.w201113 (h I (by simp : 0 < I.im)).1.2
  refine ⟨2 * (D.n * ‖L.w814766 D.L D.y₀ *ᵥ D.y₀‖) / s, by positivity, fun u hu => ?_⟩
  have u0 : 0 < u.im := hu
  have w450000 : 0 < w810138.w468798.w927159 u := div_pos (pow_pos (norm_pos_iff.2 fun e => by
    have := congrArg im e
    rw [add_im, I_im, zero_im] at this
    linarith) 2) u0
  have e := (h u hu).2
  generalize β u + D.y₀ = v at e ⊢
  by_cases z : v = 0
  · rw [z, norm_zero]; positivity
  have im : ∀ w, (I * (((v ⬝ᵥ L.w814766 D.L D.y₀ *ᵥ v : ℝ) : ℂ) + ∑ i, (((v ᵥ* (L.w814766 D.L D.y₀ * ad D.L ℝ v)) i : ℝ) : ℂ) * D.co D.y₀ (β w) i)).im =
      v ⬝ᵥ (L.w814766 D.L D.y₀ * (1 - ad D.L ℝ (b w))) *ᵥ v := fun w => by
    rw [mul_sub, mul_one, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, L.w605519, mulVec_neg, dotProduct_neg, sub_neg_eq_add,
      mulVec_mulVec, dotProduct_mulVec v (_ * _), hb, I_mul_im, add_re, ofReal_re, re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => re_ofReal_mul _ _)
  have k := (w303567 _ (((DifferentiableOn.fun_sum fun i _ => (differentiableOn_pi.1 a i).const_mul _).const_add _).const_mul I)
    (fun w hw => ((h w hw).1.2.dotProduct_mulVec_pos z).trans_eq (im w).symm) u hu).1
  rw [im, im, div_le_iff₀ w450000, ← mulVec_mulVec v _ (1 - ad D.L ℝ (b u)), e, mulVec_smul, dotProduct_smul, smul_eq_mul] at k
  have d := (le_abs_self _).trans (w547074 (norm_le_pi_norm v) (norm_le_pi_norm (L.w814766 D.L D.y₀ *ᵥ D.y₀)))
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 z)
  nlinarith [(hs v).trans k, mul_le_mul_of_nonneg_right d w450000.le]

section
variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {s : Sc} {i j : ℕ} {x x' : K} {P P' : w427199 n K}
def w053045 (s : Sc) (j : ℕ) (x : K) : Prop := |x| ≤ (s.v836415 j : K)
def w139207 (s : Sc) (j : ℕ) (P : w427199 n K) : Prop := ∀ p q, w053045 s j (P p q)
theorem w053045.v376620 (m : ℕ) [w219439 s m i] (h : |x| ≤ m) (l : i ≤ j := by first | decide | omega) : w053045 s j x := h.trans (Nat.cast_le.2 (o097893 s m j l))
theorem w053045.up (h : w053045 s i x) (l : i ≤ j := by omega) : w053045 s j x := .v376620 (s.v836415 i) h l
theorem w139207.up (h : w139207 s i P) (l : i ≤ j := by omega) : w139207 s j P := fun p q => (h p q).up l
theorem w053045.mul (h : w053045 s j x) (h' : w053045 s j x') : w053045 s (j + 1) (x * x') := .v376620 (s.v836415 j * s.v836415 j) (by
  rw [abs_mul, Nat.cast_mul]; exact mul_le_mul h h' (abs_nonneg _) (Nat.cast_nonneg _))
theorem w053045.add (h : w053045 s j x) (h' : w053045 s j x') : w053045 s (j + 1) (x + x') := .v376620 (s.v836415 j + s.v836415 j) (by
  rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add h h'))
theorem w053045.v480196 (h : w053045 s j x) : w053045 s j (-x) := (abs_neg x).trans_le h
theorem w053045.v121055 (h : w053045 s j x) (h' : w053045 s j x') : w053045 s (j + 1) (x - x') := sub_eq_add_neg x x' ▸ h.add h'.v480196
theorem w053045.v508012 {z : ℤ} (h : w053045 s j z) : w053045 s j (z : K) := by unfold w053045 at *; exact_mod_cast h
theorem w139207.v122109 : w139207 s j (1 : w427199 n K) := fun p q => .v376620 1 (by rw [one_apply]; split_ifs <;> simp)
theorem w053045.v651521 {R : ℕ} {b : w524132 R} (h : w053045 (w407511 b) j x) (l : j ≤ 9999 := by omega) : |x| ≤ A 1 R := le_trans h (Nat.cast_le.2 (w102175 b j l))
variable [w219439 s n 0]
theorem w053045.v078602 {f : Fin n → K} (h : ∀ k, w053045 s j (f k)) : w053045 s (j + 1) (∑ k, f k) := .v376620 (n * s.v836415 j)
  ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h k).trans_eq (by simp)))
theorem w053045.v580090 {u v : Fin n → K} (h : ∀ k, w053045 s j (u k)) (h' : ∀ k, w053045 s j (v k)) : w053045 s (j + 2) (u ⬝ᵥ v) := .v078602 fun k => (h k).mul (h' k)
theorem w139207.mul (h : w139207 s j P) (h' : w139207 s j P') : w139207 s (j + 2) (P * P') := fun p q => w053045.v580090 (h p) fun k => h' k q
theorem w139207.det (h : w139207 s j P) : w053045 s (j + 2) P.det := .v376620 (n.factorial * s.v836415 j ^ n)
  ((Matrix.det_le (abv := AbsoluteValue.abs) h).trans_eq (by simp))
theorem w139207.v179057 (h : w139207 s j P) : w139207 s (j + 2) P.adjugate := fun p q => adjugate_apply P p q ▸ w139207.det fun k l => by
  rw [updateRow_apply]
  split_ifs
  exacts [.v376620 1 (by rw [Pi.single_apply]; split_ifs <;> simp), h k l]
end
theorem w722376 {P : w427199 n ℝ} (h : P.PosDef) (x : w295602 n ℝ) (i : Fin n) : x i ^ 2 ≤ P⁻¹ i i * (x ⬝ᵥ P *ᵥ x) := by
  have e : P *ᵥ P⁻¹ *ᵥ Pi.single i 1 = Pi.single i 1 := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have e' : (P⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ P *ᵥ x = x i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Pᵀ = P from h.1, e, single_one_dotProduct]
  rw [show P⁻¹ i i = (P⁻¹ *ᵥ Pi.single i 1) i by rw [mulVec_single_one]; rfl]
  generalize P⁻¹ *ᵥ Pi.single i 1 = u at e e'
  have := discrim_le_zero (a := u i) (b := 2 * x i) (c := x ⬝ᵥ P *ᵥ x) fun t => by
    have := h.posSemidef.dotProduct_mulVec_nonneg (x + t • u)
    simp only [star_trivial, mulVec_add, mulVec_smul, e, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, e',
      dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at this
    linarith
  rw [discrim] at this
  linarith
theorem w451517 : (w825663 D.L ℤ).det ≠ 0 := Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.w084195 (R := ℝ) D.mem))
section
variable {s : Sc} [w219439 s D.n 0] (hc : ∀ i, w139207 s 0 (D.L.c i)) {y y' : w295602 D.n ℝ}
include hc
theorem w776711 : w139207 s 3 (w825663 D.L ℤ) := fun p q => w053045.v078602 fun k => (hc p).mul (hc q) k k
theorem w353001 (m : y ∈ w715738 D.L) (q : ‖y‖ ≤ s.v836415 0) : w139207 s 8 (D.w569409 y) ∧ w139207 s 8 (D.w569409 y)⁻¹ := by
  have w595371 : w139207 s 3 (w825663 D.L ℝ) := fun p q => (w776711 hc p q).v508012
  have d : w053045 s 5 (w825663 D.L ℝ).det⁻¹ := .v376620 1 (by
    rw [abs_inv, Nat.cast_one, ← show ((w825663 D.L ℤ).det : ℝ) = (w825663 D.L ℝ).det from Int.cast_det _]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs w451517))
  have w492569 : w139207 s 6 (w825663 D.L ℝ)⁻¹ := fun p q => by rw [Matrix.inv_def, Ring.inverse_eq_inv]; exact d.mul (w595371.v179057 p q)
  have a : w139207 s 2 (ad D.L ℝ y) := fun p r => by
    rw [ad, Matrix.sum_apply]; exact w053045.v078602 fun k => w053045.mul ((norm_le_pi_norm y k).trans q) (hc k p r).v508012
  have t : w139207 s 6 (L.w178655 D.L y) := fun p q => by
    rw [L.w178655, sq]; exact (w139207.v122109 p q).add ((w053045.v376620 (x := (2 : ℝ)) 2 (by norm_num)).mul (a.mul a p q))
  have e : (D.w569409 y)⁻¹ = -(L.w178655 D.L y * (w825663 D.L ℝ)⁻¹) := inv_eq_right_inv (by
    change -(w825663 D.L ℝ * L.w178655 D.L y) * _ = 1
    rw [neg_mul_neg, mul_assoc, ← mul_assoc (L.w178655 D.L y), L.w310680 m.1, one_mul, mul_nonsing_inv _ (L.w084195 D.mem).isUnit])
  exact ⟨fun p q => (w595371.up.mul t p q).v480196, e ▸ fun p q => (t.mul w492569 p q).v480196⟩
theorem v115716 (m : y ∈ D.X) (m' : y' ∈ D.X) (q : ‖y‖ ≤ s.v836415 0) {κ : ℝ} (k : 1 ≤ κ) (e : H.Eqv D κ y y') : ‖y'‖ ≤ s.v836415 12 * κ ∧
    ∀ a, v298013 D a → a *ᵥ y = y' → ∀ p r, |a p r| ≤ s.v836415 12 * κ ∧ |a⁻¹ p r| ≤ s.v836415 12 * κ := by
  obtain ⟨w630743, w367541⟩ := w353001 hc (L.w915505 m) q
  have w702372 : (0 : ℝ) ≤ s.v836415 12 := Nat.cast_nonneg _
  have lo : ∀ x w, x ⬝ᵥ D.w569409 y *ᵥ x ≤ κ * w → w053045 s 12 w → ∀ i, |x i| ≤ s.v836415 12 * κ := fun x w h b i =>
    abs_le_of_sq_le_sq ((w722376 (v592540 m) x i).trans ((mul_le_mul ((le_abs_self _).trans ((w367541 i i).up (j := 12))) (h.trans (mul_le_mul
      (le_self_pow₀ k two_ne_zero) ((le_abs_self _).trans b) (nonneg_of_mul_nonneg_right ((w374192 m x).trans h) (by linarith))
        (by positivity))) (w374192 m x) w702372).trans_eq (by ring))) (by positivity)
  have qq : ∀ y ∈ D.X, y ⬝ᵥ D.w569409 y *ᵥ y = D.y₀ ⬝ᵥ D.w569409 D.y₀ *ᵥ D.y₀ := fun y m => by
    obtain ⟨b, hb, rfl⟩ := v159054 m
    rw [w366369 hb.1, (v392018 hb.1 _).1]
  have hy : ∀ k, w053045 s 0 (y k) := fun k => (norm_le_pi_norm y k).trans q
  have w221971 : ∀ r, w053045 s 12 (Pi.single r 1 ⬝ᵥ D.w569409 y *ᵥ Pi.single r 1) := fun r => by
    rw [mulVec_single_one, single_one_dotProduct]; exact (w630743 r r).up
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 (lo y' _ (e y').2 ?_), fun a h f p r => ⟨?_, ?_⟩⟩
  · rw [qq y' m', ← qq y m]
    exact w053045.v580090 (fun k => (hy k).up) fun k => w053045.v580090 (w630743 k) fun k => (hy k).up
  · have := lo (a *ᵥ Pi.single r 1) _ (e _).2 (by rw [← f, w366369 h, (v392018 h _).1]; exact w221971 r) p
    rwa [mulVec_single_one] at this
  · have := lo (a⁻¹ *ᵥ Pi.single r 1) _ (by rw [← w366369 h, f]; exact (e _).1) (w221971 r) p
    rwa [mulVec_single_one] at this
end

variable {M R a : ℕ} {y : V a → w295602 D.n ℝ} {T : Fin a → w473129 D.n} {z : V a}
theorem w942977 (g : w207321 D R) (p : w949109 M y T) {t : ℝ} (hz : z ∈ w229600 (3 / 4) a) (l : 4 * ‖z‖ ^ 2 ≤ t) :
    H.Eqv D ((8 * (t + 1)) ^ R) (y fun _ => t * I) (y z) := by
  have t0 : 0 ≤ t := le_trans (by positivity) l
  have t1 : 0 < t + 7 / 8 := by positivity
  have mt : Set.MapsTo (fun u : ℂ => (fun _ => t * I : V a) + u • (z - fun _ => t * I)) (ball 0 ((t + 1) / (t + 7 / 8))) (w229600 1 a) :=
    fun u hu j => by
      have h1 : ‖z j - t * I‖ ≤ t + 7 / 8 := abs_le_of_sq_le_sq' (by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2
        have h2 := hz j
        rw [Complex.sq_norm, normSq_apply] at this ⊢
        simp only [sub_re, sub_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, sub_zero]
        nlinarith) t1.le |>.2
      have h2 := (abs_le.1 ((abs_im_le_norm (u * (z j - t * I))).trans ((norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg u))))).1
      rw [mem_ball_zero_iff, lt_div_iff₀ t1] at hu
      change -1 < ((t : ℂ) * I + u * (z j - t * I)).im
      rw [add_im, mul_I_im, ofReal_re]
      linarith
  have := g.w480093 _ 0 _ (p.2.1.comp mt) (p.2.2.1.comp (fun u _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const)) mt) 1 (by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ t1]; linarith)
  simp only [Function.comp_apply, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, norm_one] at this
  rwa [div_sub_one t1.ne', div_div_div_cancel_right₀ t1.ne', show (t + 1) / (t + 1 - (t + 7 / 8)) = 8 * (t + 1) by ring] at this
theorem v042171 : w229600 (3 / 4) a ⊆ w229600 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem v138830 : (0 : V a) ∈ w229600 (3 / 4) a := fun _ => (by norm_num : -(3 / 4 : ℝ) < 0)
theorem w944639 (g : w207321 D R) (p : w949109 M y T) (hz : z ∈ w229600 (3 / 4) a) : H.Eqv D (32 ^ (2 * R) * (1 + ‖z‖) ^ (4 * R)) (y 0) (y z) := by
  have := norm_nonneg z
  refine w318824 (p.2.1 (v042171 v138830)) (p.2.1 (v042171 hz)) ?_ (w149456 (by positivity) (by positivity)
    (w203570 (w942977 g p v138830 (by rw [norm_zero]; nlinarith))) (w942977 g p hz le_rfl))
  rw [← pow_add, ← two_mul R, show 4 * R = 2 * (2 * R) by ring, pow_mul (1 + ‖z‖), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem w914363 (p : w949109 M y T) {γ : w473129 D.n} (l : γ ∈ D.w499190 3) {m : V a} (r : ∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re)
    (e : ∀ z ∈ w229600 1 a, y (z + m) = v089970 γ (y z)) : w333723 fun k => γ.1 ^ 3 ^ k := fun i j => by
  have mt : Set.MapsTo (fun u : ℂ => u • m) v017302 (w229600 1 a) := fun u hu j => by
    change -1 < (u * m j).im
    rw [mul_im, (r j).1, mul_zero, zero_add]
    exact neg_one_lt_zero.trans_le (mul_nonneg (le_of_lt hu) (r j).2)
  obtain ⟨C, C0, h⟩ := w870350 w810138.w468798.w292196 (β := fun u => y (u • m)) (p.2.1.comp mt) (p.2.2.1.differentiableOn.comp (by fun_prop) mt)
  obtain ⟨K, K0, hK⟩ := w536605 D
  have hc : ∀ k : ℕ, I + k ∈ v017302 := fun k => (by simp : 0 < (I + k).im)
  have f : ∀ k : ℕ, w656176 ℝ (γ ^ k) *ᵥ y ((I + (0 : ℕ)) • m) = y ((I + k) • m) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact v834731 _
    | succ k ih => rw [Nat.cast_succ k, ← add_assoc, add_smul _ (1 : ℂ), one_smul, e ((I + k) • m) (mt (hc k)), ← ih, pow_succ']; exact w963817 _ _ _
  refine .of_bound (K * ((1 + ‖D.y₀‖ + C * 9) * (1 + ‖y ((I + (0 : ℕ)) • m)‖))) (.of_forall fun k => ?_)
  have h1 := hK _ (w938819 (pow_mem l (3 ^ k))).1 (y ((I + (0 : ℕ)) • m)) (p.2.1 (mt (hc 0))) i j
  have w456038 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have w475049 : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
  have h2 : w810138.w468798.w927159 (I + (3 ^ k : ℕ)) ≤ 9 * 9 ^ k := by
    have : ‖I + ((3 ^ k : ℕ) : ℂ) + I‖ ≤ _ := norm_add₃_le
    rw [norm_I, norm_natCast, show ((3 ^ k : ℕ) : ℝ) = 3 ^ k by simp] at this
    rw [w810138.w468798.w927159, add_im, I_im, natCast_im, add_zero, div_one, show (9 : ℝ) ^ k = 3 ^ k * 3 ^ k by rw [← mul_pow]; norm_num]
    exact (pow_le_pow_left₀ (norm_nonneg _) (this.trans (by linarith : _ ≤ (3 : ℝ) * 3 ^ k)) 2).trans_eq (by ring)
  have h3 : ‖y ((I + (3 ^ k : ℕ)) • m)‖ ≤ C * (9 * 9 ^ k) + ‖D.y₀‖ :=
    (norm_le_add_norm_add _ D.y₀).trans (add_le_add ((h _ (hc (3 ^ k))).trans (mul_le_mul_of_nonneg_left h2 C0)) le_rfl)
  rw [f] at h1
  rw [Real.norm_of_nonneg (zero_le_one.trans w475049), mul_assoc, mul_right_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
    nlinarith [mul_le_mul_of_nonneg_left w475049 (norm_nonneg D.y₀)]) (by positivity)) K0)

theorem v458770 (j l : Fin a) : ((Pi.single j 1 : V a) l).im = 0 ∧ 0 ≤ ((Pi.single j 1 : V a) l).re := by
  rw [Pi.single_apply]; split_ifs <;> simp
theorem w991243 (p : w949109 M y T) (w823203 : ∀ j, T j ∈ D.w499190 3) (i j k : Fin a) : ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0 := by
  have w485854 := fun j => (⟨T j, w823203 j, rfl, _, v458770 j, (p.2.2.2 j).2.2⟩ : ∃ γ ∈ D.w499190 3, γ.1 = (T j).1 ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ w229600 1 a, y (z + m) = v089970 γ (y z))
  have cm : ∀ i j, Commute (T i).1 (T j).1 := fun i j => ((p.2.2.2 i).2.1 j).units_val
  refine w778835 (P := fun A => ∃ γ ∈ D.w499190 3, γ.1 = A ∧ ∃ m : V a,
    (∀ j, (m j).im = 0 ∧ 0 ≤ (m j).re) ∧ ∀ z ∈ w229600 1 a, y (z + m) = v089970 γ (y z)) ?_
    ⟨1, one_mem _, rfl, 0, fun _ => ⟨rfl, le_rfl⟩, fun z _ => by rw [add_zero, v834731]⟩ ?_ (w485854 i) (w485854 j) (w485854 k) (cm i j) (cm i k) (cm j k)
  · rintro _ ⟨γ, l, rfl, m, r, e⟩
    exact ⟨(((L.w229411 D 3).1 γ).1 l).2, w914363 p l r e⟩
  · rintro _ _ ⟨γ, l, rfl, m, r, e⟩ ⟨γ', l', rfl, m', r', e'⟩
    refine ⟨γ * γ', mul_mem l l', rfl, m' + m, fun j => ⟨by rw [Pi.add_apply, add_im, (r j).1, (r' j).1, add_zero],
      add_nonneg (r' j).2 (r j).2⟩, fun z h => ?_⟩
    rw [← add_assoc, e (z + m') fun j => by rw [Pi.add_apply, add_im, (r' j).1, add_zero]; exact h j, e' z h, w963817]
theorem v784864 (b : w524132 R) [w219439 (w407511 b) D.n 0] (hc : ∀ i, w139207 (w407511 b) 0 (D.L.c i)) (w604354 : a ≤ R) (w109143 : ∀ j, w323984 D.L D.y₀ (T j))
    (cm : ∀ i j, Commute (T i).1 (T j).1) (w067630 : ∀ j, w139207 (w407511 b) 13 (T j).1)
    (h : ∀ i j k, ((T k).1 - 1) * (((T j).1 - 1) * ((T i).1 - 1)) = 0) :
    ∃ N, w146726 (A 1 R) N ∧ ∀ j, w964983.v930430 D (T j) = D.e2 (v337716 (w729349 (N j))) := by
  obtain ⟨U, hU⟩ : ∃ U : Fin a → w427199 D.n ℚ, ∀ j, (Int.castRingHom ℚ).mapMatrix ((T j).1 - 1) = U j := ⟨_, fun _ => rfl⟩
  have w145165 : ∀ i j k, U k * (U j * U i) = 0 := fun i j k => by rw [← hU, ← hU, ← hU, ← map_mul, ← map_mul, h, map_zero]
  clear h
  have e1 : ∀ j, 1 + U j = w656176 ℚ (T j) := fun j => by rw [← hU, map_sub, map_one, add_sub_cancel]; rfl
  choose N hN using fun j => w553964 D.mem (U := U j) (by rw [e1]; exact L.w787498 (w109143 j)) (w145165 j j j)
  refine ⟨N, ⟨w604354.trans (w294069 b R), fun j i => ?_, fun i j k => ⟨L.w128633 D.mem ?_, ?_⟩⟩, fun j => ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = (T j).1 - 1 := ⟨_, rfl⟩
    have bu : w139207 (w407511 b) 14 u := by rw [hu]; exact fun i k => (w067630 j i k).v121055 (w139207.v122109 i k)
    have w202979 : w139207 (w407511 b) 17 (u + u - u * u) := fun i k => ((bu i k).add (bu i k)).up.v121055 (bu.mul bu i k)
    have f1 : w825663 D.L ℚ *ᵥ (N j + N j) = Int.castRingHom ℚ ∘ fun i => (D.L.c i * (u + u - u * u)).trace := funext fun i => by
      rw [← single_one_dotProduct i (w825663 D.L ℚ *ᵥ (N j + N j)), L.w891079, show ad D.L ℚ (Pi.single i 1) =
        (Int.castRingHom ℚ).mapMatrix (D.L.c i) by simp [ad, Pi.single_apply], show ad D.L ℚ (N j + N j) =
          (Int.castRingHom ℚ).mapMatrix (u + u - u * u) by rw [L.w512220, ← hN, map_sub, map_add, map_mul, hu, hU]; module, ← map_mul]
      exact (Int.cast_sum Finset.univ fun k => (D.L.c i * (u + u - u * u)) k k).symm
    have f2 : (w825663 D.L ℤ).adjugate.map (Int.castRingHom ℚ) * w825663 D.L ℚ = ((w825663 D.L ℤ).det : ℚ) • (1 : w427199 D.n ℚ) := by
      rw [show (w825663 D.L ℤ).adjugate.map (Int.castRingHom ℚ) = (w825663 D.L ℚ).adjugate from (Int.castRingHom ℚ).map_adjugate (w825663 D.L ℤ),
        adjugate_mul, show ((w825663 D.L ℤ).det : ℚ) = (w825663 D.L ℚ).det from Int.cast_det _]
    have w207706 := (Int.castRingHom ℚ).map_mulVec (w825663 D.L ℤ).adjugate (fun i => (D.L.c i * (u + u - u * u)).trace) i
    rw [← f1, mulVec_mulVec, f2, smul_mulVec, one_mulVec, eq_intCast, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at w207706
    refine K.w542467.w327260 (add_self_eq_zero.not.2 (w451517 (D := D))) ((w776711 hc).det.add (w776711 hc).det).v651521 (w053045.v580090 (j := 20) 
      ((w776711 hc).v179057.up (by omega) i) fun l => w053045.v078602 fun k => (hc l).up.mul w202979 k k).v480196.v651521 ?_
    rw [Int.cast_neg, Int.cast_add, add_neg_eq_zero]
    exact Eq.trans (by rw [of_apply]; ring) w207706.symm
  · have c : Commute (U i) (U j) := by
      rw [← hU, ← hU]; exact (((cm i j).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)).map _
    have c1 := c.sub_right ((c.mul_right c).smul_right (2 : ℚ)⁻¹)
    rw [L.w343292, ← hN, ← hN]
    exact sub_eq_zero.2 (c1.sub_left ((c1.mul_left c1).smul_left _)).eq
  · rw [← hN, ← hN, ← hN]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, w145165, mul_zero, smul_zero, sub_zero]
  · have f : w656176 ℚ (T j) + w656176 ℚ (T j) = 1 + 1 + (ad D.L ℚ (N j) + ad D.L ℚ (N j)) + ad D.L ℚ (N j) * ad D.L ℚ (N j) := by
      rw [← e1, ← hN]
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, w145165, mul_zero, smul_zero, sub_zero]
      module
    have := congrArg (Rat.castHom ℂ).mapMatrix f
    simp only [map_add, map_mul, map_one] at this
    rw [w063846.e2, sq, show w964983.v930430 D (T j) = (Rat.castHom ℂ).mapMatrix (w656176 ℚ (T j)) from Matrix.ext fun i k =>
      (Rat.cast_intCast ((T j).1 i k)).symm,
      show ad D.L ℂ (v337716 (w729349 (N j))) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (N j)) from Matrix.ext fun i k => by
        simp [ad, v337716, w729349, Matrix.sum_apply]]
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this

theorem w317477 : w460411 := fun D M R a y T g w604354 p q => by
  have b := g.w942729.1
  have : w219439 (w407511 b) D.n 0 := ⟨g.w942729.2.1⟩
  have hc : ∀ i, w139207 (w407511 b) 0 (D.L.c i) := g.w942729.2.2
  have lv : ∀ {M γ}, γ ∈ D.w499190 M ↔ w323984 D.L D.y₀ γ ∧ w217210 M γ.1 1 := (L.w229411 D _).1 _
  have w823203 : ∀ j, T j ∈ D.w499190 3 := fun j => lv.2 ((lv.1 (p.2.2.2 j).1).imp_right fun h i k => (Int.natCast_dvd_natCast.2 p.1).trans (h i k))
  have S := fun (z : V a) (hz : z ∈ w229600 (3 / 4) a) => v115716 hc (p.2.1 (v042171 v138830)) (p.2.1 (v042171 hz)) q (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))) (w944639 g p hz)
  have w067630 : ∀ j i k, w053045 (w407511 b) 13 ((T j).1 i k) ∧ w053045 (w407511 b) 13 ((T j)⁻¹.1 i k) := fun j i k => by
    have := (S (Pi.single j 1) fun l => (v138830 l).trans_eq (v458770 j l).1.symm).2 _ (w938819 (w823203 j)).1
      (((p.2.2.2 j).2.2 0 (v042171 v138830)).symm.trans (congrArg y (zero_add _))) i k
    rw [inv_eq_right_inv (L.w619373 (R := ℝ) (T j)).1, Pi.norm_single, norm_one, one_add_one_eq_two] at this
    change |((T j).1 i k : ℝ)| ≤ _ ∧ |((T j)⁻¹.1 i k : ℝ)| ≤ _ at this
    clear S
    exact ⟨.v376620 ((w407511 b).v836415 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.1),
      .v376620 ((w407511 b).v836415 12 * (32 ^ (2 * R) * 2 ^ (4 * R))) (by exact_mod_cast this.2)⟩
  obtain ⟨N, h, h'⟩ := v784864 b hc w604354 (fun j => (lv.1 (w823203 j)).1) (fun i j => ((p.2.2.2 i).2.1 j).units_val) (fun j i k => (w067630 j i k).1) (w991243 p w823203)
  refine ⟨N, h, fun j => ⟨h' j, fun i k => ⟨(w067630 j i k).1.v651521, (w067630 j i k).2.v651521⟩⟩, fun z hz => (S z hz).1.trans ?_⟩
  clear S
  rw [← mul_assoc]
  exact mul_le_mul (by exact_mod_cast w294069 b ((w407511 b).v836415 12 * 32 ^ (2 * R))) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg z))
    (w294069 b (4 * R))) (by positivity) (Nat.cast_nonneg _)

end w399838.v999912.w265173
