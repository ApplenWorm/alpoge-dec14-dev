import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w193593
open Matrix Finset
variable {a : ℕ}

abbrev w519884 : Matrix (Fin a) (Fin a) ℕ →+* Matrix (Fin a) (Fin a) ℤ := (Nat.castRingHom ℤ).mapMatrix
abbrev w229224 : Matrix (Fin a) (Fin a) ℕ →+* Matrix (Fin a) (Fin a) ℝ := (Nat.castRingHom ℝ).mapMatrix
def w915899 (B : ℕ) (t : Fin a → ℝ) (M : Matrix (Fin a) (Fin a) ℕ) (s : Fin a → ℝ) : Prop :=
  (∀ i j, M i j ≤ B) ∧ (w519884 M).det ≠ 0 ∧ 0 ≤ s ∧ w229224 M *ᵥ s = t
def w116281 (g : Fin a → ℤ) : Prop := 0 ≤ g ∨ g ≤ 0
theorem w915899.v122109 {t : Fin a → ℝ} (h : 0 ≤ t) : w915899 1 t 1 t :=
  ⟨fun i j => by rw [one_apply]; split_ifs <;> simp, by rw [map_one, det_one]; exact one_ne_zero, h, by rw [map_one, one_mulVec]⟩
theorem w915899.mono {B B' t M} {s : Fin a → ℝ} (h : w915899 B t M s) (e : B ≤ B') : w915899 B' t M s := ⟨fun i j => (h.1 i j).trans e, h.2⟩
theorem w915899.mul {B B' t M M' s} {s' : Fin a → ℝ} (h : w915899 B t M s) (h' : w915899 B' s M' s') : w915899 (a * (B * B')) t (M * M') s' :=
  ⟨fun i j => by simpa [mul_apply] using sum_le_card_nsmul univ _ _ fun k _ => Nat.mul_le_mul (h.1 i k) (h'.1 k j),
    by rw [map_mul, det_mul]; exact mul_ne_zero h.2.1 h'.2.1, h'.2.2.1, by rw [map_mul, ← mulVec_mulVec, h'.2.2.2, h.2.2.2]⟩
theorem w116281.mul {g : Fin a → ℤ} (h : w116281 g) (M) : w116281 (g ᵥ* w519884 M) :=
  h.imp (fun h j => sum_nonneg (s := univ) fun k _ => mul_nonneg (h k) (Nat.cast_nonneg (M k j))) fun h j =>
    sum_nonpos (s := univ) fun k _ => mul_nonpos_of_nonpos_of_nonneg (h k) (Nat.cast_nonneg (M k j))
theorem v791119 {G : ℕ} {g : Fin a → ℤ} {t : Fin a → ℝ} (b : ∀ i, (g i).natAbs ≤ G) (h : 0 ≤ t) {i j} (o : g i * g j < 0)
    (l : t j * (g j).natAbs ≤ t i * (g i).natAbs) : ∃ M s, w915899 G t M s ∧ g ᵥ* w519884 M = Function.update g j 0 := by
  have n : i ≠ j := fun e => by subst e; exact o.not_ge (mul_self_nonneg _)
  have p : 0 < (g i).natAbs := Int.natAbs_pos.2 (left_ne_zero_of_mul o.ne)
  have p' : (0 : ℝ) < (g i).natAbs := Nat.cast_pos.2 p
  refine ⟨updateCol 1 j (Pi.single i (g j).natAbs + Pi.single j (g i).natAbs),
    Function.update (t - Pi.single i (t j * (g j).natAbs / (g i).natAbs)) j (t j / (g i).natAbs), ⟨fun k m => ?_, ?_, fun k => ?_, ?_⟩, ?_⟩
  · have := b i
    have := b j
    simp only [updateCol_apply, one_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  · rw [RingHom.mapMatrix_apply, map_updateCol, Matrix.map_one _ (map_zero _) (map_one _), ← cramer_apply, cramer_one]
    simpa [n.symm] using left_ne_zero_of_mul o.ne
  · have := h k
    simp only [Function.update_apply, Pi.sub_apply, Pi.single_apply, Pi.zero_apply] at this ⊢
    split_ifs with e e'
    · exact div_nonneg (h j) p'.le
    · rw [e', sub_nonneg, div_le_iff₀ p']; exact l
    · rwa [sub_zero]
  · funext k
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun m q => show _ = if k = m then
      (t - Pi.single i (t j * (g j).natAbs / (g i).natAbs) : Fin a → ℝ) m else 0 by
        simp [ne_of_mem_erase q, one_apply], sum_ite_eq]
    generalize (g i).natAbs = u at p' ⊢
    generalize (g j).natAbs = v
    by_cases e : k = j
    · subst e; simp [n.symm]; field_simp
    · by_cases e' : k = i
      · subst e'; simp [n]; field_simp; ring
      · simp [e, e']
  · funext m
    by_cases e : m = j
    · subst e
      simp only [vecMul, dotProduct, RingHom.mapMatrix_apply, map_apply, updateCol_self, Pi.add_apply, Pi.single_apply, map_add,
        apply_ite (Nat.castRingHom ℤ), map_zero, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
        Function.update_self, eq_natCast, Int.natCast_natAbs]
      rcases mul_neg_iff.1 o with ⟨x, y⟩ | ⟨x, y⟩
      · rw [abs_of_pos x, abs_of_neg y]; ring
      · rw [abs_of_neg x, abs_of_pos y]; ring
    · simp [vecMul, dotProduct, e, one_apply]
theorem v122109 {G : ℕ} (k : ℕ) : ∀ (g : Fin a → ℤ) (t : Fin a → ℝ), #{i | g i ≠ 0} ≤ k → (∀ i, (g i).natAbs ≤ G) → 0 ≤ t →
    ∃ M s, w915899 ((a * G + 1) ^ k) t M s ∧ w116281 (g ᵥ* w519884 M) := by
  induction k with
  | zero =>
    refine fun g t c _ h => ⟨1, t, .v122109 h, .mul (.inl fun i => ?_) _⟩
    have : g i = 0 := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 c)) (mem_univ i)
    exact this.ge
  | succ k ih =>
    intro g t c b h
    by_cases w669737 : w116281 g
    · exact ⟨1, t, (w915899.v122109 h).mono (Nat.one_le_pow _ _ (Nat.succ_pos _)), w669737.mul _⟩
    obtain ⟨i, j, o, l⟩ : ∃ i j, g i * g j < 0 ∧ t j * (g j).natAbs ≤ t i * (g i).natAbs := by
      simp only [w116281, Pi.le_def, not_or, not_forall, not_le, Pi.zero_apply] at w669737
      obtain ⟨⟨i, x⟩, j, y⟩ := w669737
      exact (le_total _ _).elim (fun l => ⟨i, j, mul_neg_of_neg_of_pos x y, l⟩) fun l => ⟨j, i, mul_neg_of_pos_of_neg y x, l⟩
    obtain ⟨M, s, p, e⟩ := v791119 b h o l
    obtain ⟨M', s', p', q⟩ := ih (Function.update g j 0) s (Nat.le_of_lt_succ ((card_lt_card ⟨fun m => by
      by_cases x : m = j <;> simp [x], fun x => by
        simpa using x (mem_filter.2 ⟨mem_univ j, right_ne_zero_of_mul o.ne⟩)⟩).trans_le c))
      (fun m => by by_cases x : m = j <;> simp [x, b]) p.2.2.1
    refine ⟨_, _, (p.mul p').mono ?_, by rwa [map_mul, ← vecMul_vecMul, e]⟩
    rw [pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
theorem all {R : ℕ} (r : 7 ≤ R) (n : a ≤ R) {t : Fin a → ℝ} (h : 0 ≤ t) (Γ : Finset (Fin a → ℤ)) : (∀ γ ∈ Γ, ∀ j, |γ j| ≤ R) →
    ∃ M s, w915899 (R ^ (R ^ 2) ^ #Γ) t M s ∧ ∀ γ ∈ Γ, w116281 (γ ᵥ* w519884 M) := by
  induction Γ using Finset.induction_on with
  | empty => exact fun _ => ⟨1, t, (w915899.v122109 h).mono (Nat.one_le_pow _ _ (by omega)), by simp⟩
  | insert γ Γ m ih =>
    intro b
    obtain ⟨M, s, p, q⟩ := ih fun γ m => b γ (mem_insert_of_mem m)
    rw [card_insert_of_notMem m, pow_succ (R ^ 2)]
    have e1 : 1 ≤ (R ^ 2) ^ #Γ := Nat.one_le_pow _ _ (by positivity)
    generalize (R ^ 2) ^ #Γ = e at *
    obtain ⟨M', s', p', q'⟩ := v122109 (G := R * (R * R ^ e)) R (γ ᵥ* w519884 M) s ((card_le_univ _).trans (by simpa using n)) (fun i =>
      (Int.natAbs_sum_le univ fun k => γ k * (M k i : ℤ)).trans ((sum_le_card_nsmul _ _ (R * R ^ e) fun k _ => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (by have := b γ (mem_insert_self _ _) k; rw [← Int.natCast_natAbs] at this; exact_mod_cast this)
          (p.1 k i)).trans (show _ ≤ R * (R * R ^ e) by simpa using Nat.mul_le_mul_right _ n))) p.2.2.1
    refine ⟨_, _, (p.mul p').mono ?_, forall_mem_insert _ _ _ |>.2 ⟨by rwa [map_mul, ← vecMul_vecMul], fun δ m => by
      rw [map_mul, ← vecMul_vecMul]; exact (q δ m).mul _⟩⟩
    have x : a * (R * (R * R ^ e)) + 1 ≤ R ^ (e + 4) :=
      calc _ ≤ R ^ (e + 3) + 1 := Nat.succ_le_succ ((Nat.mul_le_mul_right _ n).trans_eq (by ring))
        _ ≤ _ := Nat.pow_lt_pow_right (by omega) (by omega)
    calc _ ≤ R * (R ^ e * (R ^ (e + 4)) ^ R) := Nat.mul_le_mul n (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x _))
      _ = R ^ (e + (e + 4) * R + 1) := by rw [← pow_mul, ← pow_add, ← pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul e1 r, Nat.mul_le_mul_right R (Nat.mul_le_mul_left e r)])
theorem v485831 {B M s} {x : Fin a → ℂ} (x0 : ∀ j, x j ≠ 0) (h : w915899 B (fun j => -Real.log ‖x j‖) M s) :
    ∃ w : Fin a → ℂ, (∀ j, w j ≠ 0 ∧ ‖w j‖ ≤ 1) ∧ ∀ j, ∏ i, w i ^ M j i = x j := by
  have d : IsUnit (w229224 M).det := Ne.isUnit (by
    have := (Int.castRingHom ℝ).map_det (w519884 M)
    rw [show (Int.castRingHom ℝ).mapMatrix (w519884 M) = w229224 M from Matrix.ext fun _ _ => Int.cast_natCast _] at this
    rw [← this]; exact Int.cast_ne_zero.2 h.2.1)
  obtain ⟨u, e⟩ : ∃ u, w229224 M *ᵥ u = fun j => (x j).arg := ⟨(w229224 M)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec]⟩
  refine ⟨fun i => Complex.exp (-s i + u i * Complex.I), fun j => ⟨Complex.exp_ne_zero _, ?_⟩, fun j => ?_⟩
  · rw [Complex.norm_exp]; simpa using h.2.2.1 j
  · have p := congrArg Complex.ofReal (congrFun h.2.2.2 j)
    have q := congrArg Complex.ofReal (congrFun e j)
    simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, map_apply, eq_natCast, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_neg] at p q
    simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib, ← mul_assoc, ← sum_mul, p, q,
      neg_neg]
    exact Complex.exp_log (x0 j)
theorem w374523 (m : Fin a → ℕ) {x : Fin a → ℂ} (x0 : ∀ j, x j ≠ 0) (S : Finset (Fin a)) : ∃ L : (Fin a → ℂ) →L[ℂ] ℂ,
    HasFDerivAt (fun w : Fin a → ℂ => ∏ i ∈ S, w i ^ m i) L x ∧ ∀ v, L v = (∏ i ∈ S, x i ^ m i) * ∑ i ∈ S, m i * (v i * (x i)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hasFDerivAt_const _ _, by simp⟩
  | insert j S n ih =>
    obtain ⟨L, h, e⟩ := ih
    simp only [prod_insert n, sum_insert n]
    refine ⟨_, ((hasFDerivAt_apply j x).pow (m j)).mul h, fun v => ?_⟩
    have := x0 j
    rcases m j with _ | k
    · simp [e]
    · simp [e]; field_simp; ring
theorem w503189 (j : Fin a) (x : Fin a → ℂ) : AnalyticAt ℂ (fun w : Fin a → ℂ => w j) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).analyticAt x
variable (M : Matrix (Fin a) (Fin a) ℕ)
theorem inj (d : (w519884 M).det ≠ 0) {x : Fin a → ℂ} (x0 : ∀ j, x j ≠ 0) :
    Function.Injective (fderiv ℂ (fun (w : Fin a → ℂ) j => ∏ i, w i ^ M j i) x) := by
  choose L h e using fun j => w374523 (M j) x0 univ
  rw [(hasFDerivAt_pi.2 h).fderiv, injective_iff_map_eq_zero]
  intro v z
  have := eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℂ).mapMatrix (w519884 M)) (v := fun i => v i * (x i)⁻¹)
    (by rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 d) (funext fun j => by
      simpa [mulVec, dotProduct] using (mul_eq_zero.1 ((e j v).symm.trans (congrFun z j))).resolve_left
        (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (x0 i)))
  exact funext fun i => (mul_eq_zero.1 (congrFun this i)).resolve_right (inv_ne_zero (x0 i))
def w222901 (w : Fin a → ℂ) : Fin (a + a) → ℂ := Fin.append (fun j => ∏ i, w i ^ M j i) fun j => (w j)⁻¹
theorem w457287 {x : Fin a → ℂ} (x0 : ∀ j, x j ≠ 0) : AnalyticAt ℂ (w222901 M) x := analyticAt_pi_iff.2 fun k => by
  induction k using Fin.addCases with
  | left j => simp only [w222901, Fin.append_left]; exact Finset.analyticAt_fun_prod _ fun i _ => (w503189 i x).pow _
  | right j => simp only [w222901, Fin.append_right]; exact (w503189 j x).inv (x0 j)
theorem w295625 (k i) : ∃ (c : ℂ) (u v : _), ∀ x : Fin a → ℂ, (∀ j, x j ≠ 0) →
    fderiv ℂ (w222901 M) x (Pi.single i 1) k = c * (w222901 M x u * w222901 M x v) := by
  have e : ∀ x, (∀ j, x j ≠ 0) → ∀ L, HasFDerivAt (fun w => w222901 M w k) L x → fderiv ℂ (w222901 M) x (Pi.single i 1) k = L (Pi.single i 1) :=
    fun x x0 L h => congrArg (· (Pi.single i 1)) ((hasFDerivAt_pi'.1 (w457287 M x0).differentiableAt.hasFDerivAt k).unique h)
  induction k using Fin.addCases with
  | left j =>
    refine ⟨M j i, .castAdd a j, .natAdd a i, fun x x0 => ?_⟩
    obtain ⟨L, h, q⟩ := w374523 (M j) x0 univ
    rw [e x x0 L (by simpa only [w222901, Fin.append_left] using h), q]
    simp only [w222901, Fin.append_left, Fin.append_right, Pi.single_apply, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  | right j =>
    refine ⟨-(Pi.single i 1 : Fin a → ℂ) j, .natAdd a j, .natAdd a j, fun x x0 => ?_⟩
    rw [e x x0 _ (by
      simp only [w222901, Fin.append_right]; exact (hasDerivAt_inv (x0 j)).comp_hasFDerivAt x (hasFDerivAt_apply j x))]
    simp only [w222901, Fin.append_right]
    simp [pow_two, mul_comm]
theorem w704108 (c : Fin a → ℂ) {e : Fin a → ℂ} {N : ℂ} (e0 : ∀ j, e j ≠ 0) (w314287 : N ≠ 0) : ∃ L : (Fin a → ℂ) →L[ℂ] Fin a → ℂ,
    Function.Injective L ∧ ∀ x, AnalyticAt ℂ (fun (w : Fin a → ℂ) j => (c j + e j * w j) / N) x ∧
      fderiv ℂ (fun (w : Fin a → ℂ) j => (c j + e j * w j) / N) x = L :=
  ⟨.pi fun j => N⁻¹ • e j • .proj j, fun v w h => funext fun j => by simpa [e0, w314287] using congrFun h j, fun x =>
    ⟨analyticAt_pi_iff.2 fun j => (analyticAt_const.add (analyticAt_const.mul (w503189 j x))).div_const,
      (hasFDerivAt_pi.2 fun j => (((hasFDerivAt_apply j x).const_mul (e j)).const_add (c j)).mul_const N⁻¹).fderiv⟩⟩

def w130284 (t : ℤ × ℤ × ℕ) : ℂ := t.1 + t.2.1 * Complex.I
def v364617 (N : ℕ) (t : ℤ × ℤ × ℕ) : Prop := 0 < t.2.2 ∧ t.2.2 ≤ 2002 ∧ ‖w130284 t‖ ≤ N + 2 ∧ (w130284 t = 0 ∨ 1000 * t.2.2 ≤ ‖w130284 t‖)
theorem w623496 {N : ℕ} {y : ℂ} (w253539 : y ≠ 0) (w223984 : ‖y‖ ≤ N) : ∃ t w, v364617 N t ∧ (w ≠ 0 ∧ ‖w‖ ≤ 1) ∧ w130284 t + t.2.2 * w = y := by
  rcases le_total ‖y‖ 2002 with h | h
  · refine ⟨(0, 0, 2002), y / 2002, ⟨by simp, le_rfl, by simp [w130284]; positivity, .inl (by simp [w130284])⟩, ⟨by simpa, ?_⟩, by simp [w130284]; ring⟩
    rw [norm_div, div_le_one (by simp)]; simpa
  · have p := Int.lt_floor_add_one y.re
    have k : ‖y - w130284 (⌊y.re⌋ + 1, ⌊y.im⌋, 2)‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
      have := Int.floor_le y.re
      have := Int.floor_le y.im
      have := Int.lt_floor_add_one y.im
      have u : |y.re - (⌊y.re⌋ + 1)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have v : |y.im - ⌊y.im⌋| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      simpa [w130284, -Int.self_sub_floor, one_add_one_eq_two] using add_le_add u v)
    have k' := abs_le.1 ((abs_norm_sub_norm_le _ _).trans k)
    refine ⟨(⌊y.re⌋ + 1, ⌊y.im⌋, 2), (y - w130284 (⌊y.re⌋ + 1, ⌊y.im⌋, 2)) / 2, ⟨two_pos, by simp, by linarith [k'.1],
      .inr (by push_cast; linarith [k'.2])⟩, ⟨div_ne_zero (fun e => p.ne ?_) two_ne_zero, ?_⟩, by push_cast; ring⟩
    · simpa [w130284] using congrArg Complex.re (sub_eq_zero.1 e)
    · rw [norm_div, div_le_one (by simp)]; simpa using k
theorem v364617.box {N t} (h : v364617 N t) : t.1.natAbs ≤ N + 2 ∧ t.2.1.natAbs ≤ N + 2 := by
  have a := (Complex.abs_re_le_norm _).trans h.2.2.1
  have b := (Complex.abs_im_le_norm _).trans h.2.2.1
  simp [w130284] at a b
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at a b
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
theorem v364617.w739387 {R t} (r : 0 < R) (h : v364617 (4004000 * R) t) {w w' : ℂ} (p : w ≠ 0 ∧ ‖w‖ < 1000) (p' : ‖w'‖ < 1000) :
    ((w130284 t + t.2.2 * w) / (4004000 * R : ℕ) ≠ 0 ∧ ‖(w130284 t + t.2.2 * w) / (4004000 * R : ℕ)‖ < 1 + 1 / R) ∧
      ‖(w130284 t + t.2.2 * w) / (4004000 * R : ℕ) - (w130284 t + t.2.2 * w') / (4004000 * R : ℕ)‖ ≤ 1 / R := by
  obtain ⟨e0, e1, c, o⟩ := h
  have w669257 : (0 : ℝ) < R := Nat.cast_pos.2 r
  have w465394 : (0 : ℝ) < t.2.2 := Nat.cast_pos.2 e0
  have w926895 : (t.2.2 : ℝ) ≤ 2002 := by exact_mod_cast e1
  have k : ‖(t.2.2 : ℂ) * w‖ < 1000 * t.2.2 := by rw [norm_mul, Complex.norm_natCast]; nlinarith [p.2]
  have u : 1 / (R : ℝ) * (4004000 * R) = 4004000 := by field_simp
  refine ⟨⟨div_ne_zero (fun z => ?_) (Nat.cast_ne_zero.2 (by omega)), ?_⟩, ?_⟩
  · rcases o with o | o
    · rw [o, zero_add] at z; exact mul_ne_zero (Nat.cast_ne_zero.2 e0.ne') p.1 z
    · rw [eq_neg_of_add_eq_zero_left z, norm_neg] at o; exact k.not_ge o
  · rw [norm_div, Complex.norm_natCast, div_lt_iff₀ (by positivity)]
    push_cast at c ⊢
    linarith [norm_add_le (w130284 t) (t.2.2 * w)]
  · rw [← sub_div, add_sub_add_left_eq_sub, ← mul_sub, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [norm_sub_le w w', norm_nonneg (w - w'), p.2]

end w399838.v999912.w193593
