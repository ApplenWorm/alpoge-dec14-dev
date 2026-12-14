import P.M10322
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w023594
open Matrix Finset Polynomial

def w375444 (m c : ℕ) : Prop := ∀ (ψ e : Matrix (Fin m) (Fin m) ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → w806956 B ψ → w806956 B ψ⁻¹ → w806956 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin m) ℚ) (σ' : Matrix (Fin m) (Fin g ⊕ Fin g) ℚ), σ * σ' = 1 ∧
    σ' * σ = e ∧ σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ w806956 ((B + 2) ^ c) σ ∧ w806956 ((B + 2) ^ c) σ'
variable {m c g d T T' : ℕ} {a π ψ : Matrix (Fin m) (Fin m) ℚ} {Q j : Matrix (Fin m) (Fin m) ℝ}
theorem w532936 : R (J (Fin g) ℚ) = J (Fin g) ℝ := map_J (Fin g) (Rat.castHom ℝ)
theorem w588463 {n n' : Type} [Fintype n] [DecidableEq n'] {Y : Matrix n' n ℚ} {K : Matrix n n' ℚ} (h : Y * K = 1) : R Y * R K = 1 := by
  simpa using congrArg R h
theorem v745273 {n n' : Type} [Fintype n] [Fintype n'] [DecidableEq n'] {Y : Matrix n' n ℝ} {K : Matrix n n' ℝ} (h : Y * K = 1)
    {A B : Matrix n' n' ℝ} (e : K * A = K * B) : A = B := by
  simpa [← Matrix.mul_assoc, h] using congrArg (Y * ·) e
theorem w325014.v024928 {F n n' : Type} [CommRing F] [Fintype n] [Fintype n'] {G A : Matrix n n F} {K : Matrix n n' F} {C : Matrix n' n' F}
    (s : w325014 G A (-A)) (e : A * K = K * C) : w325014 (Kᵀ * G * K) C (-C) := by
  rw [w325014, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← e, transpose_mul, Matrix.mul_assoc Kᵀ, s, mul_neg, mul_neg,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc _ K, ← e]
  simp only [Matrix.mul_assoc]
theorem v532100 [NeZero (v201174 a)] {C : Matrix (Fin (v201174 a)) (Fin (v201174 a)) ℚ} (w419095 : w375444 m c) (ir : Irreducible (minpoly ℚ a)) (w015032 : w806956 1 a) (k : ψᵀ = -ψ)
    (u : ψ.det ≠ 0) (w537118 : w325014 ψ a (-a)) (g2 : v201174 a = 2 * g) (w484959 : ∀ v, a * w463370 a v = w463370 a v * C) (w093081 : w142759 (R C))
    (t : -(R C * R C).trace ≤ T) (w655906 : w806956 T ψ) (w060044 : w806956 T ψ⁻¹) (l1 : v201174 a * 4 ≤ T) (w079641 : (v201174 a).factorial ≤ T) (ja : j * R a = R a * j) (h : w544874 Q)
    (x : v413950 ψ a Q j T π) (p0 : 0 < π.rank) (l : π.rank ≤ v201174 a) : ∃ (K : Matrix (Fin m) (Fin (v201174 a)) ℚ) (Y : Matrix (Fin (v201174 a)) (Fin m) ℚ)
      (t : Matrix (Fin (v201174 a)) (Fin (v201174 a)) ℝ), w433119 (((T + 2) ^ (c + (v201174 a + 2))) ^ (6 * v201174 a + 8)) ψ π K Y ∧
      a * K = K * C ∧ Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  have d0 := NeZero.pos (v201174 a)
  obtain ⟨v, v0⟩ := not_forall.1 fun z : ∀ v, π *ᵥ v = 0 => p0.ne' (by rw [w430569 z, rank_zero])
  obtain ⟨-, -, r, -⟩ := w263977 ir x.i x.c v0 (by rw [mulVec_mulVec, x.i])
  obtain ⟨σ, σ', s1, s2, w624511, -, w886459⟩ := w419095 ψ π g T k u w655906 w060044 x.d x.i x.s (by omega)
  obtain ⟨U, u1, w780697, -⟩ := x.v163401 s1 s2
  have : Nonempty (Fin g ⊕ Fin g) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨w, w579066, w247127⟩ := (h.pull (w588463 s1)).w410811 (by
    rw [w780697, w624511, w532936, det_mul, mul_pow, sq, sq, ← det_mul, ← det_mul, J_squared, u1, ← det_mul]; simp)
  obtain ⟨Y, w223984, -, y2⟩ := w263977 ir x.i x.c (v := σ' *ᵥ fun i => w i) (fun z => w579066 (funext fun i => by
    simpa [s1] using congrFun (congrArg (σ *ᵥ ·) z) i)) (by rw [mulVec_mulVec, ← s2, Matrix.mul_assoc, s1, Matrix.mul_one])
  have w614456 : w806956 ((T + 2) ^ c) (w463370 a (σ' *ᵥ fun i => w i)) := w204939.2 ((w204939.1 w886459).imp fun q z => ⟨z.1, z.2.1, fun i l => by
    simp only [w463370, of_apply, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun r _ => sum_mem fun s _ => by
      rw [mul_left_comm, ← mul_assoc (q : ℚ)]; exact mul_mem (w863434.1 (w015032.pow l) i r) (mul_mem (z.2.2 r s) (intCast_mem _ _))⟩)
  have w450000 : R (w463370 a (σ' *ᵥ fun i => w i)) *ᵥ Pi.single 0 1 = R σ' *ᵥ fun i => w i := funext fun i => by
    rw [mulVec_single_one]; simp [R, w463370, -mulVec_mulVec]; simp [mulVec, dotProduct]
  have w484959 := w484959 (σ' *ᵥ fun i => w i)
  generalize w463370 a (σ' *ᵥ fun i => w i) = K at *
  obtain ⟨s, t1, t2, w823203, w748634⟩ := x.v163401 w223984 (y2 l)
  have w595371 : R a * R K = R K * R C := by simpa using congrArg R w484959
  have cm : Commute s (R C) := v745273 (w588463 w223984) (by
    rw [← Matrix.mul_assoc, ← w823203, Matrix.mul_assoc, ← w595371, ← Matrix.mul_assoc, ja, Matrix.mul_assoc, w823203, ← Matrix.mul_assoc, w595371, Matrix.mul_assoc])
  have p := h.pull (w588463 w223984)
  have b : w325014 ((R K)ᵀ * Q * R K) (R C) (-R C) := by
    rw [t2, w325014, ← mul_assoc, (w537118.v024928 w484959).R, w063463, mul_assoc, mul_assoc, cm.neg_right.eq]
  have w276988 : (4 : ℝ) ≤ T := by exact_mod_cast (by omega : 4 ≤ T)
  have w166225 : T ≤ (T + 2) ^ (c + (v201174 a + 2)) := (Nat.le_add_right T 2).trans (Nat.le_self_pow (by omega) _)
  refine ⟨K, Y, s, w571692 ((isUnit_iff_isUnit_det ψ).2 u.isUnit) x.s w223984 (y2 l) (w655906.mono w166225) (w614456.mono (Nat.pow_le_pow_right (by omega) (by omega)))
    (fun i i' => ?_) (w079641.trans w166225), w484959, cm, w823203, w748634⟩
  have := w093081.w536605 p b (by linarith) t (w544874.v939934 (w093081.v280951 p b cm t1).1 t1).v480196 zero_le_one (E := T) (by
    rw [w536605 (_ * R K), pull, w450000, ← pull]
    exact w247127.trans (by rw [Fintype.card_sum, Fintype.card_fin]; exact_mod_cast (by omega : (g + g) * 4 ≤ T))) i i'
  rw [t2, mul_assoc, mul_neg, t1, neg_neg, mul_one] at this
  have f : (1 + 1) * ((T : ℝ) ^ v201174 a * T) ≤ ((T + 2) ^ (c + (v201174 a + 2)) : ℕ) := by
    push_cast
    calc _ ≤ (T + 2 : ℝ) * ((T + 2) ^ v201174 a * (T + 2)) := by gcongr <;> linarith
      _ = (T + 2 : ℝ) ^ (v201174 a + 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  exact_mod_cast (show |(((Kᵀ * ψ * K) i i' : ℚ) : ℝ)| ≤ _ from this.trans f)

theorem w612542 {C : Matrix (Fin d) (Fin d) ℚ} (k : ℕ) : R (v129527 C k) = v129527 (R C) k := by unfold v129527; split_ifs <;> simp
theorem w097143 {C : Matrix (Fin d) (Fin d) ℚ} (h : w806956 1 C) (k : ℕ) : w806956 1 (v129527 C k) := by
  unfold v129527
  split_ifs
  exacts [h.pow k, w863434.2 fun _ _ => zero_mem _]
theorem v452872 [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (w419095 : w375444 d c) (g2 : d = 2 * g) (w849597 : w806956 1 C)
    (w093081 : w142759 (R C)) (h : w544874 G) (b : w325014 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T) (l1 : d * 4 ≤ T) (w079641 : d.factorial ≤ T)
    (u : Matrix (Fin d) (Fin d) ℝ) (e : Commute u (R C) ∧ u * u = -1) : ∃ (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ)
      (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ), w433119 (((((T ^ d) ^ 7) ^ (2 * d + 2) + 2) ^ (c + 1)) ^ (6 * d + 8))
      (-J (Fin g) ℚ) 1 σ σ' ∧ w544874 (-(J (Fin g) ℝ * (R σ * u * R σ'))) ∧ ∀ k, w325014 (J (Fin g) ℚ) (σ * v129527 C k * σ') (-(σ * v129527 C k * σ')) := by
  have d0 := NeZero.pos d
  obtain ⟨z, w617143, w020316⟩ := w093081.w079781 h b (by exact_mod_cast (by omega : 1 ≤ T)) t (by exact_mod_cast (by omega : 2 ≤ T))
    (by exact_mod_cast (by omega : d ≤ T)) e.1 e.2
  obtain ⟨h, b⟩ := w093081.w589363 h b
  have r1 : R (w589363 C) = w589363 (R C) := Matrix.ext fun k l => (w036623 (a := (-C) ^ k.1 * C ^ l.1)).symm.trans (by simp [w589363])
  have r2 : R (∑ k : Fin d, (z k : ℚ) • v129527 C k) = ∑ k : Fin d, (z k : ℝ) • v129527 (R C) k :=
    (map_sum (Rat.castHom ℝ).mapMatrix _ _).trans (sum_congr rfl fun k _ => (w736930 _).trans (by simp [w612542]))
  have h' : (w589363 C)ᵀ = w589363 C := w069859 (by simpa [r1] using h.1)
  have b' : w325014 (w589363 C) C (-C) := w069859 (by simpa [r1, w325014] using b)
  have cm : Commute C (∑ k : Fin d, (z k : ℚ) • v129527 C k) := Commute.sum_right _ _ _ fun k _ => (w455491 (Commute.refl C) k).smul_right _
  have k : (w589363 C * ∑ k : Fin d, (z k : ℚ) • v129527 C k)ᵀ = -(w589363 C * ∑ k : Fin d, (z k : ℚ) • v129527 C k) := by
    rw [transpose_mul, h', w325014.v078602 fun k : Fin d => (w722556 b' k).smul (z k : ℚ)]; simp
  have s : w325014 (w589363 C * ∑ k : Fin d, (z k : ℚ) • v129527 C k) C (-C) := by rw [w325014, ← mul_assoc, b', mul_assoc, mul_assoc, cm.neg_left.eq]
  have w347587 : w806956 1 (w589363 C * ∑ k : Fin d, (z k : ℚ) • v129527 C k) := w806956.mul (T := 1) (T' := 1)
    (w863434.2 fun k l => sum_mem (t := univ) fun i _ => w863434.1 ((w849597.v480196.pow k).mul (w849597.pow l)) i i) (w863434.2 fun i j => by
      rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (intCast_mem _ _) (w863434.1 (w097143 w849597 k) i j))
  rw [← r1, ← r2, ← v808235] at w617143 w020316
  generalize w589363 C * ∑ k : Fin d, (z k : ℚ) • v129527 C k = Ω at *
  have u0 : Ω.det ≠ 0 := fun z => (w401246.2 w617143).det_pos.ne' (by
    rw [← mul_neg, det_mul, show (R Ω).det = (Ω.det : ℚ) from ((Rat.castHom ℝ).map_det Ω).symm, z, Rat.cast_zero, zero_mul])
  have w166225 : T ≤ (T ^ d) ^ 7 := (Nat.le_self_pow d0.ne' T).trans (Nat.le_self_pow (by omega) _)
  have w209388 : ∀ i j, |Ω i j| ≤ ((T ^ d) ^ 7 : ℕ) := fun i j => by exact_mod_cast (show |((Ω i j : ℚ) : ℝ)| ≤ _ from w020316 i j)
  have i := ((w347587.mono (by omega)).v308409 (mul_nonsing_inv Ω u0.isUnit) w209388 (by simpa using w079641.trans w166225)).1
  rw [Fintype.card_fin] at i
  have w285968 := Nat.le_self_pow (n := 2 * d + 2) (by omega) ((T ^ d) ^ 7)
  generalize ((T ^ d) ^ 7) ^ (2 * d + 2) = B at *
  have w924829 := Nat.le_self_pow (n := c + 1) (by omega) (B + 2)
  obtain ⟨σ, σ', s1, s2, w624511, w886459, -⟩ := w419095 Ω 1 g B k u0 (w347587.mono (by omega)) i (w918407.mono (by omega)) (mul_one 1) w325014.v122109 (by simpa using g2)
  refine ⟨σ, σ', w571692 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).neg w325014.v122109 s2 s1 ((map_J (Fin g) (algebraMap ℤ ℚ) ▸ w394197 (J (Fin g) ℤ) : w806956 1 (J (Fin g) ℚ)).v480196.mono (by omega))
    (w886459.mono (Nat.pow_le_pow_right (by omega) (by omega))) (fun i j => ?_) (by omega), ?_, fun k => w624511 ▸ (w722556 s k).v024928 (by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s2, one_mul])⟩
  · rw [show σᵀ * -J (Fin g) ℚ * σ = -Ω by
      rw [← w624511, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, s2]; simp,
      Matrix.neg_apply, abs_neg]
    exact (w209388 i j).trans (Nat.cast_le.2 (by omega))
  · convert w617143.pull (w588463 s1) using 1
    simp only [← w532936, ← w624511, v808235, w667923, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), w588463 s2, Matrix.one_mul]
end w581521.w569026.w023594
