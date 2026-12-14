import P.M86010

set_option autoImplicit false
noncomputable section
namespace w581521.w476154.X
open Matrix Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℚ_[p] Λ] {κ κ' : Type} {r s : ℝ}
theorem v680860 {c : ℚ_[p]} {M : Matrix κ' κ Λ} (hc : ‖c‖ ≤ s) (h : w536022 r M) : w536022 (s * r) (c • M) := fun i j =>
  (norm_smul_le c (M i j)).trans (mul_le_mul hc (h i j) (norm_nonneg _) ((norm_nonneg _).trans hc))
theorem v339440 (k : ℕ) : ‖(k : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (k : ℤ)
theorem v032665 {m : ℕ} (h : ¬ p ∣ m) : ‖(m : ℚ_[p])‖ = 1 := le_antisymm (v339440 m) (not_lt.1 fun l => h (by
  have := (Padic.norm_intCast_lt_one_iff (p := p) (k := (m : ℤ))).1 (by simpa using l)
  exact_mod_cast this))
theorem v308542 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
theorem w842474 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
theorem w739387 {x : ℚ_[p]} (h : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd (⟨x, h.le⟩ : ℤ_[p])).1 h
  have e : ‖x‖ = ‖(p : ℤ_[p]) * c‖ := by rw [← hc]; rfl
  rw [e, norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right v308542.le c.2
variable [IsUltrametricDist Λ] [NormOneClass Λ] [Fintype κ] [DecidableEq κ]
theorem w857491 {X : Matrix κ κ Λ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (h : w536022 δ X) (k : ℕ) :
    w536022 (δ * δ * δ) ((1 + X) ^ k - 1 - (k : ℚ_[p]) • X - (k.choose 2 : ℚ_[p]) • (X * X)) := by
  induction k with
  | zero => simpa using v665726 (by positivity)
  | succ k ih =>
    have c : (((k + 1).choose 2 : ℕ) : ℚ_[p]) = k + (k.choose 2 : ℕ) := by
      rw [show (k + 1).choose 2 = k.choose 1 + k.choose 2 from Nat.choose_succ_succ k 1]; simp
    have e : (1 + X) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℚ_[p]) • X - (((k + 1).choose 2 : ℕ) : ℚ_[p]) • (X * X) =
        ((1 + X) ^ k - 1 - (k : ℚ_[p]) • X - (k.choose 2 : ℚ_[p]) • (X * X)) * (1 + X) + (k.choose 2 : ℚ_[p]) • (X * X * X) := by
      rw [c, pow_succ, Nat.cast_succ]
      simp only [add_smul, one_smul, mul_add, sub_mul, mul_one, one_mul, smul_mul_assoc]
      abel
    rw [e]
    refine add (w421980 (by positivity) ih (add v122109 (mono h h1))) ?_
    simpa using v680860 (v339440 (p := p) (k.choose 2)) (mul (by positivity) h0 (mul h0 h0 h h) h)
theorem w058720 {X : Matrix κ κ Λ} {δ t : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ t) (h2 : t ≤ 1) (h : w536022 δ X) (k : ℕ)
    (hk : ‖(k.choose 2 : ℚ_[p])‖ ≤ t) : w536022 (t * (δ * δ)) ((1 + X) ^ k - 1 - (k : ℚ_[p]) • X) := by
  have := add (mono (w857491 (p := p) h0 (h1.trans h2) h k) (s := t * (δ * δ))
    (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_left h1 (by positivity))) (v680860 hk (mul h0 h0 h h))
  simpa using this
theorem w553964 [CompleteSpace Λ] (h2 : 2 < p) {U : Matrix κ κ Λ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ (p : ℝ)⁻¹) (h : w536022 δ (U - 1)) :
    ∃ L : Matrix κ κ Λ, w536022 δ L ∧ ∀ k : ℕ, w536022 ((δ * ‖(k : ℚ_[p])‖) ^ 2) (U ^ k - 1 - (k : ℚ_[p]) • L) := by
  have q0 := v308542 (p := p)
  have w087246 := w842474 (p := p)
  have w951349 : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  generalize (p : ℝ)⁻¹ = q at *
  have p0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ch : ‖(p.choose 2 : ℚ_[p])‖ ≤ q := by
    obtain ⟨m, hm⟩ := hp.out.dvd_choose_self (k := 2) two_ne_zero h2
    have : (p.choose 2 : ℚ_[p]) = p * m := by exact_mod_cast hm
    rw [this, norm_mul, w951349]; exact mul_le_of_le_one_right q0.le (v339440 m)
  have le : ∀ i : ℕ, δ * q ^ i ≤ q := fun i => (mul_le_of_le_one_right h0 (pow_le_one₀ q0.le w087246.le)).trans h1
  let X : ℕ → Matrix κ κ Λ := fun i => U ^ p ^ i - 1
  have hs : ∀ i m, (1 + X i) ^ m = U ^ (p ^ i * m) := fun i m => by simp [X, pow_mul]
  have hE : ∀ i, w536022 (δ * q ^ i) (X i) → w536022 (q * (δ * q ^ i * (δ * q ^ i))) (X (i + 1) - (p : ℚ_[p]) • X i) := fun i x => by
    have := w058720 (p := p) (by positivity) (le i) w087246.le x p ch
    rwa [hs, ← pow_succ] at this
  have hX : ∀ i, w536022 (δ * q ^ i) (X i) := fun i => by
    induction i with
    | zero => simpa [X] using h
    | succ i ih =>
      have := add (mono (hE i ih) (s := q * (δ * q ^ i)) (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) ((le i).trans w087246.le)) q0.le)) (v680860 w951349.le ih)
      rw [sub_add_cancel] at this
      exact mono this (le_of_eq (by ring))
  let L : ℕ → Matrix κ κ Λ := fun i => ((p : ℚ_[p]) ^ i)⁻¹ • X i
  have hL : ∀ i, w536022 (δ * δ * q ^ i) (L (i + 1) - L i) := fun i => by
    have e : L (i + 1) - L i = ((p : ℚ_[p]) ^ (i + 1))⁻¹ • (X (i + 1) - (p : ℚ_[p]) • X i) := by
      rw [smul_sub, smul_smul, show ((p : ℚ_[p]) ^ (i + 1))⁻¹ * p = ((p : ℚ_[p]) ^ i)⁻¹ by field_simp; ring]
    rw [e]
    refine mono (v680860 (s := (q ^ (i + 1))⁻¹) (by rw [norm_inv, norm_pow, w951349]) (hE i (hX i))) (le_of_eq ?_)
    field_simp
    ring
  obtain ⟨L', t⟩ := v054060 L w087246 hL
  have w344057 : ∀ i, w536022 (δ * δ * q ^ i) (L' - L i) := fun i => by
    have : ∀ n, w536022 (δ * δ * q ^ i) (L (n + i) - L i) := fun n => by
      induction n with
      | zero => simpa using v665726 (by positivity)
      | succ n ih =>
        have := add (mono (hL (n + i)) (s := δ * δ * q ^ i) (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one q0.le w087246.le (Nat.le_add_left _ _)) (by positivity))) ih
        rw [sub_add_sub_cancel] at this
        rwa [Nat.add_right_comm]
    exact w019138 (((tendsto_add_atTop_iff_nat i).2 t).sub_const (L i)) tendsto_const_nhds (.of_forall this)
  refine ⟨L', ?_, fun k => ?_⟩
  · have := add (mono (w344057 0) (s := δ) (by simpa using mul_le_of_le_one_right h0 (h1.trans w087246.le)))
      (show w536022 δ (L 0) by simpa [L, X] using h)
    simpa using this
  · rcases eq_or_ne k 0 with rfl | w450000
    · simpa using v665726 (le_refl (0 : ℝ))
    obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd w450000 p hp.out.ne_one
    have w183657 : ‖((p ^ i * m : ℕ) : ℚ_[p])‖ = q ^ i := by push_cast; rw [norm_mul, norm_pow, w951349, v032665 hm, mul_one]
    have e : U ^ (p ^ i * m) - 1 - ((p ^ i * m : ℕ) : ℚ_[p]) • L' =
        ((1 + X i) ^ m - 1 - (m : ℚ_[p]) • X i) - ((p ^ i * m : ℕ) : ℚ_[p]) • (L' - L i) := by
      rw [hs, smul_sub ((p ^ i * m : ℕ) : ℚ_[p]), smul_smul, show ((p ^ i * m : ℕ) : ℚ_[p]) * ((p : ℚ_[p]) ^ i)⁻¹ = m by push_cast; field_simp]
      abel
    rw [e, w183657]
    exact v121055 (mono (w058720 (p := p) (by positivity) ((le i).trans w087246.le) le_rfl (hX i) m (v339440 _)) (le_of_eq (by ring)))
      (mono (v680860 w183657.le (w344057 i)) (le_of_eq (by ring)))
theorem w734887 (h2 : 2 < p) {z : ℚ_[p]} (h : ‖z - 1‖ < 1) (h1 : z ≠ 1) : ∃ l : ℚ_[p], ‖l‖ = ‖z - 1‖ ∧ ∀ k : ℕ,
    ‖z ^ k - 1 - k * l‖ ≤ (‖z - 1‖ * ‖(k : ℚ_[p])‖) ^ 2 ∧ ‖z ^ k - 1‖ = ‖z - 1‖ * ‖(k : ℚ_[p])‖ := by
  obtain ⟨L, -, hL⟩ := w553964 (Λ := ℚ_[p]) (U := Matrix.scalar Unit z) h2 (norm_nonneg (z - 1)) (w739387 h) fun i j => by
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have d0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have a : ∀ k : ℕ, ‖z ^ k - 1 - k * L () ()‖ ≤ (‖z - 1‖ * ‖(k : ℚ_[p])‖) ^ 2 := fun k => by
    have := hL k () ()
    rw [← map_pow] at this
    simpa using this
  have u : ∀ x y : ℚ_[p], ‖x - y‖ < ‖y‖ → ‖x‖ = ‖y‖ := fun x y e => by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm e.ne
    rwa [sub_add_cancel, max_eq_right e.le] at this
  have w110838 : ‖L () ()‖ = ‖z - 1‖ := u _ _ (by
    have := a 1
    simp only [pow_one, Nat.cast_one, one_mul, norm_one, mul_one] at this
    rw [norm_sub_rev]; nlinarith)
  refine ⟨L () (), w110838, fun k => ⟨a k, ?_⟩⟩
  rcases eq_or_ne k 0 with rfl | w450000
  · simp
  have w374330 : 0 < ‖(k : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast w450000)
  have e : ‖(k : ℚ_[p]) * L () ()‖ = ‖z - 1‖ * ‖(k : ℚ_[p])‖ := by rw [norm_mul, w110838, mul_comm]
  rw [← e]
  refine u _ _ ((a k).trans_lt ?_)
  have := mul_pos d0 w374330
  have : ‖z - 1‖ * ‖(k : ℚ_[p])‖ < 1 := by nlinarith [v339440 (p := p) k]
  rw [e]; nlinarith
theorem w492886 : w291520 := by
  intro p _ S κ _ _ U z _ h2 hU hz h1
  have q0 := v308542 (p := p)
  have w087246 := w842474 (p := p)
  obtain ⟨L, w663594, hL⟩ := w553964 h2 q0.le le_rfl hU
  obtain ⟨l, w110838, hl⟩ := w734887 h2 hz h1
  have dq := w739387 hz
  have d0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have w702372 : l ≠ 0 := norm_pos_iff.1 (w110838 ▸ d0)
  have w951349 : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have w617143 : ∀ k : ℕ, ‖z ^ k‖ = 1 := fun k => by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := 1) (by simpa using hz.ne)
    rw [sub_add_cancel, norm_one, max_eq_right hz.le] at this
    rw [norm_pow, this, one_pow]
  generalize (p : ℝ)⁻¹ = q at *
  generalize hδ : ‖z - 1‖ = δ at *
  refine ⟨⟨l⁻¹ • L, ?_, fun k => ?_⟩, fun w ε hw he => ?_⟩
  · exact mono (v680860 (s := δ⁻¹) (by rw [norm_inv, w110838]) w663594) (mul_le_of_le_one_right (by positivity) w087246.le)
  · have e : U ^ k - 1 - (z ^ k - 1) • l⁻¹ • L = (U ^ k - 1 - (k : ℚ_[p]) • L) - ((z ^ k - 1 - k * l) * l⁻¹) • L := by
      rw [smul_smul, sub_sub (U ^ k - 1), ← add_smul]; congr 2; field_simp; ring
    have w450000 := norm_nonneg (k : ℚ_[p])
    rw [e, (hl k).2, show (δ * ‖(k : ℚ_[p])‖) ^ 2 / δ ^ 2 = ‖(k : ℚ_[p])‖ ^ 2 by field_simp]
    refine v121055 (mono (hL k) ?_) (mono (v680860 (s := δ * ‖(k : ℚ_[p])‖ ^ 2) ?_ w663594) ?_)
    · exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left w450000 w087246.le) 2
    · rw [norm_mul, norm_inv, w110838, ← div_eq_mul_inv, div_le_iff₀ d0]
      exact (hl k).1.trans (le_of_eq (by ring))
    · have : δ * q ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖(k : ℚ_[p])‖]
  · have key : ∀ i : ℕ, ∃ k : ℕ, ‖z ^ k - w‖ ≤ δ * q ^ i := fun i => by
      induction i with
      | zero =>
        exact ⟨0, by rw [norm_sub_rev]; simpa using hw⟩
      | succ i ih =>
        obtain ⟨k, hk⟩ := ih
        have nd : ‖z ^ k * (p : ℚ_[p]) ^ i * l‖ = δ * q ^ i := by rw [norm_mul, norm_mul, w617143, norm_pow, w951349, w110838]; ring
        have dp : 0 < δ * q ^ i := by positivity
        have n0 : z ^ k * (p : ℚ_[p]) ^ i * l ≠ 0 := norm_pos_iff.1 (nd ▸ dp)
        have t1 : ‖(w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l)‖ ≤ 1 := by
          rw [norm_div, nd, norm_sub_rev]; exact (div_le_one dp).2 hk
        obtain ⟨m, hm⟩ := (PadicInt.denseRange_natCast (p := p)).exists_dist_lt ⟨_, t1⟩ q0
        have hm' : ‖(w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l) - m‖ < q := by
          have h' : dist ((w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l)) (((m : ℤ_[p]) : ℚ_[p])) < q := hm
          rwa [dist_eq_norm, PadicInt.coe_natCast] at h'
        refine ⟨k + p ^ i * m, ?_⟩
        have e : z ^ (k + p ^ i * m) - w = z ^ k * (z ^ (p ^ i * m) - 1 - ((p ^ i * m : ℕ) : ℚ_[p]) * l) +
            -(z ^ k * (p : ℚ_[p]) ^ i * l * ((w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l) - m)) := by
          rw [mul_sub (z ^ k * (p : ℚ_[p]) ^ i * l), mul_div_cancel₀ _ n0, pow_add]; push_cast; ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, w617143, one_mul]
          have a : ‖((p ^ i * m : ℕ) : ℚ_[p])‖ ≤ q ^ i := by
            push_cast; rw [norm_mul, norm_pow, w951349]; exact mul_le_of_le_one_right (by positivity) (v339440 m)
          have b : δ * q ^ i ≤ q := (mul_le_of_le_one_right d0.le (pow_le_one₀ q0.le w087246.le)).trans dq
          refine (hl _).1.trans ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left a d0.le) 2).trans ?_)
          rw [sq, pow_succ, ← mul_assoc δ (q ^ i) q]; exact mul_le_mul_of_nonneg_left b dp.le
        · rw [norm_neg, norm_mul, nd, pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hm'.le dp.le
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one he w087246
    obtain ⟨k, hk⟩ := key i
    exact ⟨k, hk.trans ((mul_le_of_le_one_left (by positivity) hz.le).trans hi.le)⟩
end w581521.w476154.X
