import P.M71913

namespace w242173.K

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem w340837 (s t : ℂ) : ex (s + t) = ex s * ex t := by
  unfold ex; rw [mul_add, exp_add]

theorem w340790 : ex 0 = 1 := by simp [ex]

theorem w384488 (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem w204903 (N : ℤ) : ex N = (-1 : ℂ) ^ N := by
  unfold ex; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem w347996 (N : ℤ) : ex (2 * N) = 1 := by
  unfold ex
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem w087220 {α : Type} (s : Finset α) (t : α → ℂ) :
    ex (∑ i ∈ s, t i) = ∏ i ∈ s, ex (t i) := by
  unfold ex; rw [Finset.mul_sum, exp_sum]

theorem w929164 (t : ℂ) : ‖ex t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp

theorem w617999 : Differentiable ℂ ex := by
  unfold ex; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem w523211 (a b : n → ℝ) : w040329 (a + b) = w040329 a + w040329 b := by
  funext i; simp [w040329]

omit [Fintype n] [DecidableEq n] in
theorem w972734 (a : n → ℝ) : w040329 (-a) = -w040329 a := by
  funext i; simp [w040329]

omit [Fintype n] [DecidableEq n] in
theorem w024670 (c : ℝ) (a : n → ℝ) : w040329 (c • a) = (c : ℂ) • w040329 a := by
  funext i; simp [w040329]

omit [DecidableEq n] in
theorem w256371 (a b : n → ℝ) : w040329 a ⬝ᵥ w040329 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [w040329, dotProduct]

omit [DecidableEq n] in
theorem w479325 (a b : V n) : w443008 Ω (a + b) = w443008 Ω a + w443008 Ω b := by
  simp only [w443008, Prod.fst_add, Prod.snd_add, w523211, mulVec_add]; abel

omit [DecidableEq n] in
theorem w212936 (a : V n) : w443008 Ω (-a) = -w443008 Ω a := by
  simp only [w443008, Prod.fst_neg, Prod.snd_neg, w972734, mulVec_neg]; abel

omit [DecidableEq n] in
theorem w371225 (c : ℝ) (a : V n) : w443008 Ω (c • a) = (c : ℂ) • w443008 Ω a := by
  simp only [w443008, Prod.smul_fst, Prod.smul_snd, w024670, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem w860235 (h : Ω.IsSymm) (x y : n → ℂ) : x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem w080561 (h : Ω.IsSymm) (a b : V n) :
    w040329 a.1 ⬝ᵥ w443008 Ω b = w040329 b.1 ⬝ᵥ w443008 Ω a + sym a b := by
  simp only [w443008, dotProduct_add, sym, w256371]
  rw [w860235 h (w040329 a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem w672494 (a b : V n) : sym b a = -sym a b := by
  simp only [sym]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem w753605 (a : V n) : sym a a = 0 := by
  simp only [sym]; rw [dotProduct_comm a.1]; ring

omit [DecidableEq n] in
theorem w288558 (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem w729545 (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem w767514 (c : ℝ) (a b : V n) : sym (c • a) b = c * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w314944 (c : ℝ) (a b : V n) : sym a (c • b) = c * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem w684247 (l l' : (n → ℤ) × (n → ℤ)) :
    sym (w502884 l) (w502884 l') = ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [sym, w502884, dotProduct]

omit [DecidableEq n] in
theorem w581028 (x : n → ℝ) (z : n → ℂ) : (w040329 x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [w040329, dotProduct]

omit [DecidableEq n] in
theorem w892125 (x : n → ℝ) : (fun i => ((Ω *ᵥ w040329 x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [w040329, mulVec, dotProduct]

omit [DecidableEq n] in
theorem w387840 (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    v384309 Ω (z + w443008 Ω (w502884 l)) =
      ex (-(w040329 (w502884 l).1 ⬝ᵥ (Ω *ᵥ w040329 (w502884 l).1 + 2 • z))) * v384309 Ω z := by
  unfold v384309
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← w340837]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + w040329 (w502884 l).1 := by
    funext i; simp [w040329, w502884]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ w040329 (w502884 l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [w040329, w502884, dotProduct]
  rw [e1]
  have w694113 : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (m i : ℂ)) + 2 • (z + w443008 Ω (w502884 l))) =
      (-(w040329 (w502884 l).1 ⬝ᵥ (Ω *ᵥ w040329 (w502884 l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + w040329 (w502884 l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + w040329 (w502884 l).1) + 2 • z)) + 2 * ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [w443008, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [w860235 h (w040329 (w502884 l).1) (fun i => (m i : ℂ))]
    ring
  rw [w694113, w340837, w347996, mul_one]

omit [DecidableEq n] in
theorem w056601 (z : n → ℂ) : v384309 Ω (-z) = v384309 Ω z := by
  unfold v384309
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem w305819 : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
  have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun l => (Real.exp_pos _).le) fun s => ?_
  set t : Finset ℤ := s.biUnion fun l => Finset.univ.image l with ht
  have hs : s ⊆ Fintype.piFinset fun _ : n => t := by
    intro l hl
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ l ∈ s, Real.exp (-∑ i, |(l i : ℝ)|)
      ≤ ∑ l ∈ Fintype.piFinset fun _ : n => t, Real.exp (-∑ i, |(l i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _i : n, ∑ k ∈ t, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

omit [DecidableEq n] in
theorem w054802 {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have w314287 : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have w575353 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, w575353.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have h2 : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ i, |x i| ≤ N * ‖x‖ := by
    calc ∑ i, |x i| ≤ ∑ _i : n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
      _ = Fintype.card n * ‖x‖ := by simp
      _ ≤ _ := by rw [hN]; nlinarith
  have h4 : (∑ i, |x i|) ^ 2 ≤ (N * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3 2
  calc c / N ^ 2 * (∑ i, |x i|) ^ 2 ≤ c / N ^ 2 * (N * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h2

omit [DecidableEq n] in
theorem w695008 (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem w803615 {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (w976298 : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = w040329 x := by funext i; simp [w040329, hx]
  rw [e, w929164, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (w040329 x ⬝ᵥ (Ω *ᵥ w040329 x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, w581028, w581028,
      w892125, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine w695008 _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact w695008 _ _ fun j => by simpa using w976298 i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := w695008 _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ (w040329 x ⬝ᵥ (Ω *ᵥ w040329 x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end w242173.K
