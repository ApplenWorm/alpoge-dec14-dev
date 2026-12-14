module
public import P.M57805

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem w941081 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im = v ⬝ᵥ τ.map Complex.im *ᵥ v := by
  simp [dotProduct, mulVec, Complex.im_sum, Complex.mul_im]

private theorem w161067 (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    ‖exp (Real.pi * I * ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)))‖ =
      Real.exp (-(Real.pi * (v ⬝ᵥ τ.map Complex.im *ᵥ v))) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im]
  rw [w941081]
  ring

private def w512256 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private theorem w299218 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) :
    w659792 c n = fun j => ((w512256 c n j : ℝ) : ℂ) := by
  funext j
  simp [w659792, w512256]

private theorem w632444 (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) (n : Fin g → ℤ) :
    ‖w302433 M P τ c n‖ = ‖eval (w659792 c n) P‖ *
      Real.exp (-(Real.pi * (w512256 c n ⬝ᵥ τ.map Complex.im *ᵥ w512256 c n))) := by
  rw [w302433, norm_mul, Complex.exp_add, norm_mul, ← w161067 τ (w512256 c n),
    ← w299218]
  have h : ‖exp (2 * Real.pi * I * (w659792 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))‖ = 1 := by
    rw [Complex.norm_exp, w299218]
    simp [dotProduct, Complex.mul_re, Complex.re_sum, Complex.im_sum, Complex.div_re,
      Complex.div_im]
  rw [h, mul_one]

private def w400419 (t : ℝ) (m : ℤ) : ℝ :=
  (|(m : ℝ)| + 1) ^ 2 * Real.exp (-Real.pi * (t * (m : ℝ) ^ 2 - 2 * t * |(m : ℝ)|))

private theorem w071492 (t : ℝ) (m : ℤ) : 0 ≤ w400419 t m := by
  unfold w400419
  positivity

private theorem w629272 {t : ℝ} (ht : 0 < t) : Summable (w400419 t) := by
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound t ht 0
  have h1 := summable_pow_mul_jacobiTheta₂_term_bound t ht 1
  have h2 := summable_pow_mul_jacobiTheta₂_term_bound t ht 2
  refine ((h2.add (h1.mul_left 2)).add h0).congr fun m => ?_
  simp only [w400419, Int.cast_abs]
  ring

private theorem w430392 {β : ℤ → ℝ} (h0 : ∀ m, 0 ≤ β m) (hβ : Summable β) :
    Summable (fun n : Fin g → ℤ => ∏ i, β (n i)) ∧
      ∑' n : Fin g → ℤ, ∏ i, β (n i) ≤ (∑' m, β m) ^ g := by
  classical
  have key : ∀ s : Finset (Fin g → ℤ), ∑ n ∈ s, ∏ i, β (n i) ≤ (∑' m, β m) ^ g := by
    intro s
    set u : Finset ℤ := s.biUnion fun l => Finset.univ.image l
    have hs : s ⊆ Fintype.piFinset fun _ : Fin g => u := fun l hl =>
      Fintype.mem_piFinset.2 fun i =>
        Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    calc ∑ n ∈ s, ∏ i, β (n i)
        ≤ ∑ n ∈ Fintype.piFinset fun _ : Fin g => u, ∏ i, β (n i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => h0 _
      _ = ∏ _i : Fin g, ∑ m ∈ u, β m := (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _i : Fin g, ∑' m, β m :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => h0 _)
            fun _ _ => hβ.sum_le_tsum u fun _ _ => h0 _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ⟨summable_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => h0 _) key,
    Real.tsum_le_of_sum_le (fun _ => Finset.prod_nonneg fun _ _ => h0 _) key⟩

private theorem w981037 {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w700251 c₀ τ) (x : Fin g → ℝ) :
    c₀ ^ 2 * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  refine le_trans ?_ (hτ.2.2.1 x)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc₀.le
  exact mul_le_mul_of_nonneg_right (hτ.1 i) (sq_nonneg _)

private theorem w859170 {f : Fin g → ℝ} (hf : ∀ i, 1 ≤ f i) (j : Fin g) :
    f j ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  refine le_mul_of_one_le_right (by linarith [hf j]) ?_
  calc (1 : ℝ) = ∏ _i ∈ Finset.univ.erase j, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => hf i

private def w311060 {M : ℕ} (c : w935068 g M) (P : MvPolynomial (Fin g) ℂ) : Prop :=
  ∀ n : Fin g → ℤ, ‖eval (w659792 c n) P‖ ≤ ∏ i, (|(n i : ℝ)| + 1) ^ 2

private theorem w155530 {M : ℕ} (c : w935068 g M) (n : Fin g → ℤ) (i : Fin g) :
    |w512256 c n i| ≤ |(n i : ℝ)| + 1 ∧
      (n i : ℝ) ^ 2 - 2 * |(n i : ℝ)| ≤ w512256 c n i ^ 2 := by
  have ha0 : 0 ≤ ((c.1 i : ℕ) : ℝ) / M := by positivity
  have w350689 : ((c.1 i : ℕ) : ℝ) / M ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (c.1 i).isLt.le) (Nat.cast_nonneg M)
  set a := ((c.1 i : ℕ) : ℝ) / M
  have hr : w512256 c n i = (n i : ℝ) + a := rfl
  rw [hr]
  refine ⟨(abs_add_le _ _).trans (by rw [abs_of_nonneg ha0]; linarith), ?_⟩
  have h1 := neg_abs_le (n i : ℝ)
  have h2 : -|(n i : ℝ)| * a ≤ (n i : ℝ) * a := mul_le_mul_of_nonneg_right h1 ha0
  have h3 : |(n i : ℝ)| * a ≤ |(n i : ℝ)| := mul_le_of_le_one_right (abs_nonneg _) w350689
  nlinarith [sq_nonneg a]

private theorem w831100 {M : ℕ} (c : w935068 g M) : w311060 c 1 := by
  intro n
  rw [map_one, norm_one]
  calc (1 : ℝ) = ∏ _i : Fin g, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => by
      nlinarith [abs_nonneg (n i : ℝ)]

private theorem w133787 {M : ℕ} (c : w935068 g M) (j k : Fin g) :
    w311060 c (X j * X k) := by
  intro n
  have hf : ∀ i, 1 ≤ |(n i : ℝ)| + 1 := fun i => by linarith [abs_nonneg (n i : ℝ)]
  rw [map_mul, eval_X, eval_X, norm_mul, w299218, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Finset.prod_pow, sq]
  exact mul_le_mul ((w155530 c n j).1.trans (w859170 hf j))
    ((w155530 c n k).1.trans (w859170 hf k)) (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => by linarith [hf i])

private theorem w658486 {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w700251 c₀ τ) {c : w935068 g M} {P : MvPolynomial (Fin g) ℂ}
    (hP : w311060 c P) (n : Fin g → ℤ) :
    ‖w302433 M P τ c n‖ ≤ ∏ i, w400419 (c₀ ^ 2) (n i) := by
  rw [w632444]
  simp only [w400419]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  refine mul_le_mul (hP n) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (Finset.prod_nonneg fun i _ => by positivity)
  have h1 := w981037 hc₀ hτ (w512256 c n)
  have h2 : ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) ≤ ∑ i, w512256 c n i ^ 2 :=
    Finset.sum_le_sum fun i _ => (w155530 c n i).2
  have h3 : ∑ i, -Real.pi * (c₀ ^ 2 * (n i : ℝ) ^ 2 - 2 * c₀ ^ 2 * |(n i : ℝ)|) =
      -Real.pi * c₀ ^ 2 * ∑ i, ((n i : ℝ) ^ 2 - 2 * |(n i : ℝ)|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  have hπ := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg c₀)]

private theorem w672423 {c₀ : ℝ} (hc₀ : 0 < c₀) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w700251 c₀ τ) {c : w935068 g M}
    {P : MvPolynomial (Fin g) ℂ} (hP : w311060 c P) :
    Summable (w302433 M P τ c) ∧
      ‖w983426 M P τ c‖ ≤ (∑' m, w400419 (c₀ ^ 2) m) ^ g := by
  obtain ⟨hs, hle⟩ := w430392 (g := g) (w071492 (c₀ ^ 2))
    (w629272 (by positivity))
  have hn : Summable fun n => ‖w302433 M P τ c n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (w658486 hc₀ hτ hP) hs
  refine ⟨hn.of_norm, ?_⟩
  calc ‖w983426 M P τ c‖ ≤ ∑' n, ‖w302433 M P τ c n‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : Fin g → ℤ, ∏ i, w400419 (c₀ ^ 2) (n i) :=
      hn.tsum_le_tsum (w658486 hc₀ hτ hP) hs
    _ ≤ _ := hle

private theorem w128792 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {B : ℝ} (h : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [det_apply']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ Fintype.card ι)
    fun σ _ => ?_).trans_eq ?_)
  · rw [norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, norm_prod]
    calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : ι, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  · rw [Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem w790176 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    τ ∈ w069772 g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private theorem w717236 (w914449 : w889558) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (M : ℕ) : ∃ K : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      w700251 c₀ τ → ∀ f : Frame g M, ‖w593078 M τ f‖ ≤ K := by
  refine ⟨(Fintype.card (Option (w574215 g))).factorial *
    ((∑' m, w400419 (c₀ ^ 2) m) ^ g) ^ Fintype.card (Option (w574215 g)),
    fun τ hτ w418967 f => w128792 _ fun s t => ?_⟩
  cases t with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    rw [(w914449 g M τ (f s)).1]
    exact (w672423 hc₀ w418967 (w831100 _)).2
  | some p =>
    simp only [Matrix.of_apply, Option.elim_some]
    rw [(w914449 g M τ (f s)).2 (w790176 hτ) p]
    exact (w672423 hc₀ w418967 (w133787 _ _ _)).2

private theorem w919944 {M : ℕ} (hM : M ≠ 0) (l : ℤ) :
    ∑ b : Fin M, exp (2 * Real.pi * I * ((l : ℂ) * (((b : ℕ) : ℂ) / M))) =
      if (M : ℤ) ∣ l then (M : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp M hM
  set ζ := exp (2 * Real.pi * I / M) with w052822
  have h1 : ∀ b : ℕ, exp (2 * Real.pi * I * ((l : ℂ) * ((b : ℂ) / M))) = (ζ ^ l) ^ b := fun b => by
    rw [w052822, ← exp_int_mul, ← exp_nat_mul]
    congr 1
    ring
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range fun b => (ζ ^ l) ^ b]
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd l).2 h]
  · have h2 : (ζ ^ l) ^ M = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        hζ.pow_eq_one, _root_.one_zpow]
    rw [geom_sum_eq (mt (hζ.zpow_eq_one_iff_dvd l).1 h), h2, sub_self, zero_div]

private theorem w538698 {M : ℕ} (hM : M ≠ 0) (l : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, exp (2 * Real.pi * I * ∑ j, (l j : ℂ) * (((b j : ℕ) : ℂ) / M)) =
      if ∀ j, (M : ℤ) ∣ l j then (M : ℂ) ^ g else 0 := by
  simp only [Finset.mul_sum, Complex.exp_sum]
  rw [← Fintype.prod_sum fun j (b : Fin M) =>
    exp (2 * Real.pi * I * ((l j : ℂ) * (((b : ℕ) : ℂ) / M)))]
  simp only [w919944 hM]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem w789289 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hsum : ∀ c : w935068 g M, Summable (w302433 M 1 τ c)) :
    ∑ b : Fin g → Fin M, w983426 M 1 τ ((fun _ => ⟨0, hM⟩), b) =
      (M : ℂ) ^ g * ∑' k : Fin g → ℤ, exp (Real.pi * I *
        ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) := by
  set T : (Fin g → ℤ) → ℂ := fun n =>
    exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ))) with hT
  set F : (Fin g → ℤ) → ℂ := fun n =>
    if ∀ j, (M : ℤ) ∣ n j then (M : ℂ) ^ g * T n else 0 with hF
  have hi : Function.Injective fun (k : Fin g → ℤ) j => (M : ℤ) * k j := fun k k' h =>
    funext fun j => mul_left_cancel₀ (by exact_mod_cast hM.ne') (congrFun h j)
  have h1 : ∀ n, ∑ b : Fin g → Fin M, w302433 M 1 τ ((fun _ => ⟨0, hM⟩), b) n = F n := by
    intro n
    have e : ∀ b : Fin g → Fin M, w302433 M 1 τ ((fun _ => ⟨0, hM⟩), b) n =
        T n * exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M)) := by
      intro b
      have hs : w659792 ((fun _ => ⟨0, hM⟩), b) n = fun j => (n j : ℂ) := by
        funext j
        simp [w659792]
      simp only [w302433, hs, map_one, one_mul, hT, ← Complex.exp_add]
      simp [dotProduct]
    simp only [e, ← Finset.mul_sum, w538698 hM.ne' n, hF]
    split_ifs <;> ring
  have h2 : Function.support F ⊆ Set.range fun (k : Fin g → ℤ) j => (M : ℤ) * k j := by
    intro n hn
    have h : ∀ j, (M : ℤ) ∣ n j := by
      by_contra h
      exact hn (by simp [hF, h])
    choose k hk using h
    exact ⟨k, funext fun j => (hk j).symm⟩
  calc ∑ b : Fin g → Fin M, w983426 M 1 τ ((fun _ => ⟨0, hM⟩), b)
      = ∑' n, ∑ b : Fin g → Fin M, w302433 M 1 τ ((fun _ => ⟨0, hM⟩), b) n := by
        simp only [w983426]
        exact (Summable.tsum_finsetSum fun b _ => hsum _).symm
    _ = ∑' n, F n := tsum_congr h1
    _ = ∑' k : Fin g → ℤ, F fun j => (M : ℤ) * k j := (hi.tsum_eq h2).symm
    _ = ∑' k : Fin g → ℤ, (M : ℂ) ^ g * exp (Real.pi * I *
        ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) := by
        refine tsum_congr fun k => ?_
        have hd : ∀ j, (M : ℤ) ∣ (M : ℤ) * k j := fun j => Dvd.intro _ rfl
        simp only [hF, hd, implies_true, ↓reduceIte, hT]
        push_cast
        rfl
    _ = _ := tsum_mul_left

private theorem w425406 {c₀ : ℝ} (hc₀ : 0 < c₀) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (w418967 : w700251 c₀ τ) :
    w200927 c₀ (1 / c₀) (τ.map Complex.im) := by
  refine ⟨?_, fun i j => ?_, w418967.2.2.1, w418967.1⟩
  · ext i j
    simp [hτ.1.apply i j]
  · have h := w418967.2.1 i j
    simp only [Matrix.map_apply]
    rw [one_div_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
    exact h

private theorem w064334 (w914449 : w889558) (w886503 : w189456) {c₀ : ℝ}
    (hc₀ : 0 < c₀) : ∃ M₁ : ℕ, ∀ M : ℕ, 0 < M → M₁ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      w137641 τ → w700251 c₀ τ → ∃ c : w935068 g M, 1 / 2 ≤ ‖w667951 M τ c‖ := by
  obtain ⟨N₀, K, κ, hκ, hD⟩ := w886503 g 0 c₀ (1 / c₀) 0 hc₀
  have hlim : Tendsto (fun M : ℕ => K * Real.exp (-κ * M)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hκ))
    simpa using h.const_mul K
  have w000881 := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1
    (w000881.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop N₀))
  refine ⟨M₁, fun M hM w403393 τ hτ w418967 => ?_⟩
  obtain ⟨w740289, hN⟩ := hM₁ M w403393
  set Y := τ.map Complex.im
  obtain ⟨hs, hb⟩ := hD M hN Y (w425406 hc₀ hτ w418967) 0 (by simp) 1 (by simp)
  set D : (Fin g → ℤ) → ℝ := fun k =>
    ‖MvPolynomial.eval (fun i => (w362851 0 M k i : ℂ)) (1 : MvPolynomial (Fin g) ℂ)‖ *
      Real.exp (-Real.pi * (w362851 0 M k ⬝ᵥ Y *ᵥ w362851 0 M k)) with w134855
  set S : (Fin g → ℤ) → ℂ := fun k =>
    exp (Real.pi * I * ((fun j => (M : ℂ) * k j) ⬝ᵥ τ *ᵥ fun j => (M : ℂ) * k j)) with hS
  have hnorm : ∀ k, ‖S k‖ = D k := by
    intro k
    have e : (fun j => (M : ℂ) * k j) = fun j => ((w362851 0 M k j : ℝ) : ℂ) := by
      funext j
      simp [w362851]
    simp only [hS, w134855, e, w161067, map_one, norm_one, one_mul, neg_mul]
    rfl
  have w961691 : Summable S := Summable.of_norm (hs.congr fun k => (hnorm k).symm)
  have w919490 : ∀ k : Fin g → ℤ, ‖(if k = 0 then 0 else S k)‖ = if k = 0 then 0 else D k := by
    intro k
    split_ifs <;> simp [hnorm]
  have w547519 : ∀ k, 0 ≤ D k := fun k => by rw [← hnorm]; exact norm_nonneg _
  have w976400 : Summable fun k : Fin g → ℤ => ‖(if k = 0 then 0 else S k)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
    rw [w919490]
    split_ifs
    · exact w547519 k
    · exact le_rfl
  have hcoeff : ∑ m ∈ (1 : MvPolynomial (Fin g) ℂ).support, ‖(1 : MvPolynomial (Fin g) ℂ).coeff m‖
      = 1 := by
    rw [MvPolynomial.support_one]
    simp
  have hE : ‖∑' k : Fin g → ℤ, (if k = 0 then 0 else S k)‖ ≤ K * Real.exp (-κ * M) := by
    refine (norm_tsum_le_tsum_norm w976400).trans ?_
    simp only [w919490]
    refine hb.trans (le_of_eq ?_)
    rw [hcoeff]
    simp
  have hS0 : S 0 = 1 := by simp [hS]
  have hsum : ‖∑' k, S k‖ ≥ 1 / 2 := by
    rw [w961691.tsum_eq_add_tsum_ite 0, hS0]
    have := norm_sub_norm_le (1 : ℂ) (-∑' k : Fin g → ℤ, (if k = 0 then 0 else S k))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have w220495 : ∀ c : w935068 g M, Summable (w302433 M 1 τ c) := fun c =>
    (w672423 hc₀ w418967 (w831100 c)).1
  have hav := w789289 hM w220495
  have : Nonempty (Fin g → Fin M) := ⟨fun _ => ⟨0, hM⟩⟩
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt : ‖∑ b : Fin g → Fin M, w983426 M 1 τ ((fun _ => ⟨0, hM⟩), b)‖ <
      (M : ℝ) ^ g * (1 / 2) := by
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ b : Fin g → Fin M, ‖w983426 M 1 τ ((fun _ => ⟨0, hM⟩), b)‖
        < ∑ _b : Fin g → Fin M, (1 / 2 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => by
            rw [← (w914449 g M τ _).1]
            exact hcon _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  rw [hav, norm_mul, norm_pow, Complex.norm_natCast] at hlt
  have hMg : 0 < (M : ℝ) ^ g := by positivity
  nlinarith

theorem w378039 : w169880 := by
  intro w112325 hSA hSR w886503 w914449 g
  obtain ⟨c₀, hc₀, w418967⟩ := hSR g
  obtain ⟨M₁, hM₁⟩ := w064334 (g := g) w914449 w886503 hc₀
  refine ⟨2 * (M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h2 : 2 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have w403393 : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨K₃, hK₃⟩ := w717236 (g := g) w914449 hc₀ M
  refine ⟨max K₃ 0 * 2 ^ w277345 g, fun τ hτ f' => ?_⟩
  obtain ⟨γ, hγ, w932917⟩ := w418967 τ hτ
  obtain ⟨hunit, w278049, -⟩ := hSA g γ hγ τ hτ
  obtain ⟨σ, ζ, hζ, H⟩ := w112325 g M h2 hM γ hγ
  obtain ⟨h, hh, hθ, hW⟩ := H τ hτ
  obtain ⟨c, hc⟩ := hM₁ M hM w403393 _ w278049 w932917
  refine ⟨σ c, ?_⟩
  have w767044 : h ≠ 0 := by
    rintro rfl
    exact hunit.ne_zero (by rw [← hh]; simp)
  have w716797 := hW fun s => σ.symm (f' s)
  simp only [Equiv.apply_symm_apply] at w716797
  have w728137 : ‖∏ s, ζ (σ.symm (f' s))‖ = 1 := by
    rw [norm_prod]
    simp [hζ]
  have w858299 : ‖w593078 M (w078386 γ τ) fun s => σ.symm (f' s)‖ =
      ‖h‖ ^ w277345 g * ‖w593078 M τ f'‖ := by
    rw [w716797, norm_mul, norm_mul, norm_pow, w728137, mul_one]
  have w411047 : ‖w667951 M (w078386 γ τ) c‖ = ‖h‖ * ‖w667951 M τ (σ c)‖ := by
    rw [hθ c, norm_mul, norm_mul, hζ, mul_one]
  have hbound := hK₃ _ w278049 w932917 fun s => σ.symm (f' s)
  have hpos : 0 < ‖h‖ ^ w277345 g := pow_pos (norm_pos_iff.2 w767044) _
  have w313712 : 1 ≤ 2 ^ w277345 g *
      ‖w667951 M (w078386 γ τ) c‖ ^ w277345 g := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have key : ‖h‖ ^ w277345 g * ‖w593078 M τ f'‖ ≤
      ‖h‖ ^ w277345 g * (max K₃ 0 * 2 ^ w277345 g *
        ‖w667951 M τ (σ c)‖ ^ w277345 g) := by
    rw [← w858299]
    calc _ ≤ max K₃ 0 := hbound.trans (le_max_left _ _)
      _ = max K₃ 0 * 1 := (mul_one _).symm
      _ ≤ max K₃ 0 * (2 ^ w277345 g *
          ‖w667951 M (w078386 γ τ) c‖ ^ w277345 g) :=
        mul_le_mul_of_nonneg_left w313712 (le_max_right _ _)
      _ = _ := by
        rw [w411047, mul_pow]
        ring
  exact le_of_mul_le_mul_left key hpos

end w439130.w611278
