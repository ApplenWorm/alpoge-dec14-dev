module
public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278.w974276

open Matrix Complex MvPolynomial Filter Topology

def w191557 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) (y : ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ + Matrix.single j j ((y : ℂ) * I)

def w850889 {g M : ℕ} (j : Fin (g + 1)) (c : w935068 (g + 1) M) :
    w935068 g M :=
  (c.1 ∘ j.succAbove, c.2 ∘ j.succAbove)

def w774583 {g : ℕ} (j : Fin (g + 1)) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ.submatrix j.succAbove j.succAbove

theorem w106545 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (j : Fin g) {y : ℝ} (hy : 0 ≤ y) : w137641 (w191557 τ j y) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm w191557
    rw [Matrix.transpose_add, Matrix.transpose_single, hτ.1.eq]
  · have w428092 : (w191557 τ j y).map Complex.im = τ.map Complex.im + Matrix.single j j y := by
      ext a b
      simp only [w191557, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply,
        Complex.add_im]
      split_ifs <;> simp
    rw [w428092, ← Matrix.diagonal_single]
    refine hτ.2.add_posSemidef (Matrix.PosSemidef.diagonal fun i => ?_)
    by_cases h : i = j
    · subst h; simp [hy]
    · simp [h]

theorem w041438 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    τ ∈ w069772 g := by
  have w428092 : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext a b
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [w428092]
  exact hτ.2.add hτ.2

theorem w070031 {g : ℕ} (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M) (n : Fin g → ℤ) (j : Fin g) (y : ℝ) :
    w302433 M P (w191557 τ j y) c n =
      (Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℂ) *
        w302433 M P τ c n := by
  have key : w659792 c n ⬝ᵥ (w191557 τ j y) *ᵥ w659792 c n =
      w659792 c n ⬝ᵥ τ *ᵥ w659792 c n + (y : ℂ) * I * w659792 c n j ^ 2 := by
    simp only [w191557, Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp [Matrix.single_mulVec, dotProduct, Function.update_apply]
    ring
  have hu : w659792 c n j = (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    simp [w659792]
  unfold w302433
  rw [key, hu, Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem w613646 {g M : ℕ} (hM : 0 < M) (c : w935068 g M)
    (n : Fin g → ℤ) (j : Fin g) :
    (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 ↔ n j = 0 ∧ (c.1 j : ℕ) = 0 := by
  constructor
  · intro h
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt : ((c.1 j : ℕ) : ℝ) < M := by exact_mod_cast (c.1 j).isLt
    have h0 : (0 : ℝ) ≤ ((c.1 j : ℕ) : ℝ) := by positivity
    have h' : (n j : ℝ) * M + ((c.1 j : ℕ) : ℝ) = 0 := by
      field_simp at h
      linarith
    have hn1 : (n j : ℝ) ≤ 0 := by nlinarith
    have hn2 : (-1 : ℝ) < n j := by nlinarith
    have hn : n j = 0 := by
      have a1 : n j ≤ 0 := by exact_mod_cast hn1
      have a2 : -1 < n j := by exact_mod_cast hn2
      omega
    refine ⟨hn, ?_⟩
    rw [hn] at h'
    simp at h'
    exact_mod_cast h'
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem w543447 (hS : w414686) {g M : ℕ} (hM : 0 < M)
    (P : MvPolynomial (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (c : w935068 g M) (j : Fin g) :
    Tendsto (fun y : ℝ => w983426 M P (w191557 τ j y) c) atTop
      (𝓝 (∑' n : Fin g → ℤ,
        if n j = 0 ∧ (c.1 j : ℕ) = 0 then w302433 M P τ c n else 0)) := by
  obtain ⟨U, hU, b, hb, w700477⟩ := hS g M P τ (w041438 hτ)
  have w619907 : τ ∈ U := mem_of_mem_nhds hU
  show Tendsto (fun y : ℝ => ∑' n, w302433 M P (w191557 τ j y) c n) atTop _
  refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_) ?_
  · simp only [w070031]
    split_ifs with h
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 := (w613646 hM c n j).2 h
      simp only [h0]
      simp
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M ≠ 0 := fun h' =>
        h ((w613646 hM c n j).1 h')
      have hpos : 0 < Real.pi * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      have hlim : Tendsto (fun y : ℝ => Real.exp (-(Real.pi * y *
          ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2))) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
        refine this.congr (fun y => ?_)
        simp only [Function.comp_apply, id]
        ring_nf
      have := ((Complex.continuous_ofReal.tendsto 0).comp hlim).mul_const
        (w302433 M P τ c n)
      simpa using this
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy n
    rw [w070031, norm_mul]
    refine le_trans ?_ (w700477 τ w619907 c n)
    have h1 : ‖((Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℝ) : ℂ)‖
        ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      linarith
    calc _ ≤ 1 * ‖w302433 M P τ c n‖ := by gcongr
      _ = _ := one_mul _

theorem w715260 {g M : ℕ} (c : w935068 (g + 1) M) (j : Fin (g + 1))
    (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    w659792 c (Fin.insertNth j 0 n) = Fin.insertNth j 0 (w659792 (w850889 j c) n) := by
  funext i
  induction i using Fin.succAboveCases j with
  | x => simp [w659792, hc]
  | p k => simp [w659792, w850889]

theorem w993852 {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : w935068 (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    w302433 M 1 τ c (Fin.insertNth j 0 n) =
      w302433 M 1 (w774583 j τ) (w850889 j c) n := by
  set u := w659792 (w850889 j c) n with hu
  have h1 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ τ *ᵥ Fin.insertNth j 0 u =
      u ⬝ᵥ w774583 j τ *ᵥ u := by
    simp only [dotProduct, mulVec, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, mul_zero, zero_add, w774583, submatrix_apply]
  have h2 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ (fun i => ((c.2 i : ℕ) : ℂ) / M) =
      u ⬝ᵥ fun i => (((w850889 j c).2 i : ℕ) : ℂ) / M := by
    simp only [dotProduct, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, zero_add, w850889, Function.comp_apply]
  unfold w302433
  rw [w715260 c j hc n, ← hu, h1, h2]
  simp

theorem w255691 {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : w935068 (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) :
    (∑' n : Fin (g + 1) → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then w302433 M 1 τ c n else 0) =
      w983426 M 1 (w774583 j τ) (w850889 j c) := by
  have hinj : Function.Injective (fun n : Fin g → ℤ => (Fin.insertNth j 0 n : Fin (g + 1) → ℤ)) :=
    fun n m h => by simpa using congrArg (Fin.removeNth j) h
  rw [← hinj.tsum_eq]
  · unfold w983426
    congr 1
    funext n
    simp only [Fin.insertNth_apply_same, true_and, hc, ite_true]
    exact w993852 τ c j hc n
  · intro n hn
    have h0 : n j = 0 := by
      by_contra h
      exact hn (by simp [h])
    exact ⟨Fin.removeNth j n, by simp [← h0]⟩

theorem w142165 (hS : w414686)
    (hD : w889558) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (hτ : w137641 τ) (j : Fin (g + 1)) (c : w935068 (g + 1) M) :
    Tendsto (fun y : ℝ => w667951 M (w191557 τ j y) c) atTop
      (𝓝 (if (c.1 j : ℕ) = 0 then w667951 M (w774583 j τ) (w850889 j c) else 0)) := by
  have h := w543447 hS hM 1 hτ c j
  simp only [← (hD _ _ _ _).1] at h
  by_cases hc : (c.1 j : ℕ) = 0
  · simp only [hc, ↓reduceIte]
    rw [(hD _ _ _ _).1, ← w255691 τ c j hc]
    exact h
  · simp only [hc, ↓reduceIte]
    simpa [hc] using h

theorem w388780 (hS : w414686)
    (hD : w889558) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (j : Fin g) (f : Frame g M) :
    Tendsto (fun y : ℝ => w593078 M (w191557 τ j y) f) atTop (𝓝 0) := by
  classical
  set S : MvPolynomial (Fin g) ℂ → w935068 g M → ℂ := fun P c =>
    ∑' n : Fin g → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then w302433 M P τ c n else 0
      with w677583
  set A : Matrix (Option (w574215 g)) (Option (w574215 g)) ℂ :=
    Matrix.of fun s t => t.elim (S 1 (f s)) fun p => S (X p.1.1 * X p.1.2) (f s) with w948971
  have w671926 : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (some ⟨(j, j), le_rfl⟩)
    intro s
    simp only [w948971, Matrix.of_apply, Option.elim_some, w677583]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    split_ifs with h
    · simp [w302433, w659792, h.1, h.2]
    · rfl
  have w023342 : ∀ s t, Tendsto (fun y : ℝ => (Matrix.of fun s t : Option (w574215 g) =>
      t.elim (w667951 M (w191557 τ j y) (f s)) fun p =>
        w424508 M (w191557 τ j y) (f s) p) s t) atTop (𝓝 (A s t)) := by
    intro s t
    cases t with
    | none =>
      simp only [w948971, Matrix.of_apply, Option.elim_none]
      refine (w543447 hS hM 1 hτ (f s) j).congr' ?_
      filter_upwards with y
      exact ((hD g M _ (f s)).1).symm
    | some p =>
      simp only [w948971, Matrix.of_apply, Option.elim_some]
      refine (w543447 hS hM _ hτ (f s) j).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with y hy
      exact ((hD g M _ (f s)).2 (w041438 (w106545 hτ j hy)) p).symm
  rw [← w671926]
  simp only [w593078, Matrix.det_apply]
  refine tendsto_finsetSum _ fun e _ => ?_
  exact (tendsto_finsetProd _ fun i _ => w023342 (e i) i).const_smul _

def w143567 {g M : ℕ} (j : Fin (g + 1))
    (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M) (ζ : w935068 (g + 1) M → ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) : w935068 (g + 1) M ⊕ Frame (g + 1) M → ℂ :=
  Sum.elim (fun c => ζ c * if ((σ c).1 j : ℕ) = 0 then
    w667951 M τ' (w850889 j (σ c)) else 0) fun _ => 0

theorem w738901 (hS : w414686) (hD : w889558)
    {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : w137641 τ)
    (j : Fin (g + 1)) (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M)
    (ζ : w935068 (g + 1) M → ℂ)
    (G : MvPolynomial (w935068 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    Tendsto (fun y : ℝ => aeval (w923273 σ ζ (w191557 τ j y)) G) atTop
      (𝓝 (aeval (w143567 j σ ζ (w774583 j τ)) G)) := by
  have w573381 : Tendsto (fun y : ℝ => w923273 σ ζ (w191557 τ j y)) atTop
      (𝓝 (w143567 j σ ζ (w774583 j τ))) := by
    rw [tendsto_pi_nhds]
    rintro (c | f)
    · simp only [w923273, w143567, Sum.elim_inl]
      exact (w142165 hS hD hM hτ j (σ c)).const_mul (ζ c)
    · simp only [w923273, w143567, Sum.elim_inr]
      simpa using (w388780 hS hD hM hτ j (fun s => σ (f s))).const_mul
        (∏ s, ζ (f s))
  exact ((MvPolynomial.continuous_eval (p := G)).tendsto _).comp w573381

theorem w166554 {g : ℕ} (j : Fin (g + 1))
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : w137641 τ) : w137641 (w774583 j τ) := by
  refine ⟨hτ.1.submatrix _, ?_⟩
  have : (w774583 j τ).map Complex.im = (τ.map Complex.im).submatrix j.succAbove j.succAbove := by
    ext a b
    simp [w774583]
  rw [this]
  exact hτ.2.submatrix (Fin.succAbove_right_injective)

end w439130.w611278.w974276
