module
public import P.M12837
public import P.M82163
public import P.M51629
public import P.M59085
public import P.M29024
public import P.M68917

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {E₁ E₂ : w131897 → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem w804300 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : w849085 n A)
    (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : w369767 (v908891 E₁ E₂))
    (w309507 w175595 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, w849085 n (w309507 j)) (w277847 : ∀ j, w849085 n (w175595 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ)
    (w770969 : ∀ j m, ∀ μ ∈ v383305 p, C m μ < A m μ → w175595 j m μ + ρ j m μ ≤ w309507 j m μ)
    (w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, ρ j m μ ≤ t ∧ t ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), w584984 p δ' (w459643 p n A C ρ) U →
      ∀ s : OnePoint (ZMod p), dist ((w867630 S n N' U A C E₁ E₂).v892529 (v343061 (K := w702044 p) p s)) (w372404 S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * v376252 p n (A - C) (A - C)) + δ := by
  obtain ⟨w418024, hBA⟩ := hA.2.1
  have w262360 : 0 ≤ (w099946 p).real Set.univ := measureReal_nonneg
  have hK0 : 0 ≤ 2 * (p : ℝ) * w418024 + (p : ℝ) ^ 2 := by positivity
  have hD : 0 < (n : ℝ) * (2 * (p : ℝ) * w418024 + (p : ℝ) ^ 2) * (w099946 p).real Set.univ + 1 := by positivity
  refine ⟨min 1 (δ ^ 2 / ((n : ℝ) * (2 * (p : ℝ) * w418024 + (p : ℝ) ^ 2) * (w099946 p).real Set.univ + 1)),
    lt_min one_pos (by positivity), ?_⟩
  intro δ' w472162 w714458 ι _ U hU s
  have w059560 : δ' ≤ 1 := w714458.trans (min_le_left _ _)
  have w284668 := (le_div_iff₀ hD).1 (w714458.trans (min_le_right _ _))
  obtain ⟨hpos, hUI, hγ⟩ := w060847 (A := A) (C := C) (n := n) hU
  obtain ⟨w262958, w563258, hUc, -, w624315⟩ := hU
  have hφ := w191251 hC w262958 w563258 hpos hUc hAC
  have w423081 := (w334891 S hW hN' hE w262958 w563258 hUI (w781501 n U A C) hγ hφ).2.2.1 s
  have hu1 : (N'.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))
  have hsC := w631372 (n := n) w563258 hpos hUc hAC
  have e1 : (fun m μ => w098111 n U (w781501 n U A C) (w514563 n U A C) m μ + w626881 U (w781501 n U A C) m μ -
      (N'.card : ℝ≥0)⁻¹ * w626881 U (w781501 n U A C) m μ) =
      fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * w626881 U (w781501 n U A C) m μ := by
    funext m μ
    rw [hsC, tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu1)]
  have e2 : (fun m μ => w098111 n U (w781501 n U A C) (w514563 n U A C) m μ +
      (N'.card : ℝ≥0)⁻¹ * w626881 U (w781501 n U A C) m μ) =
      fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * w626881 U (w781501 n U A C) m μ := by
    funext m μ
    rw [hsC]
  unfold w867630
  rw [w423081, e1, e2]
  have htm : ∀ m, Measurable (w626881 U (w781501 n U A C) m) := w549638 w262958 _
  have w669565 : ∀ m μ, w626881 U (w781501 n U A C) m μ ≤ A m μ - C m μ := w139874 w563258 hpos
  have w784240 : ∀ m μ, μ ∉ v383305 p → w626881 U (w781501 n U A C) m μ = 0 :=
    fun m μ hμ => w939184 _ m fun i hi => hμ (hUI i hi)
  have w147913 : ∀ m, n ≤ m → w626881 U (w781501 n U A C) m = 0 := fun m hm => by
    funext μ
    simp [w626881, hγ m hm]
  have hA' := w924157.w569302 hA hC hAC htm w669565 w784240 w147913 (s := 1 - (N'.card : ℝ≥0)⁻¹) tsub_le_self
  have hC' := w924157.w569302 hA hC hAC htm w669565 w784240 w147913 hu1
  have hd := w514141 S hA' hC' hA hC hE s
  have w221899 : ∀ {a : ℕ → ℝ → ℝ≥0}, w849085 n a → ∀ i, w154282.w989057 (fun μ => (w883580.v036057 p (a i) μ : ℝ)) :=
    fun ha i => w154282.w398351 (ha.1 i) (fun μ _ => ha.2.1.choose_spec i μ)
  have w288625 : ∀ i, w154282.w989057 (fun μ => (w883580.v036057 p ((A - C) i) μ : ℝ)) :=
    fun i => w154282.w398351 ((hA.1 i).sub (hC.1 i)) (fun μ _ => tsub_le_self.trans (hBA i μ))
  have w167635 : ∀ i < n, w629832 p (w883580.v036057 p ((fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * w626881 U (w781501 n U A C) m μ) i))
        (w883580.v036057 p (A i)) +
      w629832 p (w883580.v036057 p ((fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * w626881 U (w781501 n U A C) m μ) i))
        (w883580.v036057 p (C i)) ≤
      2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 * w025060 p (w883580.v036057 p ((A - C) i)) (w883580.v036057 p ((A - C) i)) +
        δ' * (2 * (p : ℝ) * w418024 + (p : ℝ) ^ 2) * (w099946 p).real Set.univ := by
    intro i hi
    have w747348 := w924157.w241409 ((w221899 hA' i).v121055 (w221899 hA i))
    have w583709 := w924157.w241409 ((w221899 hC' i).v121055 (w221899 hC i))
    have w462446 := ((w288625 i).mul (w288625 i)).v305283 (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2)
    have w810668 : w154282.w989057 (fun _ : ℝ => δ' * (2 * (p : ℝ) * w418024 + (p : ℝ) ^ 2)) :=
      ⟨measurable_const, _, fun _ => le_abs_self _⟩
    simp only [w629832, w025060]
    rw [w154282.w966547 w747348 w583709]
    calc _ ≤ ∫ μ, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
            ((w883580.v036057 p ((A - C) i) μ : ℝ) * (w883580.v036057 p ((A - C) i) μ : ℝ)) +
            δ' * (2 * (p : ℝ) * w418024 + (p : ℝ) ^ 2)) ∂w099946 p := by
          refine integral_mono (w747348.add w583709).v425929 (w462446.add w810668).v425929 fun μ => ?_
          dsimp only
          by_cases hμ : μ ∈ v383305 p
          · simp only [w883580.v036057, Set.indicator_of_mem hμ]
            obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hUc.symm ▸ hμ : μ ∈ ⋃ i, U i)
            have hμ0 := hpos j μ hj
            have hμp := (w150995 hW hμ).2
            have hCA := (hAC i μ hμ).1
            have hw : ((A i μ : ℝ) - C i μ) / μ - δ' ≤ (w781501 n U A C i j : ℝ) := by
              rcases le_or_gt (((A i μ : ℝ) - C i μ) / μ - δ') 0 with h | h
              · exact h.trans (NNReal.coe_nonneg _)
              · refine Real.toNNReal_le_iff_le_coe.1 ?_
                unfold w781501
                simp only [hi, ↓reduceIte]
                have : Nonempty (U j) := ⟨⟨μ, hj⟩⟩
                refine le_ciInf fun x => ?_
                have hx := x.2
                have w693569 := hUI j hx
                have hx0 := hpos j x hx
                have ho := w624315 (Sum.inl ⟨i, hi⟩) j μ hj x hx
                simp only [w459643, Sum.elim_inl, Set.indicator_of_mem hμ, Set.indicator_of_mem w693569] at ho
                rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div, NNReal.coe_sub (hAC i x w693569).1,
                  Real.coe_toNNReal _ hx0.le]
                have := (abs_le.1 ho).2
                linarith
            have w017272 : ((A i μ : ℝ) - C i μ) - (w781501 n U A C i j : ℝ) * μ ≤ δ' * μ := by
              have := mul_le_mul_of_nonneg_right hw hμ0.le
              rw [sub_mul, div_mul_cancel₀ _ hμ0.ne'] at this
              linarith
            have ht : (w626881 U (w781501 n U A C) i μ : ℝ) = (w781501 n U A C i j : ℝ) * μ := by
              rw [w935134 w563258 _ _ hj, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
            have w040674 : (w626881 U (w781501 n U A C) i μ : ℝ) ≤ (A i μ : ℝ) - C i μ := by
              have := NNReal.coe_le_coe.2 (w669565 i μ)
              rwa [NNReal.coe_sub hCA] at this
            have hq := w924157.w540897 (u := ((N'.card : ℝ))⁻¹) (τ := (A i μ : ℝ) - C i μ)
              (t := (w626881 U (w781501 n U A C) i μ : ℝ)) (μ := μ) (B := w418024) (P := p) (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))) (NNReal.coe_nonneg _) w040674 (by rw [ht]; exact w017272) w472162.le w059560 hμp.le
              hμ0.le (by have := hBA i μ; have := NNReal.coe_nonneg (C i μ); push_cast at *; linarith)
            have c2 : ((A - C) i μ : ℝ) = (A i μ : ℝ) - C i μ := NNReal.coe_sub hCA
            rw [c2, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hu1, NNReal.coe_one,
              NNReal.coe_inv, NNReal.coe_natCast]
            calc _ = ((w626881 U (w781501 n U A C) i μ : ℝ) - ((N'.card : ℝ))⁻¹ * w626881 U (w781501 n U A C) i μ -
                  ((A i μ : ℝ) - C i μ)) ^ 2 + (((N'.card : ℝ))⁻¹ * w626881 U (w781501 n U A C) i μ) ^ 2 := by ring
              _ ≤ _ := hq
              _ = _ := by ring
          · simp only [w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, mul_zero, zero_add]
            norm_num
            positivity
      _ = _ := by
          rw [integral_add w462446.v425929 w810668.v425929, integral_const_mul, integral_const, smul_eq_mul]
          ring
  have hG : 0 ≤ v376252 p n (A - C) (A - C) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun μ => by positivity
  have hsq : dist (w372404 S n (fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * w626881 U (w781501 n U A C) m μ)
      (fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * w626881 U (w781501 n U A C) m μ) E₁ E₂ s)
      (w372404 S n A C E₁ E₂ s) ^ 2 ≤ 2 * ((N'.card : ℝ))⁻¹ ^ 2 * v376252 p n (A - C) (A - C) + δ ^ 2 := by
    rw [hd]
    unfold w521941 v376252
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ i ∈ Finset.range n, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
          w025060 p (w883580.v036057 p ((A - C) i)) (w883580.v036057 p ((A - C) i)) +
          δ' * (2 * (p : ℝ) * w418024 + (p : ℝ) ^ 2) * (w099946 p).real Set.univ) :=
          Finset.sum_le_sum fun i hi => w167635 i (Finset.mem_range.1 hi)
      _ = 2 * ((N'.card : ℝ))⁻¹ ^ 2 * ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p ((A - C) i)) (w883580.v036057 p ((A - C) i)) +
          n * (δ' * (2 * (p : ℝ) * w418024 + (p : ℝ) ^ 2) * (w099946 p).real Set.univ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := by
          have h0 : 0 ≤ (n : ℝ) * (2 * (p : ℝ) * w418024 + (p : ℝ) ^ 2) * (w099946 p).real Set.univ := by positivity
          nlinarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * v376252 p n (A - C) (A - C))
  have w532320 : 0 ≤ ((N'.card : ℝ))⁻¹ := by positivity
  have w966046 : 0 ≤ ((N'.card : ℝ))⁻¹ * √(2 * v376252 p n (A - C) (A - C)) + δ := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg w966046 two_ne_zero).1 (hsq.trans ?_)
  have e : (((N'.card : ℝ))⁻¹ * √(2 * v376252 p n (A - C) (A - C)) + δ) ^ 2 =
      ((N'.card : ℝ))⁻¹ ^ 2 * √(2 * v376252 p n (A - C) (A - C)) ^ 2 +
        2 * (((N'.card : ℝ))⁻¹ * √(2 * v376252 p n (A - C) (A - C))) * δ + δ ^ 2 := by ring
  rw [e, hs]
  nlinarith [mul_nonneg (mul_nonneg w532320 (Real.sqrt_nonneg (2 * v376252 p n (A - C) (A - C)))) hδ.le]

theorem w736604 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : w849085 n A)
    (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : w369767 (v908891 E₁ E₂))
    (w309507 w175595 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, w849085 n (w309507 j)) (w277847 : ∀ j, w849085 n (w175595 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ)
    (w770969 : ∀ j m, ∀ μ ∈ v383305 p, C m μ < A m μ → w175595 j m μ + ρ j m μ ≤ w309507 j m μ)
    (w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, ρ j m μ ≤ t ∧ t ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), w584984 p δ' (w459643 p n A C ρ) U →
      ∀ B : w036615, -v296260 p n A - v296260 p n C - δ ≤ w530770 (w628217.w220534 _ (B.v480196 W)) (w867630 S n N' U A C E₁ E₂) := by
  refine ⟨1, one_pos, fun δ' w472162 _ ι _ U hU B => ?_⟩
  obtain ⟨hpos, hUI, hγ⟩ := w060847 (A := A) (C := C) (n := n) hU
  have hφ := w191251 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have w833458 : ∀ (a c : ℕ → ℝ → ℝ≥0), w849085 n a → w849085 n c → ∀ w : OnePoint (ZMod p),
      -(v296260 p n a + v296260 p n c) ≤ w530770 (w372404 S n a c E₁ E₂ w) (B.v480196 W) := by
    intro a c ha hc w
    rw [w883580.Cone.w569116.w093467]
    have := w135128 S (w883580.Cone.w569116.w560091 ha hc) (w883580.Cone.w569116.w487789 hE w) B
    simpa [Fin.sum_univ_two] using this
  have w347990 : ∀ V : Set ℝ, MeasurableSet V → ∀ b : ℝ≥0, (∀ μ, w868153 V μ ≤ b) → ∀ m, m < n →
      -(v296260 p n (w398937 (m + 1) (w868153 V)) + v296260 p n (w398937 m (w868153 V))) ≤
        w530770 (w628217.w220534 _ (B.v480196 W)) (w045069 S n N' V m E₁ E₂) := by
    intro V hV b hb m hm
    have hgm : Measurable (w868153 V) := Measurable.indicator measurable_real_toNNReal hV
    have ha : w849085 n (w398937 (m + 1) (w868153 V)) := w924157.w447364 (by omega) hgm hb
    have hc : w849085 n (w398937 m (w868153 V)) := w924157.w447364 (by omega) hgm hb
    have hk : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
    unfold w045069
    rw [w659468]
    have hg := w618355 N' (fun v => w372404 S n (w398937 (m + 1) (w868153 V)) (w398937 m (w868153 V)) E₁ E₂ v) (B.v480196 W)
    have hs := Finset.sum_le_sum fun w (_ : w ∈ N') => w833458 _ _ ha hc w
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hinv : (((N'.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N'.card : ℝ)⁻¹ := by push_cast; rfl
    rw [hinv, le_inv_mul_iff₀ hk]
    linarith
  unfold w867630 w813137
  set γ := w781501 n U A C with w228540
  set φ := w514563 n U A C with w121837
  choose lo w971163 w274091 using hU.2.2.2.1
  have hgb : ∀ i, ∀ μ, w868153 (U i) μ ≤ ((1 + δ') * lo i).toNNReal := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · simp only [w868153, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (w274091 i hμ).2
    · simp [w868153, Set.indicator_of_notMem hμ]
  have w749115 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      (v296260 p n (w398937 (q.1 + 1) (w868153 (U q.2))) + v296260 p n (w398937 q.1 (w868153 (U q.2)))) +
      (v296260 p n φ + v296260 p n φ) ≤ v296260 p n A + v296260 p n C := by
    have w732516 : ∀ i, w883580.v036057 p (w868153 (U i)) = w868153 (U i) := by
      intro i
      funext μ
      by_cases hμ : μ ∈ U i
      · simp [w883580.v036057, Set.indicator_of_mem (hUI i hμ)]
      · by_cases h2 : μ ∈ v383305 p <;> simp [w883580.v036057, h2, w868153, Set.indicator_of_notMem hμ]
    have w810971 : ∀ k, k ≤ n → ∀ x : ℝ, ∑ j ∈ Finset.range n, (if j < k then x else 0) = k * x := by
      intro k hk x
      rw [← Finset.sum_filter, show (Finset.range n).filter (· < k) = Finset.range k by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega]
      simp
    have w145528 : ∀ i, w485894 p (w868153 (U i)) := fun i =>
      ⟨Measurable.indicator measurable_real_toNNReal (hU.1 i), ⟨_, by rintro _ ⟨x, -, rfl⟩; exact hgb i x⟩⟩
    obtain ⟨w418024, hBA⟩ := hA.2.1
    have w239805 : ∀ m μ, w626881 U γ m μ ≤ A m μ := fun m μ =>
      (w139874 (n := n) hU.2.1 hpos m μ).trans tsub_le_self
    have w076551 : ∀ m, w485894 p (w626881 U γ m) := fun m =>
      ⟨w549638 hU.1 γ m, ⟨w418024, by rintro _ ⟨x, -, rfl⟩; exact (w239805 m x).trans (hBA m x)⟩⟩
    have w459039 : ∀ i k, k ≤ n → v296260 p n (w398937 k (w868153 (U i))) = k * w254600 p (w868153 (U i)) := by
      intro i k hk
      unfold v296260
      rw [← w810971 k hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold w398937
      split_ifs
      · rw [w732516 i]
      · simp [w883580.v036057, w254600]
    have w931733 : ∀ m, w254600 p (w626881 U γ m) = ∑ i, (γ m i : ℝ) * w254600 p (w868153 (U i)) := by
      intro m
      unfold w254600 w626881
      push_cast
      rw [integral_finsetSum _ fun i _ => (w698045 (w145528 i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have w367924 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        (v296260 p n (w398937 (q.1 + 1) (w868153 (U q.2))) + v296260 p n (w398937 q.1 (w868153 (U q.2)))) =
        ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * w254600 p (w626881 U γ m) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [w931733, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w459039 i (m + 1) (by omega), w459039 i m (by omega)]
      push_cast
      ring
    have w421781 : ∀ j, w254600 p (w883580.v036057 p (C j)) = w254600 p (w883580.v036057 p (φ j)) +
        ∑ m ∈ (Finset.range n).filter (j < ·), w254600 p (w626881 U γ m) := by
      intro j
      have w167635 : ∀ μ, (w883580.v036057 p (C j) μ : ℝ) =
          w883580.v036057 p (φ j) μ + ∑ m ∈ (Finset.range n).filter (j < ·), (w626881 U γ m μ : ℝ) := by
        intro μ
        by_cases hμ : μ ∈ v383305 p
        · simp only [w883580.v036057, Set.indicator_of_mem hμ]
          rw [← w631372 (n := n) hU.2.1 hpos hU.2.2.1 hAC j μ]
          simp only [w098111, NNReal.coe_add, NNReal.coe_sum]
          rfl
        · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
          simp [w883580.v036057, Set.indicator_of_notMem hμ, w939184 _ _ hμ']
      unfold w254600
      simp_rw [w167635]
      rw [integral_add (w698045 (w924157.w945975 hφ j))
          (integrable_finsetSum _ fun m _ => w698045 (w076551 m)),
        integral_finsetSum _ fun m _ => w698045 (w076551 m)]
    have w255218 : ∀ j, w254600 p (w883580.v036057 p (C j)) + w254600 p (w626881 U γ j) ≤ w254600 p (w883580.v036057 p (A j)) := by
      intro j
      unfold w254600
      rw [← integral_add (w698045 (w924157.w945975 hC j)) (w698045 (w076551 j))]
      refine integral_mono ((w698045 (w924157.w945975 hC j)).add (w698045 (w076551 j)))
        (w698045 (w924157.w945975 hA j)) fun μ => ?_
      by_cases hμ : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem hμ]
        have h1 := w139874 (n := n) (A := A) (C := C) hU.2.1 hpos j μ
        have h2 := (hAC j μ hμ).1
        have h3 : C j μ + w626881 U γ j μ ≤ A j μ :=
          calc C j μ + w626881 U γ j μ ≤ C j μ + (A j μ - C j μ) := add_le_add_right h1 _
            _ = A j μ := add_tsub_cancel_of_le h2
        exact_mod_cast h3
      · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
        simp [w883580.v036057, Set.indicator_of_notMem hμ, w939184 _ _ hμ']
    have w590838 : ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), w254600 p (w626881 U γ m) =
        ∑ m ∈ Finset.range n, (m : ℝ) * w254600 p (w626881 U γ m) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m hm => w810971 m (Finset.mem_range.1 hm).le _
    have w584886 : v296260 p n φ = v296260 p n C - ∑ m ∈ Finset.range n, (m : ℝ) * w254600 p (w626881 U γ m) := by
      unfold v296260
      rw [← w590838, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [w421781 j]; ring
    have w106705 : v296260 p n C + ∑ m ∈ Finset.range n, w254600 p (w626881 U γ m) ≤ v296260 p n A := by
      unfold v296260
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => w255218 j
    have hsplit : ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * w254600 p (w626881 U γ m) =
        2 * ∑ m ∈ Finset.range n, (m : ℝ) * w254600 p (w626881 U γ m) +
          ∑ m ∈ Finset.range n, w254600 p (w626881 U γ m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [w367924, hsplit, w584886]
    linarith
  have h1 := w828581 (w628217.w220534 _ (B.v480196 W))
    (w381257 (Finset.range n ×ˢ Finset.univ) fun q : ℕ × ι => γ q.1 q.2 • w045069 S n N' (U q.2) q.1 E₁ E₂)
    (w628217.w220534 _ (w372404 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))))
  have h2 := w667358 (w628217.w220534 _ (B.v480196 W)) (Finset.range n ×ˢ Finset.univ)
    fun q : ℕ × ι => γ q.1 q.2 • w045069 S n N' (U q.2) q.1 E₁ E₂
  simp only [w659468] at h2
  rw [w628217.w528445] at h1
  have h3 := w833458 φ φ hφ hφ ((0 : ZMod p) : OnePoint (ZMod p))
  rw [w044525] at h3
  have h4 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      -(v296260 p n (w398937 (q.1 + 1) (w868153 (U q.2))) + v296260 p n (w398937 q.1 (w868153 (U q.2)))) ≤
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        w530770 (w628217.w220534 _ (B.v480196 W)) (w045069 S n N' (U q.2) q.1 E₁ E₂) :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (w347990 (U q.2) (hU.1 q.2) _ (hgb q.2) q.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1)) (NNReal.coe_nonneg _)
  simp only [mul_neg, Finset.sum_neg_distrib] at h4
  linarith

end w883580.Cone.w307353
