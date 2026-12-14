module

public import P.M40823
public import P.M42797
import P.M97905

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784
open w740556

variable {F : Flat} {I : Finset w656522} {x : w142571 w656522} {b ε δ : ℝ}

private theorem w340869 (hF : F.w735106) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((w560616 F I x b ε Ξ j).v563462 δ).w464261 F = 0 := by
  rw [w242115 F hF hδ, w289249, w822542, add_neg_cancel, mul_zero]

private theorem w931307 {Ξ j : ℕ} [Nonempty (w731238 I j)] {u : v879065 (w731238 I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (v908891 s ((w560616 F I x b ε Ξ j).v563462 δ) u).T ≠ 0 := by
  have h := w633121 (w694233 I x ε Ξ j) (v952775 (w894781 I x) b Ξ) (δ := 1) (h := ε) (w381936 x) hu s
  rw [w289249]
  exact h

private theorem w811511 (hF : F.w735106) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (w731238 I j)] (s a : ℝ) :
    (v908891 s ((w560616 F I x b ε Ξ j).v563462 δ) ((w928243 I j x).v563462 a)).w830936 F ≤
      (v908891 s (v879065.v425603 _) ((w928243 I j x).v563462 a)).w830936 F := by
  have h := w503222 F s (τ := (w560616 F I x b ε Ξ j).v563462 δ) (u := (w928243 I j x).v563462 a)
    (w931307 (w381936 x) s) (w381936 x) (w931307 w854155 0)
  rwa [w340869 hF hδ, add_zero] at h

theorem w125605 (hF : F.w735106) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((w560616 F I x b ε Ξ j).v563462 δ).w464261 F = 0 := w340869 hF hδ Ξ j

theorem w606605 (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (w560616 F I x b ε Ξ j).w570589 ≤ 2 + ε := by
  filter_upwards [(w308341 I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := w731238.v221347 h2
  have h3 := w838166 (w694233 I x ε Ξ j) (v952775 (w894781 I x) b Ξ) zero_le_one hε
  rw [w289249]
  exact h3.trans (by linarith)

private theorem w498542 (hF : F.w735106) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (w731238 I j)] :
    (v908891 1 (w560616 F I x b ε Ξ j) (v879065.v425603 _)).w830936 F ≤
      (v908891 1 ((w560616 F I x b ε Ξ j).v563462 δ) (v879065.v425603 _)).w830936 F := by
  have conv := w853545 F (w931307 (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (w854155 (A := w731238 I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := w468552 F hF 1 hδ.1.le (w560616 F I x b ε Ξ j) (v879065.v425603 _)
  have h0 : (v908891 0 ((w560616 F I x b ε Ξ j).v563462 δ) (v879065.v425603 _)).w830936 F = 0 := w340869 hF hδ.1.le Ξ j
  simp only [w644428, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem w562128 (hF : F.w735106) (hx : w338030 I x) (hσ : 0 < w894781 I x) (w573381 : w495768 F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - w051151 (w894781 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (v706521 : Filter ℕ), p ≤ (v908891 1 ((w560616 F I x b ε Ξ j).v563462 δ) (v879065.v425603 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (w930260.w068577 F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (w298126 hσ b)
  have w463900 : Real.log p / (1 + ε) < Real.log (1 - w051151 (w894781 I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, w038255, w342257⟩ := exists_between w463900
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [w940422 hF hx.1.1 hσ w573381 hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 w342257) hm] with Ξ w943557
  filter_upwards [w943557, w333860 I] with j h1 h2
  rw [w623490 F (w931307 w854155 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (w498542 hF hδ)

private theorem w875105 (hF : F.w735106) (hx : x.v818032) (hσ : 0 < w894781 I x) (w573381 : w495768 F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
      (v908891 δ ((w560616 F I x b ε Ξ j).v563462 δ) ((w928243 I j x).v563462 y)).w830936 F ≤ m := by
  obtain ⟨C, hC⟩ := w449431 (b := b) hF hx hσ w573381 hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have w463900 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have w784412 := (((w463900.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have w619423 := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, w784412, w619423, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have w663229 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((w766370 hF hx w573381 hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have w107972 : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, w333860 I, hlim.eventually_lt_const (u := m) (by simpa [w107972] using h2)]
    with j h5 w911673 h7
  have conv := w853545 F (w931307 (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (w381936 (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) w663229
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := w468552 F hF 1 hδ.le (w560616 F I x b ε Ξ j) ((w928243 I j x).v563462 (ε * Ξ))
  rw [mul_one, w429633] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (w811511 (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 w663229.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) w663229.1
  linarith

theorem w451449 (hF : F.w735106) (hx : w338030 I x) (hσ : 0 < w894781 I x) (w573381 : w495768 F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
      (v908891 1 ((w560616 F I x b ε Ξ j).v563462 δ) (w928243 I j (w745815 x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, w304552⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * w894781 I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, w070237, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using w304552)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have w386953 : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le w386953
  have w965006 := w766370 hF hx.1.1 w573381 hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at w965006
  have hlt : S * ((y / S) ^ 2 * w894781 I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * w894781 I x ^ 2 / 2) = y ^ 2 * w894781 I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * w894781 I x ^ 2 / 2) (by positivity) hδ.1 w386953
    linarith
  filter_upwards [w875105 hF hx.1.1 hσ w573381 hε hδ.1 hy0 hm1] with Ξ w943557
  filter_upwards [w943557, w333860 I, w965006.eventually_lt_const hlt] with j h1 h2 h3
  have conv := w853545 F (w931307 (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (w381936 (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have w305471 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have w278090 := mul_le_mul_of_nonneg_left ((w811511 (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (w930260.w671985.w222813 F (w264072 (v879065.w671985.v419109 _) (w810723 hx.1.1 hy0).1) one_pos).trans ?_
  rw [w623490 F (w931307 (by exact w381936 x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end w357961.v174784
