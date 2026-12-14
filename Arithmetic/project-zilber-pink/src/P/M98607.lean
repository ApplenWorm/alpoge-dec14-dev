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

private theorem w340869 (hF : F.w735106) (hδ : 0 ≤ δ) (Ξ j : ℕ) :
    ((w560616 F I x b ε Ξ j).v563462 δ).w464261 F = 0 := by
  rw [w242115 F hF hδ, w289249, w822542]; ring

private theorem w931307 (F : Flat) (I : Finset w656522) (x : w142571 w656522) (b ε δ : ℝ)
    (Ξ j : ℕ) [Nonempty (w731238 I j)] {u : v879065 (w731238 I j)} (hu : ∃ ω, u.T ω ≠ 0)
    (s : ℝ) :
    (v908891 s ((w560616 F I x b ε Ξ j).v563462 δ) u).T ≠ 0 :=
  w633121 ((w928243 I j x).v563462 (Ξ * (1 + ε))) _ (δ := 1) (h := ε) (w381936 x) hu s

private theorem w811511 (hF : F.w735106) (hδ : 0 ≤ δ) (b ε : ℝ) (Ξ : ℕ) {j : ℕ}
    [Nonempty (w731238 I j)] (s a : ℝ) :
    (v908891 s ((w560616 F I x b ε Ξ j).v563462 δ) ((w928243 I j x).v563462 a)).w830936 F ≤
      (v908891 s (v879065.v425603 _) ((w928243 I j x).v563462 a)).w830936 F := by
  have hu : ∃ ω, ((w928243 I j x).v563462 a).T ω ≠ 0 := w381936 x
  have h := w503222 F s (w931307 F I x b ε δ Ξ j hu s) hu
    (w931307 F I x b ε δ Ξ j w854155 0)
  rwa [w340869 hF hδ, add_zero] at h

theorem w125605 (hF : F.w735106) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((w560616 F I x b ε Ξ j).v563462 δ).w464261 F = 0 := w340869 hF hδ Ξ j

theorem w606605 (hε : 0 ≤ ε) (Ξ : ℕ) :
    ∀ᶠ j in atTop, (w560616 F I x b ε Ξ j).w570589 ≤ 2 + ε := by
  filter_upwards [(w308341 I x (a := Ξ * (1 + ε)) (by positivity)).eventually_lt_const
    one_pos, eventually_ge_atTop #I] with j hj hI
  have := w731238.v221347 hI
  exact (w838166 _ _ zero_le_one hε).trans (by linarith)

private theorem w498542 (hF : F.w735106) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ}
    [Nonempty (w731238 I j)] :
    (v908891 1 (w560616 F I x b ε Ξ j) (v879065.v425603 _)).w830936 F ≤
      (v908891 1 ((w560616 F I x b ε Ξ j).v563462 δ) (v879065.v425603 _)).w830936 F := by
  have hc := w853545 F (w931307 F I x b ε δ Ξ j w854155 0) 0 1 1 1
    ⟨hδ.1.le, hδ.2⟩
  have hs := w468552 F hF 1 hδ.1.le (w560616 F I x b ε Ξ j) (v879065.v425603 _)
  have h0 := w340869 (F := F) (I := I) (x := x) (b := b) (ε := ε) hF hδ.1.le Ξ j
  simp only [v879065.w464261, w644428, mul_one, mul_zero, zero_add, sub_mul, one_mul,
    sub_add_cancel] at hc hs h0
  nlinarith [hδ.1]

theorem w562128 (hF : F.w735106) (hx : w338030 I x) (hσ : 0 < w894781 I x) (w573381 : w495768 F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ}
    (hp : p < (1 - w051151 (w894781 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
      p ≤ (v908891 1 ((w560616 F I x b ε Ξ j).v563462 δ) (v879065.v425603 _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun Ξ => .of_forall fun j => hp0.trans (w930260.w068577 _ _ _)
  have hq : 0 < 1 - w051151 (w894781 I x) b := sub_pos.2 (w298126 hσ b)
  have hl : Real.log p / (1 + ε) < Real.log (1 - w051151 (w894781 I x) b) := by
    rw [div_lt_iff₀ (by linarith), mul_comm, ← Real.log_rpow hq]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, w038255, w342257⟩ := exists_between hl
  rw [div_lt_iff₀ (by linarith)] at w038255
  filter_upwards [w940422 hF hx.1.1 hσ w573381 hε (Real.exp_pos t)
    ((Real.lt_log_iff_exp_lt hq).1 w342257) (m := Real.log p) (by rw [Real.log_exp]; linarith)]
    with Ξ w943557
  filter_upwards [w943557, w333860 I] with j hj w713276
  rw [w623490 F (w931307 F I x b ε δ Ξ j w854155 1), div_one, ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hj.trans (w498542 hF hδ))

private theorem w875105 (hF : F.w735106) (hx : x.v818032) (hσ : 0 < w894781 I x) (w573381 : w495768 F I x)
    (hε : 0 < ε) (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
      (v908891 δ ((w560616 F I x b ε Ξ j).v563462 δ) ((w928243 I j x).v563462 y)).w830936 F ≤ m := by
  obtain ⟨C, hC⟩ := w449431 (b := b) hF hx hσ w573381 hε
  set η := (m - y * b) / 2 with hη
  have w458178 : 0 < η := by linarith
  have hg :
      Tendsto (fun Ξ : ℕ => y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) atTop (𝓝 0) :=
    by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (C / ε))).const_mul y
  have w800715 := (w766370 (I := I) hF hx w573381 hδ le_rfl).eventually
    (gt_mem_nhds (show δ * ((0 : ℝ) ^ 2 * w894781 I x ^ 2 / 2) < η by simpa using w458178))
  filter_upwards [hC, hg.eventually_lt_const w458178, eventually_ge_atTop ⌈y / (δ * ε)⌉₊,
    eventually_gt_atTop 0] with Ξ w943557 w831354 w186804 w993585
  filter_upwards [w943557, w800715, w333860 I] with j hj hl w713276
  have hD : 0 < δ * (ε * Ξ) := by positivity
  set θ := y / (δ * (ε * Ξ))
  have w663229 : θ ≤ 1 := by
    rw [div_le_one hD, ← mul_assoc]
    exact (div_le_iff₀' (by positivity)).1 (Nat.ceil_le.1 w186804)
  have w965683 : 0 ≤ θ := by positivity
  have hc := w853545 F (w931307 F I x b ε δ Ξ j (w381936 x) 0) δ δ 0
    (δ * (ε * Ξ)) ⟨w965683, w663229⟩
  rw [show (1 - θ) * δ + θ * δ = δ by ring, show (1 - θ) * 0 + θ * (δ * (ε * Ξ)) = y by
    rw [mul_zero, zero_add]; exact div_mul_cancel₀ y hD.ne'] at hc
  have hs := w468552 F hF 1 hδ.le (w560616 F I x b ε Ξ j) ((w928243 I j x).v563462 (ε * Ξ))
  rw [mul_one, w429633] at hs
  have h0 : _ ≤ η := (w811511 hF hδ.le b ε Ξ δ 0).trans (by simpa using hl.le)
  have hk : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) =
      y * b + y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹) := by
    simp only [θ]; field_simp; ring
  rw [hs] at hc
  have h2 := mul_nonneg w965683 w458178.le
  calc _ ≤ _ := hc
    _ ≤ (1 - θ) * η + θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 w663229))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hδ.le) w965683)
    _ ≤ m := by rw [hk]; linarith

theorem w451449 (hF : F.w735106) (hx : w338030 I x) (hσ : 0 < w894781 I x) (w573381 : w495768 F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ}
    (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
      (v908891 1 ((w560616 F I x b ε Ξ j).v563462 δ) (w928243 I j (w745815 x y))).ex F 1 ≤ p := by
  have hp0 : 0 < p := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, w304552⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * w894781 I x ^ 2 / (2 * δ) + 1
  have h0 : (1 - (0 : ℝ)) * m + 0 * K < Real.log p := by simpa using w304552
  have hf : Continuous fun θ : ℝ => (1 - θ) * m + θ * K := by fun_prop
  obtain ⟨θ, w145591, hθ⟩ := (hf.tendsto 0 |>.eventually (gt_mem_nhds h0) |>.filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ
  have hS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 : 0 < S := hδ.1.trans_le hS
  have hSK : S * ((y / S) ^ 2 * w894781 I x ^ 2 / 2) < K := by
    rw [show S * ((y / S) ^ 2 * w894781 I x ^ 2 / 2) = y ^ 2 * w894781 I x ^ 2 / (2 * S) by
      field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith [hδ.1]) (by linarith)).trans_lt
      (lt_add_one _)
  filter_upwards [w875105 hF hx.1.1 hσ w573381 hε hδ.1 hy0 hm1] with Ξ w943557
  filter_upwards [w943557, (w766370 hF hx.1.1 w573381 hS0 (div_nonneg hy0 hS0.le)).eventually
    (gt_mem_nhds hSK), w333860 I] with j hj hK w713276
  rw [show S * (y / S) = y by field_simp] at hK
  have hc := w853545 F (w931307 F I x b ε δ Ξ j (w381936 x) 0) δ S y y
    ⟨hθ.1.le, hθ.2⟩
  have w601357 : θ * ((1 - δ) / θ) = 1 - δ := mul_div_cancel₀ _ hθ.1.ne'
  rw [show (1 - θ) * δ + θ * S = 1 by simp only [S]; linear_combination w601357,
    show (1 - θ) * y + θ * y = y by ring] at hc
  have hr : _ ≤ K := (w811511 hF hδ.1.le b ε Ξ S y).trans hK.le
  refine (w930260.w671985.w222813 F (w264072 (v879065.w671985.v419109 _) (w810723 hx.1.1 hy0).1) one_pos).trans ?_
  rw [w623490 F (w931307 F I x b ε δ Ξ j (u := (w928243 I j x).v563462 y) (w381936 x) 1), div_one,
    ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hθ.2))
    (mul_le_mul_of_nonneg_left hr hθ.1.le)).trans w145591.le))

end w357961.v174784
