module

public import P.M40823
public import P.M97037
public import P.M82639

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w740556

section w767405
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : v879065 A} (n : ℕ) {h : ℝ}

theorem w255613 (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (w066270 (1 + h) c n).w830936 F - (1 + h + 7 * c.w570589) * Real.log (n + 1) -
      n * (v908891 (1 + h) (v879065.v425603 A) c).w830936 F ≤
    (v908891 1 ((w643929 c n 1 h).up (-(w643929 c n 1 h).w464261 F)) (v879065.v425603 A)).w830936 F := by
  have h1 := w522004 F c n zero_le_one hh hc le_rfl
  have h2 := w105441 F c n zero_le_one hh hc
  rw [w941903, w066270]
  linarith

theorem w543866 (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (v908891 1 ((w643929 c n 1 h).up (-(w643929 c n 1 h).w464261 F)) (c.v563462 (h / (1 + h)))).w830936 F ≤
      (n + h / (1 + h)) * (v908891 (1 + h) (v879065.v425603 A) c).w830936 F +
      (v908891 (1 + h) (v879065.v425603 A) (c.v563462 0)).w830936 F / (1 + h) - (w066270 (1 + h) c n).w830936 F +
      (1 + 7 * (1 + h / (1 + h)) * c.w570589) * Real.log (n + 1) := by
  have hp : ∃ ω, (v879065.v425603 A).T ω ≠ 0 :=
    ⟨Classical.arbitrary A, fun e => by
      have := congrFun e fun _ => Classical.arbitrary A
      simp [v879065.v425603] at this
      exact one_ne_zero this⟩
  have h1 := w522004 F c n zero_le_one hh hc le_rfl
  have h2 := w503222 F 1 (w633121 c n (δ := 1) (h := h) hc hp 1) hp
    (w633121 c n hc hp 0)
  have h3 := w656205 F c n one_pos hh hc le_rfl
  have e : 1 / (1 + h) = 1 - h / (1 + h) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
  have e2 := div_eq_mul_one_div ((v908891 (1 + h) (v879065.v425603 A) (c.v563462 0)).w830936 F) (1 + h)
  rw [e] at h3 e2
  rw [w121034 F zero_le_one] at h2
  rw [w941903, w066270]
  linarith
end w767405

def w122031 (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def v952775 (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (w122031 σ b Ξ) / Ξ⌋₊

theorem w807149 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (w122031 σ b) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (h.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-b)
    (h.atTop_mul_const (by positivity : 0 < σ ^ 2 / 2)))).congr fun Ξ => ?_
  simp only [w122031]; ring

theorem w706083 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((v952775 σ b Ξ : ℝ) + 1) / Real.exp (w122031 σ b Ξ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Ξ : ℕ => 1 / (Ξ : ℝ) + 1 / Real.exp (w122031 σ b Ξ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (w807149 hσ b)))
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h0
  have hq := Real.exp_pos (w122031 σ b Ξ)
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ Real.exp (w122031 σ b Ξ) / Ξ)) hq.le).trans_eq ?_) le_rfl
  rw [div_right_comm, div_self hq.ne']

theorem w922882 (σ b : ℝ) {Ξ : ℕ} (w943557 : 0 < Ξ) :
    w122031 σ b Ξ - Real.log Ξ ≤ Real.log (v952775 σ b Ξ + 1) := by
  have w234234 : (0 : ℝ) < Ξ := Nat.cast_pos.2 w943557
  rw [← Real.log_exp (w122031 σ b Ξ), ← Real.log_div (Real.exp_pos _).ne' w234234.ne']
  exact Real.log_le_log (div_pos (Real.exp_pos _) w234234) (Nat.lt_floor_add_one _).le

variable {F : Flat} {I : Finset w656522} {x : w142571 w656522} {b ε : ℝ}

abbrev w694233 (I : Finset w656522) (x : w142571 w656522) (ε : ℝ) (Ξ j : ℕ) : v879065 (w731238 I j) :=
  (w928243 I j x).v563462 ((1 + ε) * Ξ)

theorem w289249 (Ξ j : ℕ) :
    w560616 F I x b ε Ξ j = (w643929 (w694233 I x ε Ξ j) (v952775 (w894781 I x) b Ξ) 1 ε).up
      (-(w643929 (w694233 I x ε Ξ j) (v952775 (w894781 I x) b Ξ) 1 ε).w464261 F) := by
  rw [w560616, w694233, mul_comm (1 + ε)]; rfl

theorem w051829 (hε : 0 ≤ ε) (Ξ : ℕ) :
    Tendsto (fun j => (w694233 I x ε Ξ j).w570589) v706521 (𝓝 0) :=
  (w308341 I x (mul_nonneg (by linarith) (Nat.cast_nonneg Ξ))).mono_left
    Nat.hyperfilter_le_atTop

variable (hF : F.w735106) (hx : x.v818032) (hσ : 0 < w894781 I x) (w573381 : w495768 F I x) (hε : 0 < ε)
include hF hx hσ w573381 hε

theorem w911747 {ϑ : ℝ} (h0 : 0 < ϑ) (w370961 : ϑ < 1 - w051151 (w894781 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
      (1 + ε) * (Real.log (v952775 (w894781 I x) b Ξ + 1) +
        v952775 (w894781 I x) b Ξ * (Ξ ^ 2 * w894781 I x ^ 2 / 2) + Real.log ϑ) ≤
        (w066270 (1 + ε) (w694233 I x ε Ξ j) (v952775 (w894781 I x) b Ξ)).w830936 F := by
  have hl : 0 < 1 + ε := by linarith
  have hd := w706083 hσ b
  filter_upwards [((w674534 _ b).sub hd).eventually_const_lt (by rwa [sub_zero]),
    hd.eventually_le_const one_pos] with Ξ h1 h2
  simp only [w122031] at h1 h2
  set ν := v952775 (w894781 I x) b Ξ
  set P := Real.exp (Ξ ^ 2 * w894781 I x ^ 2 / 2)
  have hQ : Real.exp (-(Ξ * b)) * P = Real.exp (Ξ ^ 2 * w894781 I x ^ 2 / 2 - Ξ * b) := by
    rw [← Real.exp_add]; ring_nf
  have w307765 := Real.exp_pos (Ξ ^ 2 * w894781 I x ^ 2 / 2 - Ξ * b)
  have w221587 : (0 : ℝ) ≤ (ν + 1) / Real.exp (Ξ ^ 2 * w894781 I x ^ 2 / 2 - Ξ * b) := by positivity
  obtain ⟨N, hN, hex⟩ := w116920 F v706521 (w333860 I) hl (w051829 hε.le Ξ)
    (w930101 hF hx w573381 hl (Nat.cast_nonneg Ξ))
    (w479561 hF hx w573381 hl (Nat.cast_nonneg Ξ) (-(Ξ * b))) ν
  have hle := w199817 (by linarith) (Real.exp_pos _) (Real.exp_pos _)
    (by rw [hQ]; rwa [div_le_one w307765] at h2) hex
  rw [hQ] at hle
  have hpos : 0 < ((ν : ℝ) + 1) * P ^ ν := by positivity
  filter_upwards [hN.eventually_const_lt ((mul_lt_mul_of_pos_left h1 hpos).trans_le hle)] with j hj
  have w742603 := (mul_pos hpos h0).trans hj
  have hT : (w066270 (1 + ε) (w694233 I x ε Ξ j) ν).T ≠ 0 := by
    intro e
    simp [w930260.ex, e] at w742603
  rw [w623490 F hT] at hj
  have := (Real.log_lt_iff_lt_exp (mul_pos hpos h0)).2 hj
  rw [Real.log_mul hpos.ne' h0.ne', Real.log_mul (Nat.cast_add_one_ne_zero ν)
    (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_pow, Real.log_exp] at this
  exact ((lt_div_iff₀' hl).1 this).le

theorem w940422 {ϑ m : ℝ} (h0 : 0 < ϑ) (w370961 : ϑ < 1 - w051151 (w894781 I x) b)
    (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
      m ≤ (v908891 1 (w560616 F I x b ε Ξ j) (v879065.v425603 _)).w830936 F := by
  filter_upwards [w911747 hF hx hσ w573381 hε h0 w370961] with Ξ w943557
  set ν := v952775 (w894781 I x) b Ξ
  have hr := w766370 hF hx w573381 (by linarith : 0 < 1 + ε) (Nat.cast_nonneg Ξ)
  have hg := ((tendsto_const_nhds (x := (1 + ε) * Real.log ϑ)).sub
    (((w051829 (I := I) (x := x) hε.le Ξ).const_mul 7).mul_const (Real.log (ν + 1)))).add
    (((tendsto_const_nhds (x := (1 + ε) * (Ξ ^ 2 * w894781 I x ^ 2 / 2))).sub hr).const_mul (ν : ℝ))
  simp only [mul_zero, zero_mul, sub_zero, sub_self, add_zero] at hg
  filter_upwards [hg.eventually_const_lt hm, w943557, w333860 I] with j h1 h2 h3
  have := w255613 F ν (c := w694233 I x ε Ξ j) hε.le (w381936 x)
  rw [← w289249 Ξ j] at this
  linarith

theorem w449431 : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
    (v908891 1 (w560616 F I x b ε Ξ j) ((w928243 I j x).v563462 (ε * Ξ))).w830936 F ≤
      ε * Ξ * b + ε * Real.log Ξ + C := by
  have ht := w298126 hσ b
  obtain ⟨ϑ, h0, w370961⟩ : ∃ ϑ, 0 < ϑ ∧ ϑ < 1 - w051151 (w894781 I x) b :=
    ⟨(1 - w051151 (w894781 I x) b) / 2, by linarith, by linarith⟩
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [w911747 hF hx hσ w573381 hε h0 w370961, eventually_gt_atTop 0] with Ξ w943557 w993585
  have w463900 := w922882 (w894781 I x) b w993585
  rw [w122031] at w463900
  have hε' := mul_le_mul_of_nonneg_left w463900 hε.le
  set ν := v952775 (w894781 I x) b Ξ
  have hl : 0 < 1 + ε := by linarith
  have h := (((w766370 hF hx w573381 hl (Nat.cast_nonneg Ξ)).const_mul (ν + ε / (1 + ε))).add
    ((w766370 hF hx w573381 hl le_rfl).div_const (1 + ε))).add
    (((w051829 (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).mul_const
      (Real.log (ν + 1)))
  simp at h
  have hK : ε / (1 + ε) * (1 + ε) * (Ξ ^ 2 * w894781 I x ^ 2 / 2) =
      ε * (Ξ ^ 2 * w894781 I x ^ 2 / 2) := by
    rw [div_mul_cancel₀ ε hl.ne']
  filter_upwards [h.eventually_lt_const (u := ε * Ξ * b + ε * Real.log Ξ +
    (1 - (1 + ε) * Real.log ϑ) + (1 + ε) * (Real.log (ν + 1) + ν * (Ξ ^ 2 * w894781 I x ^ 2 / 2) +
    Real.log ϑ) - Real.log (ν + 1)) (by linarith), w943557, w333860 I] with j h1 h2 h3
  have hk := w543866 F ν (c := w694233 I x ε Ξ j) hε.le (w381936 x)
  have e : (w694233 I x ε Ξ j).v563462 (ε / (1 + ε)) = (w928243 I j x).v563462 (ε * Ξ) := by
    rw [w429633]; congr 1; field_simp
  rw [← w289249 Ξ j, e, w429633, zero_mul] at hk
  linarith

end w357961.v174784.w740556
