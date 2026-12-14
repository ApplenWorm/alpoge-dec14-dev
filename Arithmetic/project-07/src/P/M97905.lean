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
  have h2 := w105441 F c n zero_le_one hh hc
  have h3 := w522004 F c n zero_le_one hh hc le_rfl
  rw [w941903, w066270]
  linarith

theorem w543866 (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (v908891 1 ((w643929 c n 1 h).up (-(w643929 c n 1 h).w464261 F)) (c.v563462 (h / (1 + h)))).w830936 F ≤
      (n + h / (1 + h)) * (v908891 (1 + h) (v879065.v425603 A) c).w830936 F +
      (v908891 (1 + h) (v879065.v425603 A) (c.v563462 0)).w830936 F / (1 + h) - (w066270 (1 + h) c n).w830936 F +
      (1 + 7 * (1 + h / (1 + h)) * c.w570589) * Real.log (n + 1) := by
  have h1 := w503222 F 1 (w633121 c n hc w854155 1 (δ := 1) (h := h)) w854155
    (w633121 c n hc w854155 0)
  have h3 := w522004 F c n zero_le_one hh hc le_rfl
  have h4 := w656205 F c n one_pos hh hc le_rfl
  rw [w121034 F zero_le_one] at h1
  rw [w941903, w066270]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (v908891 (1 + h) (v879065.v425603 A) c).w830936 F
  set P₀ := (v908891 (1 + h) (v879065.v425603 A) (c.v563462 0)).w830936 F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.w570589 * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.w570589 * ν := by
    field_simp
    ring
  linarith
end w767405

def w122031 (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def v952775 (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (w122031 σ b Ξ) / Ξ⌋₊

theorem w807149 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (w122031 σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [w122031]
  ring

theorem w706083 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((v952775 σ b Ξ : ℝ) + 1) / Real.exp (w122031 σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (w807149 hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (v952775 σ b Ξ : ℝ) ≤ Real.exp (w122031 σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem w922882 (σ b : ℝ) {Ξ : ℕ} (w943557 : 0 < Ξ) : w122031 σ b Ξ - Real.log Ξ ≤ Real.log (v952775 σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (w122031 σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset w656522} {x : w142571 w656522} {b ε : ℝ}

abbrev w694233 (I : Finset w656522) (x : w142571 w656522) (ε : ℝ) (Ξ j : ℕ) : v879065 (w731238 I j) :=
  (w928243 I j x).v563462 ((1 + ε) * Ξ)

theorem w289249 (Ξ j : ℕ) : w560616 F I x b ε Ξ j = (w643929 (w694233 I x ε Ξ j) (v952775 (w894781 I x) b Ξ) 1 ε).up
    (-(w643929 (w694233 I x ε Ξ j) (v952775 (w894781 I x) b Ξ) 1 ε).w464261 F) := by
  rw [w694233, mul_comm]
  rfl

theorem w051829 (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j => (w694233 I x ε Ξ j).w570589) v706521 (𝓝 0) :=
  (w308341 I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.w735106) (hx : x.v818032) (hσ : 0 < w894781 I x) (w573381 : w495768 F I x) (hε : 0 < ε)
include hF hx hσ w573381 hε

theorem w911747 {ϑ : ℝ} (h0 : 0 < ϑ) (w370961 : ϑ < 1 - w051151 (w894781 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
      (1 + ε) * (Real.log (v952775 (w894781 I x) b Ξ + 1) + v952775 (w894781 I x) b Ξ * (Ξ ^ 2 * w894781 I x ^ 2 / 2) + Real.log ϑ) ≤
        (w066270 (1 + ε) (w694233 I x ε Ξ j) (v952775 (w894781 I x) b Ξ)).w830936 F := by
  have hl : 0 < 1 + ε := by positivity
  have w157548 := w706083 hσ b
  have hlim := (w674534 (w894781 I x) b).sub w157548
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt w370961, w157548.eventually_le_const one_pos] with Ξ h1 h2
  have hT := w479561 hF hx w573381 hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, w354342⟩ := w116920 F v706521 (w333860 I) hl (w051829 hε.le Ξ)
    (w930101 hF hx w573381 hl Ξ.cast_nonneg) hT (v952775 (w894781 I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * w894781 I x ^ 2 / 2) = Real.exp (w122031 (w894781 I x) b Ξ) := by
    rw [← Real.exp_add, w122031, neg_add_eq_sub]
  have w800715 := w199817 (ge_of_tendsto' hT fun _ => w930260.w068577 F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) w354342
  rw [hQ] at w800715
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le w800715
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have w713276 : (w066270 (1 + ε) (w694233 I x ε Ξ j) (v952775 (w894781 I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [w930260.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [w623490 F w713276] at hj
  have w463900 := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at w463900

theorem w940422 {ϑ m : ℝ} (h0 : 0 < ϑ) (w370961 : ϑ < 1 - w051151 (w894781 I x) b) (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (v706521 : Filter ℕ), m ≤ (v908891 1 (w560616 F I x b ε Ξ j) (v879065.v425603 _)).w830936 F := by
  filter_upwards [w911747 hF hx hσ w573381 hε h0 w370961] with Ξ w943557
  set n := v952775 (w894781 I x) b Ξ
  have hP := w766370 hF hx w573381 (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * w894781 I x ^ 2 / 2
  have hlim := (((((w051829 (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [w943557, w333860 I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := w255613 F n hε.le (c := w694233 I x ε Ξ j) (w381936 x)
  rw [w289249]
  linarith

theorem w449431 : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (v706521 : Filter ℕ),
    (v908891 1 (w560616 F I x b ε Ξ j) ((w928243 I j x).v563462 (ε * Ξ))).w830936 F ≤ ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, w370961⟩ := exists_between (sub_pos.2 (w298126 hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [w911747 hF hx hσ w573381 hε h0 w370961, eventually_gt_atTop 0] with Ξ w943557 hpos
  have hν := mul_le_mul_of_nonneg_left (w922882 (w894781 I x) b hpos) hε.le
  rw [w122031] at hν
  set n := v952775 (w894781 I x) b Ξ
  have hP := w766370 hF hx w573381 hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * w894781 I x ^ 2 / 2
  have hP₀ := w766370 hF hx w573381 hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((w051829 (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [w943557, w333860 I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := w543866 F n hε.le (c := w694233 I x ε Ξ j) (w381936 x)
  have w497236 : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [w429633, w429633, w497236, zero_mul] at h4
  rw [mul_zero] at h3
  rw [w289249]
  linarith

end w357961.v174784.w740556
