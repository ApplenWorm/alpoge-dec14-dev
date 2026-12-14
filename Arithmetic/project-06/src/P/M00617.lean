module

public import P.M60457
public import P.M88122

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

namespace w194386
variable {K : Type} [Field K] {M : w322504.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem w805149 (h : w904492.w327685 y ρ) (hρ : ρ ≤ ρ') : w904492.w327685 y ρ' := by
  have w694965 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg w694965)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith

theorem w028290 {A : w058570 K} {y : A.M.F} (h : w904492.w327685 y ρ) (g : w354531) : w904492.w327685 (A.v481252 g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.w372066, A.w372066, ← h.1 a]
  · rw [A.w372066, h.2.1]; exact map_top _
  · rw [A.w372066, h.2.2]; exact map_bot _

theorem w729977 {A : v746865} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.w493815 lam c y) (hc : c ≤ c') :
    A.w493815 lam c' y := fun i => ⟨(h i).1, w805149 (h i).2 (Nat.mul_le_mul_right _ hc)⟩

theorem w445970 {A : v746865} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.w493815 lam c y) (g : w675311) :
    A.w493815 lam c fun i => A.tow058570.v481252 (g i) (y i) := fun i => ⟨(h i).1.v481252 _, w028290 (h i).2 _⟩
end w194386

namespace v232698
variable {R : w913560} (S : v232698 R)

theorem w378891 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.w838450.mono_left R.hU)

theorem w582702 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.w378891.eventually_ge_atTop 1

theorem w427555 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.w084376, w913560.w508728.eventually_ge_atTop 1] with i hi w513829
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le w513829 (show (1 / 10 : ℝ) ≤ 1 by norm_num)

variable {S}
theorem v208099.v432224 {x : S.w769829} {y : ℕ → S.A.M.F} (h : S.v208099 y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.v208099 y' x ∧ (∀ i, w904492.w327685 (y' i) (ρ i)) ∧ S.A.w493815 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have w641148 : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.w427555, S.w582702] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, w501155, e⟩ := w792601 y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) w641148 h.1.mean h.1.height
  refine ⟨y', h.v886026 adm (tendsto_const_nhds.congr' ?_), w501155,
    fun i => ⟨adm.fin i, w194386.w805149 (w501155 i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]

theorem w078419 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.v832321 a) :
    ∃ y, S.v208099 y x.1 ∧ S.ht y = S.D x ∧ S.A.w493815 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, w501155⟩ := S.w761981 hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, w194386.w805149 (w501155 i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem w039844 {x z : S.X} (hx : x ∈ ⋃ a, S.v832321 a) (hz : z ∈ ⋃ a, S.v832321 a) :
    ∃ c y y', 1 ≤ c ∧ S.v208099 y x.1 ∧ S.v208099 y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.w493815 S.lam c y ∧ S.A.w493815 S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := w078419 hx
  obtain ⟨y', h', hD', sl'⟩ := w078419 hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', w194386.w729977 sl (by omega),
    w194386.w729977 sl' (by omega)⟩

theorem w090323 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.v208099 y x.1) (sl : S.A.w493815 S.lam c y) :
    x ∈ ⋃ a, S.v832321 a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]

theorem w267222 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.v208099 y x.1 → S.A.w493815 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.w601312 hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := w039844 hx hx
  exact h x c y hy sl

theorem w421633 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.v208099 y x.1 → S.v208099 y' z.1 → S.A.w493815 S.lam c y →
      S.A.w493815 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.w601312.prod S.w601312) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := w039844 hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'

theorem w298053 (g : w675311) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, w593988.w530770 (g • x) (g • z) = w593988.w530770 x z := fun x z => S.w916630 g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w593988.w375710, w593988.w375710, e, e, e]

theorem w537143.v602443.w547610 {v : S.w537143} (h : v.v602443) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.w623901 x y).continuous
end v232698

end w357961.w075803
