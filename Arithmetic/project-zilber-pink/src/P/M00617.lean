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
  have hc : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  exact ⟨h.1, top_le_iff.1 (h.2.1.ge.trans (y.anti (by linarith))),
    le_bot_iff.1 ((y.anti (by linarith)).trans h.2.2.le)⟩

theorem w028290 {A : w058570 K} {y : A.M.F} (h : w904492.w327685 y ρ) (g : w354531) : w904492.w327685 (A.v481252 g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (v747052.Hom.w922136 _),
    (congrArg _ h.2.2).trans (v747052.Hom.w696044 _)⟩

theorem w729977 {A : v746865} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.w493815 lam c y) (hc : c ≤ c') :
    A.w493815 lam c' y :=
  fun J => ⟨(h J).1, w805149 (h J).2 (Nat.mul_le_mul_right _ hc)⟩

theorem w445970 {A : v746865} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.w493815 lam c y) (g : w675311) :
    A.w493815 lam c fun i => A.tow058570.v481252 (g i) (y i) :=
  fun J => ⟨(h J).1.v481252 _, w028290 (h J).2 (g J)⟩
end w194386

namespace v232698
variable {R : w913560} (S : v232698 R)

theorem w378891 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.w838450.mono_left R.hU)

theorem w582702 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.w378891.eventually_ge_atTop 1

theorem w427555 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.w084376, (R.w513829.mono_left R.hU).eventually_ge_atTop 1] with i hi w513829
  refine ⟨?_, by
    simpa using Real.rpow_le_rpow_of_exponent_le w513829 (show (1 / 10 : ℝ) ≤ 1 by norm_num)⟩
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num

variable {S}
theorem v208099.v432224 {x : S.w769829} {y : ℕ → S.A.M.F} (h : S.v208099 y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.v208099 y' x ∧ (∀ i, w904492.w327685 (y' i) (ρ i)) ∧ S.A.w493815 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have w641148 : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine .of_bound (c : ℝ) ?_
    filter_upwards [S.w427555, S.w582702] with i hi h1
    rw [Real.norm_natCast, Real.norm_eq_abs]
    calc (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
      _ ≤ c * (S.lam i : ℝ) ^ 2 := by gcongr; nlinarith
      _ ≤ c * |R.J i ^ (1 / 10 : ℝ)| := by gcongr; exact hi.1.trans (le_abs_self _)
  obtain ⟨y', adm, w501155, w118672⟩ :=
    S.w792601 y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) w641148 h.1.mean h.1.height
  refine ⟨y', h.v886026 adm ?_, w501155,
    fun i => ⟨adm.fin i, w194386.w805149 (w501155 i) (hρ i)⟩, w118672⟩
  exact tendsto_const_nhds.congr' (w118672.mono fun i hi => by simp only [hi, dist_self, zero_div])

theorem w078419 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.v832321 a) :
    ∃ y, S.v208099 y x.1 ∧ S.ht y = S.D x ∧ S.A.w493815 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, rep, ht, w501155⟩ := S.w761981 hx
  refine ⟨y, rep, ht, fun i => ⟨rep.1.fin i, w194386.w805149 (w501155 i) (Nat.ceil_le.2 ?_)⟩⟩
  exact_mod_cast mul_le_mul_of_nonneg_right (Nat.le_ceil (a : ℝ)) (Nat.cast_nonneg (S.lam i))

theorem w039844 {x z : S.X} (hx : x ∈ ⋃ a, S.v832321 a) (hz : z ∈ ⋃ a, S.v832321 a) :
    ∃ c y y', 1 ≤ c ∧ S.v208099 y x.1 ∧ S.v208099 y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.w493815 S.lam c y ∧ S.A.w493815 S.lam c y' := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, ry, hy, w419095⟩ := w078419 ha
  obtain ⟨y', w165567, hy', w081994⟩ := w078419 hb
  exact ⟨max 1 (max ⌈(a : ℝ)⌉₊ ⌈(b : ℝ)⌉₊), y, y', le_max_left _ _, ry, w165567, hy, hy',
    w194386.w729977 w419095 (le_max_of_le_right (le_max_left _ _)),
    w194386.w729977 w081994 (le_max_of_le_right (le_max_right _ _))⟩

theorem w090323 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.v208099 y x.1) (sl : S.A.w493815 S.lam c y) :
    x ∈ ⋃ a, S.v832321 a :=
  Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => by
    simpa only [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] using (sl i).2⟩

theorem w267222 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.v208099 y x.1 → S.A.w493815 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  have eq : Set.EqOn f g (⋃ a, S.v832321 a) := fun x hx => by
    obtain ⟨y, ry, -, w419095⟩ := w078419 (Set.mem_iUnion.1 hx).choose_spec
    exact h x _ y ry w419095
  exact congrFun (Continuous.ext_on S.w601312 hf hg eq) x

theorem w421633 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.v208099 y x.1 → S.v208099 y' z.1 → S.A.w493815 S.lam c y →
      S.A.w493815 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  have eq : Set.EqOn f g ((⋃ a, S.v832321 a) ×ˢ (⋃ a, S.v832321 a)) := fun p hp => by
    obtain ⟨c, y, y', -, ry, w165567, -, -, w419095, w081994⟩ := w039844 hp.1 hp.2
    exact h p.1 p.2 c y y' ry w165567 w419095 w081994
  exact congrFun (Continuous.ext_on (S.w601312.prod S.w601312) hf hg eq) (x, z)

theorem w298053 (g : w675311) : Isometry fun x : S.X => g • x := by
  refine Isometry.of_dist_eq fun x z => ?_
  show dist (S.w415434 g x.1) (S.w415434 g z.1) = dist x.1 z.1
  refine tendsto_nhds_unique (((S.w851747 x).v481252 g).1.w844922 ((S.w851747 z).v481252 g).1)
    (((S.w851747 x).w844922 (S.w851747 z)).congr fun i => ?_)
  exact congrArg (· / (S.lam i : ℝ)) ((S.A.tow058570.w342734 (g i)).dist_eq _ _).symm

theorem w537143.v602443.w547610 {v : S.w537143} (h : v.v602443) : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x z => by simpa using h.w623901 x z).continuous
end v232698

end w357961.w075803
