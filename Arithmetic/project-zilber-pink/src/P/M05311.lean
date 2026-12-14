module

public import P.M16222
public import P.M27065

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
namespace w765227
section w206673
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem w334280 (d : w322504.w976979 M N) (x y : M.F) :
    dist (d.w392085 (x ⊞₂ y)) (d.w392085 x ⊞₂ d.w392085 y) ^ 2 ≤ 2 * (w530770 (d.w392085 x) (d.w392085 y) - w530770 x y) := by
  simp only [v758105, w322504.w976979.w785356, w909958]
  linarith [w828581 (d.w392085 (x ⊞₂ y)) (d.w392085 x) (d.w392085 y), d.w572674 (x ⊞₂ y) x, d.w572674 (x ⊞₂ y) y,
    w828581 x x y, w828581 y x y, w206583 x, w206583 y, w044525 x (x ⊞₂ y), w044525 y (x ⊞₂ y),
    w044525 x y]
variable (c : v174840 M) {x x' : M.F} (hx : w560912.w746031 c.z c.z' x) (hx' : w560912.w746031 c.z c.z' x')
  (y : M.F)
include hx
theorem w789651 : w530770 y x ≤ w530770 (c.w954380.w392085 y) x := by
  simpa only [w687287 c hx] using c.w954380.w572674 y x
include hx'
theorem w990607 : w316019 x x' (c.w954380.w392085 y) ≤ w316019 x x' y := by
  unfold w316019; linarith [w789651 c hx y, w789651 c hx' y]
omit hx in
theorem w064349 (w224517 : w560912.w880964 x x') : w530770 (c.w954380.w392085 y) x ≤ w530770 y x + w316019 x x' y := by
  unfold w316019; linarith [w789651 c hx' y, w677269 w224517 (c.w954380.w392085 y)]
end w206673
structure v232118 (X : v287062 a) (c : v174840 M) : Prop where
  inv : ∀ g, a.w392085 (w121142 p w383107 g) c.z = c.z ∧ a.w392085 (w121142 p w383107 g) c.z' = c.z'
  w990904 : ∀ i ≤ 1, w560912.w746031 c.z c.z' (X.f i) ∧ w560912.w746031 c.z c.z' (X.h i)
namespace v232118
variable {X : v287062 a} {c : v174840 M} (h : v232118 X c) {η : ℝ} (Φ : v996760 X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w176014 (g : w921064 p) (y : M.F) :
    a.w392085 (w121142 p w383107 g) (c.w954380.w392085 y) = c.w954380.w392085 (a.w392085 (w121142 p w383107 g) y) :=
  w699685 c (a.hom _) (a.w553964 _ Unit) c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w844894 (i : ℕ) (hi : i ≤ 2) :
    w560912.w746031 c.z c.z' (X.f i) ∧ w560912.w746031 c.z c.z' (X.h i) := by
  interval_cases i
  · exact h.w990904 0 (by norm_num)
  · exact h.w990904 1 le_rfl
  have hz := h.inv (w825630 p 0 1)
  rw [w522137, w758855, w758855] at hz
  have k := h.w990904 1 le_rfl
  rw [← Equiv.swap_apply_left 1 2, ← w463884, ← w556330, ← hz.1, ← hz.2]
  exact ⟨(w391645 _ _).2 k.1, (w391645 _ _).2 k.2⟩
theorem w403448 (i : ℕ) (hi : i ≤ 2) : w316019 (X.f i) (X.h i) (c.w954380.w392085 Φ.H₀) ≤ η :=
  (w990607 c (h.w844894 i hi).1 (h.w844894 i hi).2 Φ.H₀).trans (Φ.w403448 i hi)
theorem w537969 :
    |w530770 (c.w954380.w392085 Φ.H₀) (X.f 0) + w530770 (c.w954380.w392085 Φ.H₀) (X.f 1) - (p + 1) * w225675 (X.f 0) ^ 2| ≤
      3 * η := by
  have w450000 := h.w990904 0 (by norm_num)
  have w456038 := h.w990904 1 le_rfl
  have w802905 : w560912.w880964 (X.f 1) (X.h 1) := by
    rw [← Equiv.swap_apply_left 0 1, ← w463884, ← w556330]
    exact (w253856 _ _).2 X.w224517
  have := abs_le.1 Φ.w070766; rw [abs_le]
  constructor <;> linarith [w789651 c w450000.1 Φ.H₀, w789651 c w456038.1 Φ.H₀,
    w064349 c w450000.2 Φ.H₀ X.w224517, w064349 c w456038.2 Φ.H₀ w802905, Φ.w403448 0 (by norm_num),
    Φ.w403448 1 (by norm_num), (abs_nonneg _).trans Φ.w070766]
omit h in
theorem w398369 (s) :
    w316019 (X.f 0) (X.h 0) (Φ.H (w924615 s)) ≤ η ∧ w225675 (Φ.H (w924615 s)) ≤ w225675 X.w725965 + η := by
  obtain ⟨g, hg⟩ := w615419 s
  rw [← hg, ← Φ.w985462 g _ (v107074 0)]
  have e : ∀ u w, w530770 (a.w392085 (w121142 p w383107 g) u) (a.w392085 (w121142 p w383107 g) w) = w530770 u w :=
    fun u w => w314965 _ _ u w
  have n : w225675 (a.w392085 (w121142 p w383107 g) Φ.H₀) = w225675 Φ.H₀ := w438667 _ _ _
  refine ⟨?_, n ▸ by linarith [(abs_le.1 Φ.norm).2]⟩
  conv_lhs => rw [← w168468 X g, ← w399272 X g]
  simpa only [w316019, e] using Φ.w403448 0 (by norm_num)
theorem w864870 {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.w954380.w392085 (Φ.H (w924615 s) ⊞₂ t • X.h 0)) (c.w954380.w392085 (Φ.H (w924615 s)) ⊞₂ t • X.h 0) ≤
      √(2 * η) := by
  have w450000 := h.w990904 0 (by norm_num)
  have key := w334280 c.w954380 (Φ.H (w924615 s)) (t • X.h 0)
  rw [w322504.w976979.w547964, w687287 c w450000.2, w659468, w659468] at key
  have up := w064349 c w450000.1 (Φ.H (w924615 s)) ((w661912 _ _).trans X.w224517)
  have hd := (w398369 Φ s).1
  unfold w316019 at up hd
  have m := mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ 1 from ht)
    (sub_nonneg.2 (w789651 c w450000.2 (Φ.H (w924615 s))))
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
variable [IsAlgClosed K]
theorem w284285 (hM : M.v296260 = 1) : (p ^ 2 + p + 1) * (X.v384309 - p * w225675 (X.f 0) ^ 2) ≤
    w980156 (fun s => c.w954380.w392085 (Φ.H (w924615 s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (w225675 X.w725965 + η + w225675 (X.f 0)))) := by
  have hP := Φ.w284285
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have w205863 : ∀ u v : M.F, w225675 (u ⊞₂ v) ≤ w225675 u + w225675 v := fun u v => by
    simpa only [w225675, w360789] using w933315 u v 0 0
  have nb : ∀ s, w225675 (Φ.H (w924615 s)) + w225675 (t • X.h 0) ≤ w225675 X.w725965 + η + w225675 (X.f 0) :=
    fun s => by
    rw [w889675, (w098175 X.w224517).1]
    nlinarith [(w398369 Φ s).2, w603083 (X.f 0), (show (t : ℝ) ≤ 1 from ht)]
  set F := fun s => Φ.H (w924615 s) ⊞₂ t • X.h 0
  set G := fun s => c.w954380.w392085 (Φ.H (w924615 s)) ⊞₂ t • X.h 0
  have hA := (w841785 hM c.w954380 F).trans ((w441739 _ G).trans
    (add_le_add le_rfl ((Finset.sum_le_sum fun s _ => w864870 h Φ ht s).trans
      (w630224 _).le)))
  have hAC := (w730866 F).trans ((Finset.sum_le_sum fun s _ => (w205863 _ _).trans (nb s)).trans
    (w630224 _).le)
  have hBC := (w730866 G).trans ((Finset.sum_le_sum fun s _ => (w205863 _ _).trans
    (by rw [w322504.w976979.w785356]; exact nb s)).trans (w630224 _).le)
  have w671926 : 0 ≤ w980156 F := w603083 _
  have hB0 : 0 ≤ w980156 G := w603083 _
  have hδ : 0 ≤ ((p : ℝ) + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hA (add_nonneg w671926 hB0), mul_le_mul_of_nonneg_left hAC hδ,
    mul_le_mul_of_nonneg_left hBC hδ]
end v232118
theorem w673105 (c : v174840 M) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) {n n' : N.F}
    (hn : w560912.w880964 n n')
    (hk : ∀ x, w560912.w746031 n n' (w322504.w842033 φ hφ x)) (y : M.F) :
    w530770 (w322504.w842033 φ hφ y) n ≤ w530770 (w322504.w842033 φ hφ (c.w954380.w392085 y)) n := by
  obtain ⟨c', hz, hz'⟩ := w134201 c φ hφ
  rw [w699685 c φ hφ c' hz hz' y]
  exact w789651 c' (w353390 c'.w224517 hn (by rw [hz]; exact hk c.z)
    (by rw [hz']; exact hk c.z')).1 _
theorem w390638 {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε := by
  have : Tendsto E (𝓝 0) (𝓝 0) := by simpa [h0] using hE.tendsto 0
  exact nhdsWithin_le_nhds (this.eventually (eventually_le_nhds hε))
end w765227
end w357961.w080701
