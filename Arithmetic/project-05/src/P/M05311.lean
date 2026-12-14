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
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
namespace w765227

section w206673
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem w334280 (d : w322504.w976979 M N) (x y : M.F) :
    dist (d.w392085 (x ⊞₂ y)) (d.w392085 x ⊞₂ d.w392085 y) ^ 2 ≤ 2 * (w530770 (d.w392085 x) (d.w392085 y) - w530770 x y) := by
  have self (u v : M.F) : w530770 (u ⊞₂ v) u = w225675 u ^ 2 + w530770 u v := by
    rw [w530770, dist_comm, w809199, w909958]; ring
  have h₁ := w501434 d (x ⊞₂ y) x
  have h₂ := w501434 d (x ⊞₂ y) y
  have h₃ := w828581 (d.w392085 (x ⊞₂ y)) (d.w392085 x) (d.w392085 y)
  rw [self] at h₁
  rw [w661912 x, self, w661912 y, w044525 y] at h₂
  rw [v758105, w909958, w305770, w305770, w305770, w909958]
  linarith
variable (c : v174840 M) {x x' : M.F} (hx : w560912.w746031 c.z c.z' x) (hx' : w560912.w746031 c.z c.z' x') (y : M.F)
include hx
theorem w789651 : w530770 y x ≤ w530770 (c.w954380.w392085 y) x := by
  simpa only [w687287 c hx] using w501434 c.w954380 y x
include hx'
theorem w990607 : w316019 x x' (c.w954380.w392085 y) ≤ w316019 x x' y := by
  rw [w316019, w316019]; linarith [w789651 c hx y, w789651 c hx' y]
omit hx in
theorem w064349 (w224517 : w560912.w880964 x x') : w530770 (c.w954380.w392085 y) x ≤ w530770 y x + w316019 x x' y := by
  rw [w316019]; linarith [w789651 c hx' y, w224517.w572674 (c.w954380.w392085 y)]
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
  w699685 c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w844894 (i : ℕ) (hi : i ≤ 2) : w560912.w746031 c.z c.z' (X.f i) ∧ w560912.w746031 c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.w990904 i (by omega)
  have swap : w121142 p w383107 (w825630 p 0 1) = w825630 p 1 2 := w522137 w383107 0 1
  obtain ⟨hz, hz'⟩ := h.inv (w825630 p 0 1)
  have hf := w463884 X 1 2 1
  have hh := w556330 X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(w391645 _ _).2 (h.w990904 1 le_rfl).1, (w391645 _ _).2 (h.w990904 1 le_rfl).2⟩
theorem w403448 (i : ℕ) (hi : i ≤ 2) : w316019 (X.f i) (X.h i) (c.w954380.w392085 Φ.H₀) ≤ η :=
  (w990607 c (h.w844894 i hi).1 (h.w844894 i hi).2 _).trans (Φ.w403448 i hi)
theorem w537969 : |w530770 (c.w954380.w392085 Φ.H₀) (X.f 0) + w530770 (c.w954380.w392085 Φ.H₀) (X.f 1) - (p + 1) * w225675 (X.f 0) ^ 2| ≤
    3 * η := by
  obtain ⟨f₀, h₀⟩ := h.w990904 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.w990904 1 le_rfl
  have w224517 : w560912.w880964 (X.f 1) (X.h 1) := X.w066619 (w689043 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.w070766
  rw [abs_le]
  constructor <;> linarith [w789651 c f₀ Φ.H₀, w789651 c f₁ Φ.H₀, w064349 c h₀ Φ.H₀ X.w224517,
    w064349 c h₁ Φ.H₀ w224517, Φ.w403448 0 (by omega), Φ.w403448 1 (by omega)]
omit h in
theorem w398369 (s) : w316019 (X.f 0) (X.h 0) (Φ.H (w924615 s)) ≤ η ∧ w225675 (Φ.H (w924615 s)) ≤ w225675 X.w725965 + η := by
  obtain ⟨g, hg⟩ := w615419 s
  rw [← hg, ← Φ.w985462 g _ (v107074 0)]
  refine ⟨?_, by rw [w696799.w392085, w438667]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← w168468 X g, ← w399272 X g]
  simpa only [w316019, w696799.w392085, w314965] using Φ.w403448 0 (by omega)
theorem w864870 {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.w954380.w392085 (Φ.H (w924615 s) ⊞₂ t • X.h 0)) (c.w954380.w392085 (Φ.H (w924615 s)) ⊞₂ t • X.h 0) ≤ √(2 * η) := by
  obtain ⟨f₀, h₀⟩ := h.w990904 0 zero_le_one
  have box := w334280 c.w954380 (Φ.H (w924615 s)) (t • X.h 0)
  have w476332 := w064349 c f₀ (Φ.H (w924615 s)) ((w661912 _ _).trans X.w224517)
  have w830225 := (w398369 Φ s).1
  have hη : 0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht' : (t : ℝ) ≤ 1 := ht
  rw [w823820, w687287 c h₀, w659468, w659468] at box
  rw [w316019] at w476332 w830225
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
theorem w284285 (hM : M.v296260 = 1) : (p ^ 2 + p + 1) * (X.v384309 - p * w225675 (X.f 0) ^ 2) ≤
    w980156 (fun s => c.w954380.w392085 (Φ.H (w924615 s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (w225675 X.w725965 + η + w225675 (X.f 0)))) := by
  set t : ℝ≥0 := p / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.w284285
  set T := w980156 fun s => Φ.H (w924615 s) ⊞₂ t • X.h 0
  set T' := w980156 fun s => c.w954380.w392085 (Φ.H (w924615 s)) ⊞₂ t • X.h 0
  have w305471 : T ≤ T' + (p + 1) * √(2 * η) := by
    refine (w841785 hM c.w954380 _).trans ((w441739 _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.w864870 Φ ht s).trans_eq (w630224 _)
  have label (s) : w225675 (Φ.H (w924615 s) ⊞₂ t • X.h 0) ≤ w225675 X.w725965 + η + w225675 (X.f 0) := by
    have := w933315 (Φ.H (w924615 s)) (t • X.h 0) 0 0
    rw [w360789, ← w225675, ← w225675, ← w225675, w889675, X.w944535 (w689043 0)] at this
    linarith [(w398369 Φ s).2, mul_le_of_le_one_left (w603083 (X.f 0)) (show (t : ℝ) ≤ 1 from ht)]
  have bound : T ≤ (p + 1) * (w225675 X.w725965 + η + w225675 (X.f 0)) :=
    (w730866 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (w630224 _))
  have hT : 0 ≤ T := w603083 _
  have hu : 0 ≤ (p + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left w305471 hT, sq_nonneg (T - T')]
end v232118

theorem w673105 (c : v174840 M) (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) {n n' : N.F} (hn : w560912.w880964 n n')
    (hk : ∀ x, w560912.w746031 n n' (w322504.w842033 φ hφ x)) (y : M.F) :
    w530770 (w322504.w842033 φ hφ y) n ≤ w530770 (w322504.w842033 φ hφ (c.w954380.w392085 y)) n := by
  obtain ⟨c', hz, hz'⟩ := w134201 c φ hφ
  rw [w699685 c φ hφ c' hz hz']
  exact w789651 c' (w353390 c'.w224517 hn (hz ▸ hk _) (hz' ▸ hk _)).1 _

theorem w390638 {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

end w765227
end w357961.w080701
