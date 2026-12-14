module

public import P.M99512
public import P.M44720
import P.M23618
import P.M42680

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {a₂ : w696799 (w921064 p) N}
open v287062
def w316019 (x x' z : M.F) : ℝ := -(w530770 z x + w530770 z x')
structure v996760 (X : v287062 a) (ε : ℝ) where
  H : v954643 p → M.F
  w985462 : ∀ (g : w921064 p) j, j ≠ 0 → a.w392085 (w121142 p w383107 g) (H j) = H (g.1 j)
  w524043 : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).v311397 A) ≤ dist X.w725965 (X.w725965.v311397 A) + ε
  norm : |w225675 (H (e p 0)) - w225675 X.w725965| ≤ ε
  mean : |(H (e p 0)).v463997| ≤ ε
  w403448 : ∀ i ≤ 2, w316019 (X.f i) (X.h i) (H (e p 0)) ≤ ε
  w070766 : |w530770 (H (e p 0)) (X.f 0) + w530770 (H (e p 0)) (X.f 1) - (p + 1) * w225675 (X.f 0) ^ 2| ≤ ε
  w284285 : (p ^ 2 + p + 1) * (X.v384309 - p * w225675 (X.f 0) ^ 2) ≤
    w980156 (fun s => H (w924615 s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace v996760
variable {X : v287062 a} {ε : ℝ} (Φ : v996760 X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := v042171 fun n => Φ.H (e p n)
def w283160 : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := w530770 Φ.H₀ (X.f 0) - (p + 1) * w225675 (X.f 0) ^ 2 / 2
def w743117 (G : v287062 a) (η : ℝ) : Prop := ∀ i ≤ 2, w316019 (G.f i) (G.h i) Φ.H₀ ≤ η
def v010796 (η : ℝ) (Z : M.F) : Prop :=
  X.w628572 0 Z → ∑ s, w530770 (X.F (w924615 s)) Z - η * w225675 Z ≤ w530770 Φ.H₀ Z
def v973332 (η : ℝ) (Y : v287062 a) : Prop :=
  X.w628572 0 (Y.f 0) → Y.v384309 ≤ X.v384309 + 2 * (p + 1) * w530770 Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * w225675 (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + w225675 (Y.f 0 ⊞₂ X.h 0)) ^ 2
def v240138 (η : ℝ) : Prop :=
  ∀ (N : w322504.{0} K) (φ : M.tov747052.Hom N.tov747052)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := N) (φ.app ι A) = w322504.w553964 A) (n n' : N.F),
    w560912.w880964 n n' →
    (∀ x, w560912.w746031 n n' (w322504.w842033 φ (h Unit) x)) →
    ∑ s, w530770 (w322504.w842033 φ (h Unit) (X.F (w924615 s))) n - η * w225675 n ≤
      w530770 (w322504.w842033 φ (h Unit) Φ.H₀) n
theorem w800454 : w055719 fun n => Φ.H (e p n) := fun i j =>
  ⟨a.w392085 (w121142 p w383107 (w825630 p i j)), w673103 _ _, w919229 _ _, fun n =>
    (Φ.w985462 _ _ (v107074 n)).trans (congrArg Φ.H (w525421 _ _ n))⟩
theorem w881367 (g : w921064 p) : a.w392085 (w121142 p w383107 g) Φ.b = Φ.b := by
  refine Φ.w800454.w010471 (w673103 _ _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.w985462 _ _ (v107074 n), hn]
theorem w799355 (g : w921064 p) : a.w392085 (w121142 p w383107 g) Φ.w283160 = Φ.w283160 := by
  have hl : a.w392085 (w121142 p w383107 g) (X.h 0) = X.h 0 :=
    (X.w985462 _ _ (w689043 0)).trans (congrArg X.H (w771067 w383107 g (by simp)))
  change w322504.w842033 _ _ (_ ⊞₂ _) = _
  rw [w127528, w919229]
  exact congrArg₂ (· ⊞₂ ·) (Φ.w881367 g) (congrArg _ hl)

variable [IsAlgClosed K] (hM : M.v296260 = 1)
open w771171
include hM in
theorem w364122 (i : w024512 a a₂) :
    ∃ Φ' : v996760 (X.w386463 i) ε, ∀ j, Φ'.H j = i.w392085 (Φ.H j) := by
  refine ⟨⟨fun j => i.w392085 (Φ.H j), fun g j hj => by rw [← i.w861383, Φ.w985462 g j hj],
    fun c j hc => congrArg i.w392085 (Φ.w524043 c j hc), fun A => ?_, ?_, ?_, fun k hk => ?_, ?_, ?_⟩,
    fun _ => rfl⟩
  · rw [w357956, w238948, w238948]; exact Φ.tail A
  · rw [w357956, w178357, w178357]; exact Φ.norm
  · rw [w509197]; exact Φ.mean
  · simpa only [w316019, v287062.f, v287062.h, w980612, w779975, w177984] using Φ.w403448 k hk
  · simpa only [v287062.f, w980612, w177984, w178357] using Φ.w070766
  · simpa only [w592845, v287062.f, v287062.h, w980612, w779975, w178357, ← w145791, ← w151272,
      w343754] using Φ.w284285
def map (i : w024512 a a₂) : v996760 (X.w386463 i) ε := (Φ.w364122 hM i).choose
theorem v747710 (i : w024512 a a₂) (j) : (Φ.map hM i).H j = i.w392085 (Φ.H j) :=
  (Φ.w364122 hM i).choose_spec j
theorem w096367 (i : w024512 a a₂) : (Φ.map hM i).b = i.w392085 Φ.b := by
  simp only [v996760.b, v747710]
  exact (Φ.w800454.w342096 (w616392 i)).symm
theorem w858229 (i : w024512 a a₂) : (Φ.map hM i).w283160 = i.w392085 Φ.w283160 := by
  rw [v996760.w283160, v996760.w283160, w096367, w151272, w145791]; rfl
theorem w038745 (i : w024512 a a₂) : (Φ.map hM i).sig = i.w392085 Φ.sig := by
  rw [v996760.sig, v996760.sig, v996760.H₀, v996760.H₀, v747710, w064033, w151272, w145791]
theorem w240265 (i : w024512 a a₂) {G η} (h : Φ.w743117 G η) :
    (Φ.map hM i).w743117 (G.w386463 i) η := fun k hk => by
  simpa only [w316019, v996760.H₀, v747710, v287062.f, v287062.h, w980612, w779975, w177984] using h k hk

end v996760
def v996760.w767388 {X : v287062 a₂} (Φ : v996760 X 0) (i : w024512 a a₂) : Prop :=
  (∀ Z, Φ.v010796 0 (i.w392085 Z)) ∧ ∀ Y : v287062 a, Φ.v973332 0 (Y.w386463 i)

end w357961.w080701
