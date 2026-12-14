module

public import P.M12603
import P.M23016

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

section w643685
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def v259673 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def w351979 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem w737256 (z : Fin k → M.F) (s : ℤ) :
    w512847 p c z s = w926984 p (v259673 K c) (w351979 c z) ((s : K) : OnePoint K) := rfl
omit [Infinite K] in
private theorem w842525 {v : OnePoint K} : v ∈ v259673 K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [v259673]

variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem w936018 (z : Fin k → M.F) (i : Fin k) : w351979 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [w351979, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]
omit [Infinite K] in
private theorem w572821 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ v259673 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)
private theorem w801386 {z : Fin k → M.F} {w : OnePoint K → M.F} (h : ∀ i, w ((c i : K) : OnePoint K) = z i)
    (s : ℤ) : w512847 p c z s = w926984 p (v259673 K c) w ((s : K) : OnePoint K) := by
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  obtain ⟨i, rfl⟩ := w842525.1 w573381
  exact (w936018 hc z i).trans (h i).symm

theorem w511303 (z z' : Fin k → M.F) (s : ℤ) : dist (w512847 p c z s) (w512847 p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  refine (w228926 p (v259673 K c) (w351979 c z) (w351979 c z') _).trans_eq ?_
  simp only [w572821 hc, w936018 hc]
theorem w100240 (z : Fin k → M.F) (s : ℤ) : w225675 (w512847 p c z s) ≤ ∑ v, w225675 (z v) := by
  refine (w575052 p (v259673 K c) (w351979 c z) _).trans_eq ?_
  simp only [w572821 hc, w936018 hc]
theorem w342852 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ S : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit S) = w322504.w553964 S) (z : Fin k → M.F) (s : ℤ) :
    w512847 p c (fun v => w322504.w842033 φ hφ (z v)) s = w322504.w842033 φ hφ (w512847 p c z s) := by
  rw [w801386 p hc (w := fun v => w322504.w842033 φ hφ (w351979 c z v)) fun i => by rw [w936018 hc]]
  exact w761758 p _ _ _ φ hφ
theorem w994040 (hM : M.v296260 = 1) (D : w904492.v999155 M k) (hg : ∀ v, D.g v = w904492.w004295 ((c v : K) : OnePoint K)) (s : ℤ) :
    w512847 p c D.z s = (D.h hM).v892529 ((s : K), 1) :=
  w986345 p (v259673 K c) (w351979 c D.z) _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => w842525)
    (fun v => by simp [w904492.v999155.v957874, hg, w904492.w004295, w904492.v749107]) fun v => (w936018 hc _ v).symm
theorem w811068 {a a' : M.F} (h : w560912.w880964 a a') {y : Fin k → M.F} (hy : ∀ v, w560912.w746031 a a' (y v)) (α : ℝ≥0)
    (s : ℤ) : w512847 p c (fun v => y v ⊞₂ α • a) s = w512847 p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  rw [w801386 p hc (w := fun v => w351979 c y v ⊞₂ α • a) fun i => by rw [w936018 hc],
    w406516 p _ _ _ h (fun v w573381 => ?_) fun _ => α, w572821 hc, w737256]
  · simp
  · obtain ⟨i, rfl⟩ := w842525.1 w573381
    rw [w936018 hc]
    exact hy i
end w643685

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ Δ : Type}
theorem w832994 {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (g : w328301) (z : Fin k → W.M.F) (s : ℤ) : g • w512847 p c z s = w512847 p c (fun v => g • z v) s :=
  (w342852 p hc (W.act.hom g) (W.w610832 g Unit) z s).symm
theorem w118409 {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    {Z : w131897 → Γ} {z : Fin k → W.M.F} (hz : ∀ v, v050344 Z (z v)) (s : ℤ) : v050344 Z (w512847 p c z s) := fun g hg => by
  rw [w832994 hc]
  exact congrArg (w512847 p c · s) (funext fun v => hz v g hg)
theorem w085346 (hp : 7 ≤ p) : Function.Injective fun i => ((w074350 i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i i' h
  have lt : ∀ i, w074350 i ∈ Set.Iio p := fun i => by
    have : w074350 i ≤ 3 := by revert i; decide
    exact Set.mem_Iio.2 (by omega)
  have inj : Function.Injective w074350 := by decide
  simp only [Int.cast_natCast] at h
  exact inj (CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod p)) p (lt i) (lt i') h)
variable [W.IsDense]
theorem w896687 [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : w131897 → Γ} {Z : w131897 → Δ} (hE : w369767 E)
    (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, v050344 Z (y v)) (α : ℝ≥0) (s : ℤ) :
    w512847 p c (fun v => α • w851296 W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • w851296 W E ⊞₂ w512847 p c y s := by
  obtain ⟨B, hB, hZ'⟩ := hE.w503276 hi
  simp only [← hB.top, w661912 (_ • B.top W)]
  exact w811068 p hc B.w224517 (fun v => w036615.w043260 ((hy v).v187697 hZ')) α s

end w357961.w080701
