module

public import P.M30952
import P.M23016

namespace w357961.w534253.w357961.w080701.w369767
export _root_.w357961.w080701.w369767 (w503276)
end w357961.w534253.w357961.w080701.w369767
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w986345 w575052)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466

section w643685
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def v259673 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def w351979 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem w737256 (z : Fin k → M.F) (s : ℤ) :
    w512847 p c z s = w926984 p (v259673 K c) (w351979 c z) ((s : K) : OnePoint K) := rfl

omit [Infinite K] in
private theorem w842525 {v : OnePoint K} :
    v ∈ v259673 K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [v259673]
variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem w936018 (z : Fin k → M.F) (i : Fin k) :
    w351979 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [w351979, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg z (hc (OnePoint.coe_injective h.choose_spec))
omit [Infinite K] in
open Classical in
private theorem w572821 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ v259673 K c, f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h => hc (OnePoint.coe_injective h)
private theorem w801386 {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    w512847 p c z s = w926984 p (v259673 K c) w ((s : K) : OnePoint K) :=
  (w737256 p z s).trans <| w771558 p _ _ _ _ fun v w573381 => by
    obtain ⟨i, rfl⟩ := w842525.1 w573381
    rw [w936018 hc, h]

theorem w511303 (z z' : Fin k → M.F) (s : ℤ) :
    dist (w512847 p c z s) (w512847 p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  rw [w737256 p z s, w737256 p z' s]
  exact (w228926 p _ _ _ _).trans_eq (by simp only [w572821 hc, w936018 hc])

theorem w100240 (z : Fin k → M.F) (s : ℤ) : w225675 (w512847 p c z s) ≤ ∑ v, w225675 (z v) := by
  rw [w737256 p z s]
  exact (w575052 p _ _ _).trans_eq (by simp only [w572821 hc, w936018 hc])

theorem w342852 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ S : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit S) = w322504.w553964 S) (z : Fin k → M.F)
    (s : ℤ) : w512847 p c (fun v => w322504.w842033 φ hφ (z v)) s = w322504.w842033 φ hφ (w512847 p c z s) := by
  rw [w737256 p z s, ← w761758]
  exact w801386 p hc (fun i => congrArg (w322504.w842033 φ hφ) (w936018 hc z i)) s

theorem w994040 (hM : M.v296260 = 1) (D : w904492.v999155 M k)
    (hg : ∀ v, D.g v = w904492.w004295 ((c v : K) : OnePoint K)) (s : ℤ) :
    w512847 p c D.z s = (D.h hM).v892529 ((s : K), 1) :=
  w986345 p _ _ _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => w842525)
    (fun v => by simp [w904492.v999155.v957874, hg v, w904492.w004295, w904492.v749107]) fun v => (w936018 hc _ v).symm

theorem w811068 {a a' : M.F} (h : w560912.w880964 a a') {y : Fin k → M.F} (hy : ∀ v, w560912.w746031 a a' (y v))
    (α : ℝ≥0) (s : ℤ) :
    w512847 p c (fun v => y v ⊞₂ α • a) s = w512847 p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  have hk : ∀ v ∈ v259673 K c, w560912.w746031 a a' (w351979 c y v) := fun v w573381 => by
    obtain ⟨i, rfl⟩ := w842525.1 w573381
    rw [w936018 hc]; exact hy i
  refine (w801386 p hc (w := fun v => w351979 c y v ⊞₂ α • a) (fun i => by rw [w936018 hc])
    s).trans ((w406516 p _ _ _ h hk fun _ => α).trans ?_)
  rw [w572821 hc, ← w737256]; simp

end w643685

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ Δ : Type}
theorem w832994 {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) (g : w328301)
    (z : Fin k → W.M.F) (s : ℤ) : g • w512847 p c z s = w512847 p c (fun v => g • z v) s :=
  (w342852 p hc (W.act.hom g) (W.w610832 g Unit) z s).symm

theorem w118409 {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {Z : w131897 → Γ}
    {z : Fin k → W.M.F} (hz : ∀ v, v050344 Z (z v)) (s : ℤ) : v050344 Z (w512847 p c z s) :=
  fun g hg => (w832994 hc g z s).trans (congrArg (w512847 p c · s) (funext fun v => hz v g hg))

theorem w085346 (hp : 7 ≤ p) :
    Function.Injective fun i => ((w074350 i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i j h
  have hd := Int.natAbs_dvd_natAbs.2 ((CharP.intCast_eq_intCast _ p).1 h).dvd
  fin_cases i <;> fin_cases j <;> simp [w074350] at hd ⊢ <;>
    (try have := Nat.le_of_dvd (by omega) hd) <;> omega

variable [W.IsDense]
theorem w896687 [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : w131897 → Γ} {Z : w131897 → Δ}
    (hE : w369767 E) (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, v050344 Z (y v)) (α : ℝ≥0) (s : ℤ) :
    w512847 p c (fun v => α • w851296 W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • w851296 W E ⊞₂ w512847 p c y s := by
  obtain ⟨B, hB, w182151⟩ := w369767.w503276 hE hi
  have hk : ∀ v, w560912.w746031 (B.top W) (B.v480196 W) (y v) := fun v => w036615.w043260 ((hy v).v187697 w182151)
  have hswap : (fun v => α • w851296 W E ⊞₂ y v) = fun v => y v ⊞₂ α • B.top W :=
    funext fun v => by rw [hB.top, w661912]
  rw [hswap, w661912 _ (w512847 p c y s), ← hB.top]; exact w811068 p hc B.w224517 hk α s

end w357961.w534253.w357961.w080701
