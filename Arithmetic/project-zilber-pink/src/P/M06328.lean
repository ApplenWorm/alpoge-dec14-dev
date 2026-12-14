module
public import P.M10656
public import P.M45975
public import P.M19347

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w551565
open w357961 w357961.w080701 w903466 v767560 w357961.w080701.w714229

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (B : w052702 p M)

theorem w141797 {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, v010796 B γ (y v)) (s : OnePoint (ZMod p)) :
    v812354 p N (fun v => (ω v • w714229.v957874 B γ v ⊞₂ β v • w714229.V B γ) ⊞₂ y v) s =
      (w322081 N ω • w803705 B γ (w827764 N ω s) ⊞₂ v812354 p N y s) ⊞₂
        (∑ v ∈ N, (ω v * (1 / 2) + β v)) • w714229.V B γ := by
  have hV : w560912.w880964 (V B γ) (V' B γ) := w816516 B hγ
  have w068746 : ∀ (a : ℝ≥0) u, w903466.w478944 (V B γ) (V' B γ) (a • w803705 B γ u) := fun a u =>
    w794968 (w770024 B hγ hγ u).1 a
  have hA : ∀ v ∈ N, (ω v • w714229.v957874 B γ v ⊞₂ β v • w714229.V B γ) ⊞₂ y v =
      (ω v • w803705 B γ v ⊞₂ y v) ⊞₂ (ω v * (1 / 2) + β v) • w714229.V B γ := by
    intro v w573381
    rw [← (w354287 B hγ v).1, w658576, smul_smul, w539883.w752517]
    exact w064070 hV (w068746 _ v) (v010796.w770024 hγ (hy v w573381)) _
  rw [w996528 N s hA,
    w076782 hV (fun v w573381 => w882519 hV (w068746 _ v) (v010796.w770024 hγ (hy v w573381)))]
  congr 1
  unfold v812354
  have h := w332306 p (w136977 B) (w906104 (B := B) hγ hI) N
    (fun u => y (Function.invFun (v343061 (K := w702044 p) p) u)) (fun v w573381 => by simpa using v010796.w980652 hγ (hy v w573381)) ω
    (fun u => ω (Function.invFun (v343061 (K := w702044 p) p) u)) (fun v _ => by simp) s
  simpa using h

end w883580.Cone.w551565
