module
public import P.M31794
public import P.M83050

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem w395697 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) {u v : v617641} (huv : v617641.v500975 p u ≠ v617641.v500975 p v) {a : w228079 r}
    (ha : w192414 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : v617641) :
    w560912.w746031 (v749107 S U lam ι r u) (v749107 S U lam ι r v) (w497057 S 1 a (v558972 ι r) w) := by
  have w825371 := w852526 S (ι := ι) (r := r) hW hUo hUI w112801 huv
  rw [w825371.w584887]
  have h1 := w139609.w039047 S (ι := ι) hW hUo hUI w112801 ha haU w u
  have h2 := w139609.w039047 S (ι := ι) hW hUo hUI w112801 ha haU w v
  have h3 := w825371.w572674 (w497057 S 1 a (v558972 ι r) w)
  linarith

end w920300.w047857.w204877
