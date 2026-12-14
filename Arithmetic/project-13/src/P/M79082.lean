import P.M31250
import P.M31552

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w576900

namespace w877358
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def w057773 (l : L) (h : 0 < dep l) : v973332 dep := ⟨(l, 0), h⟩

theorem w390454 (l : L) (h : 0 < dep l) : (w317477 p dep K l).coeff 0 = X (w057773 l h) := by
  simp only [w317477, WittVector.coeff_mk]
  exact dif_pos h

theorem w382667 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (w057773 l h) ^ p ^ m) ^ j : v129527 K dep) ∈ w548977 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := w270500.w236240 (p := p) (K := K) (ω := ω) (w057773 l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * w269440 p (w057773 l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact w595802 (e ▸ h1) j

theorem w260367 [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : w300491 p L K} {Q : v129527 K dep}
    (h : v159054 dep K y Q ∈ w360719 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : v129527 K dep) : R * Q ^ a * R' ∈ w084218 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine w270185 hω ?_ _
  rw [w084218, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact w270500.w778541 (w034142 h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

end w877358
open w877358

end w439130.w949381
