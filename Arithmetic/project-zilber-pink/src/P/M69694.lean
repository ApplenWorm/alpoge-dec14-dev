module
public import P.M54326

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w158941
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : w131897 → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem w797619 (n : ℕ) : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [Fact p.Prime] in
theorem v530330 (θ : ℝ≥0) : (fun i μ => (0 : ℕ → ℝ → ℝ≥0) i μ - θ) = 0 := by
  funext i μ
  simp

include S in
theorem w419353 (θ : ℝ≥0) : w080701.v036057 W θ (0 : W.M.F) = 0 := by
  have h := w870114 S (w797619 1) (w797619 1) θ (j := 0)
  rw [v530330, w549911 S (w352282.w288083 0).w405995, w549911 S (w352282.w288083 1).w405995, w360789] at h
  exact h

theorem w080295 {j : ℕ} (ha : w849085 (j + 1) a) (hc : w849085 (j + 1) c) (θ : ℝ≥0)
    {E E' : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E E')) :
    w080701.v036057 W θ (w255659 S (j + 1) a E ⊞₂ w255659 S (j + 1) c E') =
      w255659 S (j + 1) (fun i μ => a i μ - θ) E ⊞₂ w255659 S (j + 1) (fun i μ => c i μ - θ) E' := by
  have w340815 : w352282.v893965 (w352282.w112442 p j 0 1) (w352282.w835325 p j 0 1) := w352282.w928487 (by norm_num)
  have u0 : w369767 (w352282.w694725 p j 0) := (w352282.w288083 0).w405995
  have u1 : w369767 (w352282.w694725 p j 1) := (w352282.w288083 1).w405995
  have hu : v050344 (w352282.w835325 p j 0 1)
      (w255659 S (j + 1) a (w352282.w694725 p j 0) ⊞₂ w255659 S (j + 1) c (w352282.w694725 p j 1)) :=
    w005887 (((w005909 S ha).eqv.v062926 u0).mono w918754) (((w005909 S hc).eqv.v062926 u1).mono w240671)
  obtain ⟨g, hg, hg'⟩ := w369767.w058781 w340815.w405995 hE
  subst hg hg'
  rw [← (w005909 S ha).eqv g _ u0, ← (w005909 S hc).eqv g _ u1, ← w497732, ← w918049 g (hu.w982659 w340815.w405995.1) θ,
    w870114 S ha hc θ, w497732, (w005909 S (w008136 ha θ)).eqv g _ u0,
    (w005909 S (w008136 hc θ)).eqv g _ u1]

theorem w496677 (a : ℕ → ℝ → ℝ≥0) (E : w131897 → ZMod (p ^ 0)) : w255659 S 0 a E = 0 := by
  simp [w255659, w381257]

end w883580.Cone.w158941
