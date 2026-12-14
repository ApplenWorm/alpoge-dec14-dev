module
public import P.M30550
public import P.M13572

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655 NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {E : F[X][Y]}
  (hE : w309741 x y E) (w845739 : (w438057 F J).w284285.size E ≤ G^[i] b)
include hG hE w845739

theorem w309741.w667812 {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, w698571 F J x y (G^[i] b) (u a)) :
    ∃ z : ι → ι → F, (∀ a l, (w438057 F J).size (z a l) ≤ G^[i + 22] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  obtain ⟨N, M, hMs, hM⟩ := w309741.w755145 hG hE w845739 hι hu
  obtain ⟨z, hzs, hz⟩ := w464635 hG (hG.up hι (by omega)) hMs
  exact ⟨z, fun a l => hG.up (hzs a l) (by omega), fun c => (hM c).trans (hz c)⟩

end w439130.w250134
