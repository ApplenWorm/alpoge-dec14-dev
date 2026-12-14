module
public import P.M31510
public import P.M48481

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField IsDedekindDomain w607049

theorem w129655 {G G' : ℕ → ℕ} (w513829 : w439130.V.w618655.v383889 4 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    w321453 G ((w618655.w762873 (w618655.w394852 G))^[j] (w618655.w988167 g)) ≤ G' g := by
  have h := (w429341 w513829 g 0 j hj).1
  simp only [w439130.V.w618655.w300917, add_zero] at h
  refine le_trans ?_ h
  unfold w321453 w618655.w322070
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem w473788.w522358 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) : 0 ≤ ω.w166049 z :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le

end w387988.w430892
