import Mathlib
set_option autoImplicit false

namespace w249175.P.v064807
open CategoryTheory NumberField IsDedekindDomain
theorem v939934 {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] {G H : Grp C} (e : G ≅ H) : ∃ f : G.X ≅ H.X, IsMonHom f.hom :=
  ⟨(Grp.forget C).mapIso e, inferInstanceAs (IsMonHom e.hom.hom.hom)⟩
theorem v236714 {K : Type} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))} {H : ℝ} (h : ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) {n : ℕ} (l : ⌈Real.exp H⌉₊ ≤ n)
    {w : HeightOneSpectrum (𝓞 K)} (m : w ∈ S) : (n.factorial : 𝓞 K) ∈ w.asIdeal := by
  have p : 0 < Ideal.absNorm w.asIdeal := Nat.pos_of_ne_zero fun z => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 z)
  have := (Real.log_le_iff_le_exp (Nat.cast_pos.2 p)).1 ((Finset.single_le_sum (f := fun w : HeightOneSpectrum (𝓞 K) => Real.log (Ideal.absNorm w.asIdeal))
    (fun _ _ => Real.log_natCast_nonneg _) m).trans h)
  exact w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast (Nat.dvd_factorial p ((Nat.cast_le.1 (this.trans (Nat.le_ceil _))).trans l))) w.asIdeal.absNorm_mem
end w249175.P.v064807
