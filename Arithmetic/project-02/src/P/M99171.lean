import P.M90605
import P.M46707
import P.M94796

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial w387988.w430892
  w439130.V.w618655

open w838756 in
theorem w480293 : w598671 := by
  intro w290048 presentation w634787 G G' w513829 resize approx g K _ θ A r c hc n σ e hn w845741 w619246 F _ h P z hz w713276 V
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, w270241, w947525, hgen, hf⟩ :=
    v028541 w290048 presentation w634787 resize hc
  letI : Algebra K F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K F v864631 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w070144 := (hf P _).2 hz
  have w333658 : z ≠ 0 := fun h0 => w070144.v915263 (funext fun l => by simp [h0])
  have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have h1 := w070144.v754373 hρ i
    rw [show (fun l => (z l : v864631)) = algebraMap F v864631 ∘ z from rfl, aeval_algebraMap_apply] at h1
    exact (algebraMap F v864631).injective (h1.trans (map_zero _).symm)
  have hg := v190449 w513829 g
  have hA := approx (G g) K θ r (Fin m) ρ hρ ω G₁ span closed hΛ w270241 (w281304 hg w947525) L o ζ hgen
    (Fin n) σ e w845741 (by rw [Fintype.card_fin]; omega) (fun i => w587752 hg (w619246 i)) F z w333658 hzρ w713276 V
  refine hA.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (logHeight_nonneg z))
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _)))
    (mul_le_mul_of_nonneg_right ?_ (by linarith [w439130.V.v878938.w441119 F])))
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hg 1)
  · exact_mod_cast w795937 w513829 g
  · exact_mod_cast w074352 w513829 g _

end w630365
