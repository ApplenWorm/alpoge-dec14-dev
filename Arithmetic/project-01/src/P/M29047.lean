import P.M44265
import P.M34360

set_option autoImplicit false
namespace w675311
open MvPolynomial w439130 w439130.w772194

theorem w721223 : w041309 → w069227 → v806492 := by
  intro w511153 w605533 N P u y B k pr w648140 w499379 w779923
  obtain ⟨K, _, _, π, w374330, fr⟩ := w854356.field P pr
  obtain ⟨n, ξ, w170424⟩ := w854356.v469795 fr
  obtain ⟨x, x0, x1, w838305⟩ := w854356.v452872 fr
  obtain ⟨t, Δ, Z, ⟨hd, ⟨Q, hQ, -, w269440⟩, -⟩, hS⟩ := w511153 ℂ K (Option (Fin N)) n ξ (fun o => o.elim (π u)⁻¹ fun i => π (X i))
    ⟨⟨N, x, x0, x1, w838305⟩⟩ w170424
  choose S hS using hS
  have hd' : Δ = Z.w739387 := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _))).symm
  subst hd' hQ'
  obtain ⟨h, h1, h2, h3⟩ := w854356.v537254 fr (W := Z.w715738) (Ω := {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0}) Z.monic ((map_ne_zero_iff _ w170424.1).2 Z.w176771) w269440
    (fun z => w648140 ((w374330 u).1 z)) (fun i => hS (some i)) (hS none) (fun _ => Iff.rfl) (fun x a b => ⟨fun f m => a f ((w374330 f).2 m), b⟩) w499379
    fun x m => w779923 x m.1 m.2
  obtain ⟨e, he⟩ := w605533 n Z
  obtain ⟨F, -, hF⟩ := he h (fun U σ s => h1 U σ s.2.1 s.2.2) h2
  obtain ⟨f, g, w586492, H⟩ := h3 F e hF
  exact ⟨f, g, fun m => w586492 ((w374330 g).2 m), fun z hz => H z fun f a => hz f ((w374330 f).1 a)⟩

end w675311
