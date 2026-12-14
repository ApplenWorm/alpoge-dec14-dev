import P.M18148
import P.M64026
import P.M27906

set_option autoImplicit false

namespace w675311
open MvPolynomial w341306 w803620 w803620.w217887 w675311.w522541

theorem w523830 : v119115 → w005902 → w535217 → v983624 := by
  intro _ u hL E R τ κ' _ _ _ _ _ _ _ _ _ _ t y D w864189 tb w357546 ge gt va q κ w
  have := w684624 w340002 E
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := u.w059037 E R τ κ' t y D w864189 tb w357546 ge gt
  obtain ⟨s₀, hs⟩ := va r ψ bi
  obtain ⟨B, _, _, j, pj⟩ := u.pow.1 E R w357546.fg (Fin s₀ × Fin r)
  let _ : Algebra w340002 B := ((algebraMap E B).comp (algebraMap w340002 E)).toAlgebra
  have : IsScalarTower w340002 E B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z : Equiv.Perm (Fin s₀ × Fin r) → B := fun π => w059037 ψ (j ∘ π) / w059037 ψ j
  obtain ⟨P, n, n0, P0, hP⟩ := hL w340002 B _ _ z (algebraMap E B ∘ Sum.elim b w) fun i => hs B j pj _
  obtain ⟨g, w586492, hg⟩ := hb (Fin (c * n + κ * (n * m)) × Fin s₀)
  obtain ⟨L, _, _, ι, p'⟩ := u.pow.1 E R w357546.fg (Fin (Fintype.card ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r)))
  let _ : Algebra w340002 L := ((algebraMap E L).comp (algebraMap w340002 E)).toAlgebra
  have : IsScalarTower w340002 E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ε⟩ : Nonempty ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r ≃ Fin _) := ⟨Fintype.equivFin _⟩
  have w360757 := w407911 p' ε
  choose α β hα hα' hβ using v357690 (F := w340002) u.pow u.w190975 w357546.fg ge bi pj w360757
  have w277002 : w059037 ψ (ι ∘ ε) ≠ 0 := (u.w190975 w340002 E R w357546.fg ge r ψ bi _ L _ w360757).1
  have w617143 : z 1 = 1 := div_self (u.w190975 w340002 E R w357546.fg ge r ψ bi _ B _ pj).1
  refine ⟨_, n * m, L, inferInstance, inferInstance, inferInstance, inferInstance, ι, (g • w059037 ψ (ι ∘ ε)) ^ n * ∏ ν, α ν (aeval z P),
    Nat.mul_pos n0 hm, p', mul_ne_zero (pow_ne_zero _ (smul_ne_zero w586492 w277002)) (Finset.prod_ne_zero_iff.2 fun ν _ =>
      (map_ne_zero_iff _ (α ν).toRingHom.injective).2 P0), fun D' w900527 i O o => ?_⟩
  have ex : ∀ ν, ∃ π, O.valuation (α ν (z π)) = ht ((α ν : B →+* L) ∘ z) O := fun ν => by
    obtain ⟨x, hx, -, e⟩ := w549013 ((α ν : B →+* L) ∘ z) O
    rcases hx with rfl | ⟨π, rfl⟩
    · exact ⟨1, by rw [w617143, map_one, e]⟩
    · exact ⟨π, e⟩
  choose π hπ using ex
  obtain ⟨v, w573381, le⟩ := w407024 ε (w407024 (v057790 π) (hg L _ (w407911 w360757 (v057790 π)))) D' w900527 O o
  have e1 : g • w059037 ψ ((ι ∘ ε) ∘ v057790 π) = g • w059037 ψ (ι ∘ ε) * ∏ ν, α ν (z (π ν)) := by
    rw [w938532 α hα π, smul_mul_assoc, mul_div_cancel₀ _ w277002]
  rw [e1, map_mul, map_prod] at le
  refine ⟨v, w573381, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_prod]
  refine v761359 (H := ht (algebraMap E L ∘ Sum.elim b w) O) (w414510 _ _) (w942054 ?_) ?_ (fun ν => ?_) le
  · rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · refine Fin.cases ?_ (fun a => w647261 (algebraMap E L ∘ Sum.elim b w) O (.inr a)) i
    rw [show v122109 w 0 = 1 from rfl, map_one, map_one]
    exact w017923 _ _
  · have := w522541.move (α ν : B →+* L) O (hP _ fun a => by
      show α ν (algebraMap w340002 B a) ∈ O
      rw [(α ν).commutes]
      exact o.2 a)
    rw [show (α ν : B →+* L) ∘ algebraMap E B ∘ Sum.elim b w = algebraMap E L ∘ Sum.elim b w from _root_.funext fun a => hα' ν _] at this
    rw [hπ]
    exact this

end w675311
