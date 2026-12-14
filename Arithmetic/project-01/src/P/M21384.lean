import P.M86899
import P.M77763

set_option autoImplicit false
namespace w258468.w058555
open MvPolynomial IntermediateField
theorem top : w258468.w424917 := fun ⟨D, w930378, w996675⟩ ⟨c, cc, core⟩ => by
  refine ⟨fun σ => c (4 * σ + D σ), cc.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (.const 4) .id) w930378), fun k _ _ _ σ N l t ht F hF X cut dom => ?_⟩
  obtain ⟨α, a⟩ := w395834 F hF
  obtain ⟨K, L, _, _, _, _, j, ξ, κ, r, w797567, m, lm, η, f, w015032, s, g⟩ := (w996675 σ).2 k N l X α cut dom
  have nz : ∀ P, aeval ξ P ≠ 0 → ∃ x ∈ X, eval x P ≠ 0 := fun P o => by_contra fun u => o ((g P).2 fun x m => not_not.1 fun w => u ⟨x, m, w⟩)
  obtain o | o := (w803620.v893965.v566686 (F : Set k) X).eq_empty_or_nonempty
  · exact ⟨1, totalDegree_one.trans_le (Nat.zero_le _), nz 1 (by simp), fun x m => (o.le m).elim⟩
  obtain ⟨x, w382937, hx⟩ := v519385 o (b := N + 2) (by simp) (by omega)
  obtain ⟨e, he⟩ := v923275 κ x fun i j => Submodule.span_mono s (a _ ((w382937 i).2 j))
  have f670928 : ∀ i, v749107 N κ (algebraMap (adjoin ℚ t) k ∘ e) i = x i := fun i => funext (he i)
  obtain ⟨n, ln, P, p, d, z⟩ := core (4 * σ + D σ) k K L j m _ N σ r κ ξ η f trivial (by omega) w015032 (adjoin ℚ t) (algebraMap _ k) e
    (fun S => (w715738 (algebraMap (adjoin ℚ t) k) ht Subtype.prop S).map fun f => f.toRingHom.toRatAlgHom) fun i P p => by
      rw [f670928]
      exact (g P).1 p _ (w382937 i).1
  exact ⟨P, d.trans ln, nz P p, (hx n P d).1 (Set.forall_mem_image.2 fun i w => f670928 i ▸ z i w)⟩
end w258468.w058555
