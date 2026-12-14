import P.M94713
import P.M90966

set_option autoImplicit false
namespace w675311
open MvPolynomial w341306

theorem w599328 : w341306.w711768 → w519771 → w274341 → w962625 → w582685 → w326511 → w994444 → w062159 := by
  intro w582664 w537118 gb fb mv w871141 w942729 N n d a b K J _ _ G ⟨w002935, w395834, lin, top⟩
  refine ⟨fun L _ φ => ?_, fun G' g e => ?_⟩
  · let _ := φ.toAlgebra
    obtain ⟨e1, -, -, w033666⟩ := (gb N K J G).2.2.2 L φ
    have e2 : v609327 (gen (w910061 φ G)) = (v609327 (gen G)).map (map (algebraMap K L)) := (congrArg v609327 e1).trans (fb N K L (gen G)).2.1
    have w207706 := (fb N K L (v609327 (gen G))).2.2
    refine ⟨w033666 n d a b w002935, ?_, ?_, ?_⟩
    · rw [e1]
      exact ((w537118 N K (gen G)).2.2.2.2.2.2 L φ).2.2.2.1 w395834
    · rw [e2]
      exact w843129.v642264 w207706 lin
    · rw [e2]
      exact w843129.v657442 w207706 top
  · obtain ⟨-, -, -, w258653, w743280, -, -, w844132, -⟩ := mv N K (gen G) g
    obtain ⟨-, w066881, -, -, -, -, -, -, w475316⟩ := mv N K (v609327 (gen G)) g
    have e1 : gen G' = move g (gen G) := by
      rw [← w743280 J G]
      exact (Submodule.span_span_of_tower K (v288669 N K) _).symm.trans
        ((congrArg (fun S : Submodule K (v288669 N K) => Submodule.span (v288669 N K) (S : Set (v288669 N K))) e).trans (Submodule.span_span_of_tower K (v288669 N K) _))
    have h : ∀ j, (G' j).IsHomogeneous d := fun j => by
      have l : Submodule.span K (Set.range fun j => subst g.val (G j)) ≤ homogeneousSubmodule (Fin N) K d :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (w582664 N K (G j)).2.2.1 g.val d (w002935.1 j))
      exact l (e.le (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨e₀, γ, c⟩ := w002935.2.2
    obtain ⟨e', γ', c', -⟩ := (w871141 N n a b K (gen G) g).1 e₀ γ c
    refine ⟨⟨h, (w942729 N _ K J J G G' g e1).2 w002935.2.1, e', γ', ?_⟩, ?_, ?_, ?_⟩
    · rw [e1]
      exact c'
    · rw [e1]
      exact w844132 w395834
    · rw [e1, w258653]
      exact w475316 (w537118 N K (gen G)).2.1 lin
    · rw [e1, w258653, e]
      intro f m q
      have e2 : subst g.val (subst (g⁻¹).val f) = f := by rw [(w582664 N K f).2.1, Units.inv_mul, (w582664 N K f).1]
      have r := top _ ((w066881 _).1 (e2.symm ▸ m)) ((w582664 N K f).2.2.1 (g⁻¹).val d q)
      have s := Submodule.mem_map_of_mem (f := (aeval (fun i => ∑ j, C (g.val i j) * X j) : v288669 N K →ₐ[K] v288669 N K).toLinearMap) r
      rw [Submodule.map_span, ← Set.range_comp] at s
      rw [← e2]
      exact s

end w675311
