import P.M99403
import P.M72673

set_option autoImplicit false
namespace w341306.w618655
open MvPolynomial

theorem w641082 : w269634 := by
  intro n d N A _
  refine ⟨fun y => ⟨w570065.hom _, fun h k _ φ x _ hx => _root_.funext fun i => w570065.v665726 φ x (h i) hx, fun B _ φ => ?_⟩, fun F G hF hG => ?_⟩
  · have e1 : w596710 (φ ∘ y) = map φ (w596710 y) := by
      simp only [w596710, map_sum, map_mul, map_prod, map_C, map_X, Function.comp_apply]
    have e2 : ∀ i j, w228827 (φ ∘ y) i j = map φ (w228827 y i j) := fun i j => by
      simp only [w228827, map_sum, map_mul, map_prod, map_C, w570065.opt, Function.comp_apply]
    have w694113 : ∀ i, (X i ^ N = ∑ j, w228827 (φ ∘ y) i j * pderiv j (w596710 (φ ∘ y))) ↔
        map φ (X i ^ N) = map φ (∑ j, w228827 y i j * pderiv j (w596710 y)) := fun i => by
      simp only [e1, e2, map_sum, map_mul, map_pow, map_X, pderiv_map]
    exact ⟨e1, fun h i => (w694113 i).2 (congrArg _ (h i)), fun hφ h i => map_injective φ hφ ((w694113 i).1 (h i))⟩
  · obtain ⟨a, ha⟩ := w570065.v489398 hF
    choose b hb using fun i j => w570065.v185148 (hG i j)
    exact ⟨Sum.elim a fun q => b q.1.1 q.1.2 q.2, ha, _root_.funext fun i => _root_.funext fun j => hb i j⟩

end w341306.w618655
