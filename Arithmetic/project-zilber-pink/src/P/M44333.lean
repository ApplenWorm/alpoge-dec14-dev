import P.M93851
import P.M80317

set_option autoImplicit false
namespace w581521.v405338
open Set w810138.F v805736.w446365 w474055

theorem w554172 : w804467 := fun n1 A G _ a Λ X 𝓕 𝓕' w060384 w203621 c n s1 s2 w624511 => by
  have w309973 := fun {W} (w : w810138.F.w989219 X 𝓕 W) => w563542 c.cl n1 n c.act c.w590779 (fun S u γ _ => s1 S u γ) s2 w624511 w
  have := c.fin
  have m : ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ s : Set (G ⧸ Λ),
      w730013 a V s ∈ 𝒦 := fun 𝒦 k V v s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [w730013, biInter_empty, inter_univ]
    | insert _ _ ih => rw [w730013, biInter_insert, inter_left_comm]; exact (k _ ((k V v).1 _)).2 _ ih
  have w833695 := fun {W} (w : w810138.F.w989219 X 𝓕 W) => w997941 c.act (w253824 w.1)
  refine ⟨fun V W => w807418 c n1 n w309973, fun 𝒦 k V v W w => have i := m 𝒦 (fun V v => (k V v).2) V v _
    ⟨_, i, up c n1 n w309973 (k V v).1 (k _ i).1 w⟩, fun Z W z w h => ⟨⟨w, (w833695 w).trans h.1.2⟩, fun Y y l => c.strict n.wf w.1 y.1 l
      ((w833695 y.1).trans (h.2 ⟨c.v121055 y.1, (w081381 y.2).trans ((c.cl Z).1 z).2.subset⟩ (w081381 l)))⟩, fun Z W z h =>
    ⟨{q | W ⊆ w344057 a Z q}, ⟨c.v121055 h.1.1, w081381 (subset_inter h.1.2 (subset_iInter₂ fun _ u => u))⟩, fun Y' y l => ?_⟩⟩
  obtain ⟨Y, w223984, y2, rfl⟩ := w005625 c.cl n1 n c.act c.w590779 y.1
    (m {V | w810138.F.v556251 X 𝓕 V} (fun V v => ⟨c.mv V v, fun V' => (n1 A X 𝓕 n).1 V V' v⟩) Z z _) y.2
  obtain ⟨γ, t, b⟩ := w037154 n1 n c.w590779 h.1.1 w223984.1 ((w833695 h.1.1).trans l)
  exact (w050791 c.act t (w253824 w223984.1)).superset.trans
    (w081381 (h.2 ⟨w357232 c.act c.w590779 t w223984, v037707 c z h.1.2 b y2⟩ b))

end w581521.v405338
