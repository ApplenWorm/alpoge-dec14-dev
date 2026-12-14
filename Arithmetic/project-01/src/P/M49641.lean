import P.M06476
import P.M94108
import P.M82723

namespace w239205

open w217432 Height Matrix

theorem w673792 {A G Γ : Type} [AddCommGroup A] [AddCommGroup G] [Group Γ] {L : AddSubgroup A}
    (π : A →+ G) (hk : π.ker ≤ L) (α : Γ → G →+ G) (h1 : ∀ y, α 1 y = y)
    (hm : ∀ g g' y, α (g * g') y = α g (α g' y))
    (ex : ∀ g a, ∃ a', α g (π a) = π a' ∧ (a ∈ L → a' ∈ L)) :
    ∃ Φ : Γ →* AddMonoid.End (A ⧸ L), ∀ g (a a' : A), α g (π a) = π a' → Φ g a = a' := by
  choose r r1 r2 using ex
  have k : ∀ {a a' : A}, π a = π a' → (a : A ⧸ L) = a' := fun e =>
    QuotientAddGroup.eq_iff_sub_mem.2 (hk (by rw [AddMonoidHom.mem_ker, map_sub, e, sub_self]))
  let φ : Γ → AddMonoid.End (A ⧸ L) := fun g => QuotientAddGroup.lift L
    (AddMonoidHom.mk' (fun a => (r g a : A ⧸ L)) fun a b =>
      k (by rw [map_add, ← r1, ← r1, ← r1, map_add, map_add]))
    fun a ha => (QuotientAddGroup.eq_zero_iff _).2 (r2 g a ha)
  have e : ∀ g (a a' : A), α g (π a) = π a' → φ g a = a' := fun g a a' h => k ((r1 g a).symm.trans h)
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun g g' => AddMonoidHom.ext fun y => ?_⟩, e⟩ <;>
    induction y using QuotientAddGroup.induction_on with | H a => ?_
  · exact e 1 a a (h1 _)
  · exact (e _ a _ (by rw [hm, r1, r1])).trans (e g _ _ (r1 g _)).symm

end w239205
