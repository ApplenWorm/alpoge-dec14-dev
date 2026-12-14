import P.M10298
import P.M35017
import P.M48566
import P.M45138
set_option autoImplicit false

open w249175.P.w393002 in
theorem w249175.P.w892324 : w249175.w697855 := by
  intro k Ω _ h0
  refine v044035 (I := fun p s => ∃ v, w249175.Ab p v ∧ ∀ z, v z ≤ 1 → v (s z - z) < 1) (fun K _ _ => w733392.F.w115251.w493308) (fun L _ p hp d => ?_) k h0
    fun s P l h => ⟨P, l, fun p m => (h p m).elim fun s' a => a.1.elim fun v b => ⟨v, s', b.1, b.2, a.2⟩⟩
  obtain ⟨_, b⟩ := v906890
  have := Fact.mk hp
  by_contra n
  refine w814108.w421137 (K := ⊥) (by rw [b]; exact hp.not_dvd_one) (fun w m g a => by_contra fun o => ?_) d
  obtain ⟨E, a⟩ := a
  obtain ⟨v, v1, v2, v3⟩ := w031609 hp E.e (by simpa using (E.above _).1 m)
  exact n ⟨g.1, ⟨v, ⟨hp, v1, v2⟩, fun z l => by
    rw [v3] at l ⊢
    simpa only [pow_one] using a z l⟩, o⟩
