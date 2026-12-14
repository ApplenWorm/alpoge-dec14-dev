import P.M12865
import P.M09820
import P.M04962

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

theorem w697298 : w399937 := fun g => ⟨w100696 g 2, by
  unfold w100696
  positivity, fun _ h _ _ => w158342 h two_ne_zero even_two⟩

theorem w756777 : w891226 := by
  rintro g τ z z' h ⟨κ, -, e⟩
  obtain ⟨P, hP⟩ := w421579.w867373 h
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨a', rfl⟩ := P.surjective z'
  obtain ⟨d, -, hd⟩ := w637125 (M := 2) h a
  obtain ⟨d', d₀, hd'⟩ := w637125 (M := 2) h a'
  obtain ⟨l, hl⟩ := w629705 h two_ne_zero even_two (a := a') (a' := a) (c := κ * d / d') (funext fun b => by
    have := congrFun e b
    simp only [w352600, hP, hd, hd', Pi.smul_apply, smul_eq_mul] at this ⊢
    refine mul_left_cancel₀ (a := d' * w855666 b) (mul_ne_zero d₀ (w384488 _)) (this.trans ?_)
    field_simp)
  refine ⟨l.1, l.2, ?_⟩
  rw [eq_add_of_sub_eq' hl, map_add, hP, w371225]
  rfl

end w595962
