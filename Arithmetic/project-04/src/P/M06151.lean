import P.M89375

noncomputable section

namespace w439130.w680124

open MvPolynomial V.w618655 w772194 w494928 w719066

theorem w772872 : w719066 := by
  intro w080602 hPG w805107 G w755951 g M E hMg hE F _ _ σ θ hθ y hy w869464
  rcases w750075 w080602 w755951 hMg hE σ hθ hy with hle | ⟨k, _, η, b, hk, w370142, w661533, w005232, hgen⟩
  · exact hle
  exfalso
  obtain ⟨-, w661533⟩ := w661533
  let w946125 : k := ⟨σ θ, hk⟩
  have w682047 : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin (M + 1)) k),
      f.IsHomogeneous a → aeval η f = 0 → aeval x f = 0) → x ∈ w097496 (σ θ) E := by
    intro x hx0 hx
    refine ⟨hx0, fun P hP => ?_⟩
    obtain ⟨a, ha⟩ := hE P hP
    have h1 := hx a (w851589 w946125 P) (w650345 w946125 ha.1) (by rw [w423085]; exact w661533 P hP)
    rw [w423085] at h1
    exact h1
  refine hgen ?_
  rcases w869464 with w986768 | ⟨s, a, h, w365541, w107972, w534046⟩
  · exact w805107 k (M + 1) _ η b w986768 w370142 w682047
  · refine hPG k (M + 1) _ {x | v080867 (σ θ) x h = 0} η b a (w851589 w946125 h) w534046 w370142 w682047
      (w650345 w946125 w365541.1) (fun x hx => by rw [w423085]; exact hx) fun h0 => w107972 ?_
    have h1 := w005232 a (w851589 w946125 h) (w650345 w946125 w365541.1) h0
    rw [w423085] at h1
    refine (map_eq_zero σ).mp ((w306758 σ _ h).trans (Eq.trans ?_ h1))
    refine congrArg (fun f => aeval f h) (funext fun o => ?_)
    cases o <;> rfl

end w439130.w680124
