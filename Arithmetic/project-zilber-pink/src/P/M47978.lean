import P.M42255
import P.M28264
import P.M60748
import P.M83979

set_option autoImplicit false
namespace w837530.w973823
open w581521 w175273 w175273.w892357
theorem v858588 (a : w481439) {g r M : ℕ} {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) (M0 : 0 < M)
    (h3 : 3 ∣ M) (go : ∃ c 𝒯, w228282.w767388 g M c 𝒯) (w097175 : ∃ 𝒯, w810138.F.v827334 (B.X r) (w228768 (w228282.co M) θ) 𝒯) 
    (al : ∀ (l : B.L r) x, w496948 l x → w810138.F.w989219 (B.X r) (w810138.F.w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) ∧
      w810138.F.dim (B.X r) (w810138.F.w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) = w457948 l x) : w779333 B r M θ := by
  refine ⟨⟨M0, h3, go, _, b⟩, w097175, fun x u z v => ?_, al⟩
  obtain ⟨c, 𝒮, go⟩ := go
  obtain ⟨_, w097175⟩ := w097175
  have w841755 := a.b.w860498 g r M c 𝒮 go
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := w175273.M.w643348 p (w097175.ne _ v)
    obtain ⟨γ, c, e⟩ := w841755.sep _ u.1 _ v.1 p1
    obtain ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    exact ⟨γ, c, δ, d, x, rfl, Prod.ext e e'⟩
  · rintro ⟨γ, c, δ, d, y, rfl, rfl⟩
    exact w175273.T.w390009 (((w841755.mem γ).1 c).2 _ u.1) ((b.sep _ u.2 _ v.2).2 ⟨δ, d, rfl⟩)
theorem w419095 {r : ℕ} : ∀ S ∈ (⊥ : w228282.Sub r), S.IsSymm := fun S u => by rw [show S = 0 from u]; exact Matrix.isSymm_zero
theorem w921768 (a : w481439) (f : w740358.w409063 7) : w860035 := fun g M l r B κ _ θ 𝒯 b =>
  have h3 := w740358.v395425 l
  (f.lb.w248965 g M l r ⊥ w419095).elim fun 𝒟 =>
    v858588 a b l.1 h3 (f.lb.good g M l) (f.w914363 g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (f.w084031 g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b)
theorem w492887 (a : w481439) (w318025 : w262357) (w914363 : w918180) (al : w809032) : w995626 := fun g =>
  w228282.w143928.mono (w228282.w143928.v873474 (w228282.w143928.v873474 (a.b.w043067 g) (a.b.w866508 g)) (w228282.w143928.v873474 (w914363 g) (w084031 a w318025 w914363 al g)))
    fun _ M0 ⟨⟨go, mu⟩, w914363, al⟩ h3 r B κ _ θ 𝒯 b => (mu r ⊥ w419095).elim fun 𝒟 =>
      v858588 a b M0 h3 go (w914363 r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (al r ⊥ 𝒟 h3 B κ θ 𝒯 b)
end w837530.w973823
