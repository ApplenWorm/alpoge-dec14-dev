import P.M42459
import P.M83603
import P.M66285
import P.M10951
import P.M36398
set_option autoImplicit false

open w242173.K

theorem w249175.w612562.v046139 {g : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} (h : w421579 W) : Continuous (v821038 4 W) := by
  have d : Differentiable ℂ (w619250 4 W) := differentiableOn_univ.1
    (w706034 (Ω := fun _ => W) (z := fun u : Fin g → ℂ => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 4).differentiableOn
  refine continuous_pi fun b => w750543.v887515 (Ω := W) (k := ((4 : ℕ) : ℝ) ^ 2) ⟨fun z => w619250 4 W z b, differentiable_pi.1 d b, fun a => ?_⟩
  rw [Complex.ofReal_pow, Complex.ofReal_natCast]
  exact congrFun (h.w176660 4 a) b

theorem w249175.P.w715738 : w249175.w188430 := by
  intro h e W c ε θ w457948
  obtain ⟨⟨L, hL⟩, T, x, τ, h1, h2, h3⟩ := w249175.w612562.v537254 e (AddMonoidHom.mk' w123946.v382633 w892023.w715514) w892023.w983094 (w249175.w612562.v046139 w457948.sg) (w239205.T.w993465 w457948.sg).ne (w357067.w173335.w038077 w457948)
    (fun i i' => by
      obtain ⟨P, p, q⟩ := (w239205.T.w993465 w457948.sg).law i i' Fin.elim0
      obtain ⟨M, hM⟩ := w249175.w612562.v923275 p
      exact ⟨M, fun a b => (hM _ _).symm.trans ((q a b).trans (mul_one _))⟩)
    (w239205.T.w433119 h) fun v l m => by
      obtain ⟨l, rfl⟩ := w239205.T.w407663.w803498.1 m
      exact ⟨_, w457948.sg.w520184 (by decide) v l⟩
  exact ⟨⟨L, fun a b => funext (hL a b)⟩, T, inferInstance, x, τ, T.subtype, Subtype.val_injective, h1, h2, fun v c η q => ⟨⟨_, h3 v c η q⟩, rfl⟩⟩
