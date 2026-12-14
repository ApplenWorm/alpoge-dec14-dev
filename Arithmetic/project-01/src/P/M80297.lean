import P.M48317
import P.M67270
set_option autoImplicit false

open w249175 w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 in
theorem w249175.P.w185030 (w396612 : w249175.w324977) (w530000 : w249175.w020474) (sub : w249175.w456900) : w249175.w586541 := by
  intro g I G _ _ e Λ u H ϑ x f W ρ I' _ H' z Γ b s d st w379032 q
  have w986635 : w911996 e Λ u H x := ⟨ϑ, f.w589363, f.ne, f.val⟩
  obtain ⟨w769879, t, n, -⟩ := s.ex
  exact w838246.v044035 (R := fun K a => ∃ (J : Type) (_ : Fintype J) (y : G → J → Q), w911996 e Λ u K y ∧ a = w626589 (ht ∘ y)) f.base f.w589363.w735293 t.w735293
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => v.trans (((w396612.2 g G e Λ u f.base J J' _ _ y y' p p').2.1 rfl).trans v'.symm))
    (fun ⟨J, _, y, p, v⟩ ⟨J', _, y', p', v'⟩ => ⟨_, inferInstance, _, (w396612.2 g G e Λ u f.base J J' _ _ y y' p p').1,
      (congrArg₂ _ v v').trans (funext fun a => ((w396612.2 g G e Λ u f.base J J' _ _ y y' p p').2.2 a).symm)⟩)
    ⟨I, inferInstance, x, w986635, rfl⟩ ⟨I', inferInstance, z, s, rfl⟩ (w530000 g G e Λ u f.base I H x w986635).1.2
    (fun N m => (w396612.1 g I G e Λ u H ϑ x f g I G e Λ u H ϑ x f rfl N m).imp fun k w => ⟨w.1, I, inferInstance, x ∘ k, w.2, w838246.w009259 _ k⟩)
    (w838246.w713764 b.w502884 b.form fun _ a _ c => w838246.int t (n 0) a c) st w379032 q
    fun U m m0 r w => sub g G e Λ u f.base I H ϑ x U m f.w589363 f.ne f.val f.inj m0 r fun c k p v => d c k p fun a o => v a (w a o)
