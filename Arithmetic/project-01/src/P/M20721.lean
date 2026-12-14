import P.M83250
import P.M18145
set_option autoImplicit false

noncomputable section
namespace w249175.P
open CategoryTheory AlgebraicGeometry w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module Additive NumberField
open w439130.w611278 (w864268)

theorem w839332.v062926 {K : w186652} {A : w864268 K} (g : v419327 K) (P : w249175.v542217 A) : g • up A P = up A P := v790910.w300491.ext (by
  show Spec.map (CommRingCat.ofHom (g.1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left =
    Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ (toMul P).left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, v790910.w815726])

theorem w757149 (w661475 : w249175.w573538) (hk : w249175.w678707) (w329105 : w249175.w523965) (w031015 : w249175.w357499) (w715738 : w249175.w188430) (w074208 : w249175.w974965) (w648953 : w249175.w878822) (ind : w249175.w226838) (w051849 : w249175.w826379) (gen : w249175.w802107)
    (w763651 : w249175.w937554) (rat : w249175.w275580) : w249175.w752352 := by
  intro K _ A m c s hA t H t0 ge w636601
  obtain ⟨⟨L, hL⟩, T, _, x, τ, ρ, pt⟩ := w715738 _ s.e s.W s.κ s.ε s.θ s.w457948
  have w457948 := w763651 K A m c s T x τ ρ pt hA
  obtain ⟨ψ, e1, -, w694113, -⟩ := w648953 K A m c s
  obtain ⟨F, hF⟩ := ind K A m c s T x τ ρ pt
  obtain ⟨w674330, w399631, -, w532452, -⟩ := hF (ψ 4) (e1 4).1
  obtain ⟨c1, c2, w915672, -⟩ := (w074208 K A m c).2.2 s.y s.emb.w074208
  obtain ⟨N, w314287, w900349, hN⟩ := w329105 _ T _ s.k _ _ x _ τ w457948 K (w207321 A) (fun γ => DistribMulAction.toAddEquiv (w207321 A) (w670872 le_rfl γ)) (F (ψ 4))
    (up A '' {P | c.v599583 P ≤ t}) (17 * t) H (w532452 w694113) (mul_nonneg (by norm_num) t0) w636601 (by
      rintro _ ⟨P, hP, rfl⟩
      obtain ⟨r1, r2⟩ := rat K A m c s T x τ ρ pt (ψ 4) (e1 4).1 _ 1 w674330 (e1 4).2 P
      have hP' : c.v599583 P ≤ t := hP
      rw [Nat.cast_one] at r2
      exact ⟨fun γ => w839332.v062926 _ P, r1, r2.trans (by linarith)⟩)
  obtain ⟨S, s1, s2⟩ := w839332.w869194 K N w314287
  refine ⟨S, fun w hw γ hγ ⟨p, hp, e, h1, h2⟩ n P hn hP => ?_, ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := w839332.w031609 e
    have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
    obtain ⟨σ, hσ⟩ : ∃ σ : Q ≃ₐ[K] Q, σ = AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ := ⟨_, rfl⟩
    have key : ∀ P' ∈ AddSubgroup.closure {P' | ∃ (f : w707904 A) (b : w207321 A) (n' : ℕ), IsMonHom f ∧ b ∈ v510590 s.y (AddSubgroup.closure (up A '' {P | c.v599583 P ≤ t})) ∧
        ¬ p ∣ n' ∧ n' • b = 0 ∧ P' = push f b}, w670872 le_rfl σ • P' = P' := fun P' h => by
      induction h using AddSubgroup.closure_induction with
      | mem _ h =>
        obtain ⟨f, b, n', f1, w747348, w583709, w462446, rfl⟩ := h
        have w810668 : w670872 le_rfl σ • b = b := hN v v1 ((v3 N).2 (nd N (s1 w hw))) σ n' b (fun z a => by rw [v2] at a ⊢; rw [hσ]; exact h2 z a) ((v3 n').2 w583709) w462446
          (((w031015 (w207321 A) _ _ s.y (x ∘ F (ψ 4)) σ.toRingEquiv (DistribMulAction.toAddEquiv (w207321 A) (w670872 le_rfl σ)) (fun a => ⟨c1 a, (w457948.ext L hL).ne _⟩) c2 w399631
            (w915672 (w670872 le_rfl σ))).1 _).2 w747348)
        rw [← (w051849 K A m c s f f1).2.1, w810668]
      | zero => exact smul_zero _
      | add _ _ _ _ a b => rw [smul_add, a, b]
      | neg _ _ a => rw [smul_neg, a]
    have := key P (gen K A m c s _ ge p n hp.out (nd n hn) P hP)
    rw [hσ] at this
    exact this
  · exact w839332.v952775 _ _ _ _ _ finrank_pos s.fd.2 (w661475.1 1 5 _ _ (by decide) (lt_ack_right 5 A.dim).le) (le_trans (le_add_left (by decide)) (w661475.2.1 5 _))
      ((w661475.2.2.1 5 _ _ le_rfl).trans ((w661475.2.2.2.2.1 _ (by decide) _ (ack_pos 5 A.dim)).trans (w839332.w075445 A.dim))) H t _ _
      ((hk _ Unit _ 0).1.trans (w636601 0 Fin.elim0)) t0 w900349 s2

end w249175.P
