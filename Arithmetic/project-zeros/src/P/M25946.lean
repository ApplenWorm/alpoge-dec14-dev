module
public import P.M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w694982

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]


theorem w439253 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {E : w131897 → Γ'} (h : w369767 E) {f : Γ' → Δ'}
    (hf : Function.Bijective f) : w369767 (f ∘ E) :=
  h.comp (w357961.w080701.w546029 (Equiv.ofBijective f hf))

theorem w254399 (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : w131897 → Γ} {X : w131897 → Δ}
    (h : w369767 (v908891 A X)) : ∃ U : w131897 → Φ, w369767 (v908891 (v908891 A U) X) := by
  obtain ⟨U, hU, hi⟩ := w264918 Φ h.1
  have h3 : w369767 (v908891 U (v908891 A X)) := w250976.2 ⟨hU, h, hi⟩
  exact ⟨U, w439253 h3 (f := fun x => ((x.2.1, x.1), x.2.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.1.2, x.1.1, x.2), fun _ => rfl, fun _ => rfl⟩)⟩

theorem w848358 (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : w131897 → Γ} {X : w131897 → Δ}
    (h : w369767 (v908891 A X)) : ∃ U : w131897 → Φ, w369767 (v908891 A (v908891 X U)) := by
  obtain ⟨U, hU, hi⟩ := w264918 Φ h.1
  have h3 : w369767 (v908891 U (v908891 A X)) := w250976.2 ⟨hU, h, hi⟩
  exact ⟨U, w439253 h3 (f := fun x => (x.2.1, x.2.2, x.1))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩)⟩

theorem w143741 {Γ' : Type} [Fintype Γ'] {act : Γ' → Δ → Γ'}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : w131897 → Γ'} {X : w131897 → Δ} (h : w369767 (v908891 A X)) :
    w369767 (v908891 (fun o => act (A o) (X o)) X) := by
  refine w439253 h (f := fun p : Γ' × Δ => (act p.1 p.2, p.2)) ⟨?_, ?_⟩
  · rintro ⟨a, d⟩ ⟨a', d'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    rw [(hb d).1 h1]
  · rintro ⟨c, d⟩
    obtain ⟨a, ha⟩ := (hb d).2 c
    exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩

omit [Fintype Γ] [Fintype Δ] in
theorem w200806 {Γ' : Type} (Z : w131897 → Γ') (u u' : w.A.M.F) : dist (w831599 Z u) (w831599 Z u') ≤ dist u u' := by
  simpa [w831599] using (v767560.w576907 ((w140289 Z).1.w014900 (w140289 Z).2)).dist_le_mul u u'

omit [Fintype Γ] [Fintype Δ] in
theorem w803767 {w643525 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => w643525 a d)
    (A : w131897 → Γ) (X : w131897 → Δ) (u : w.A.M.F) :
    w831599 (v908891 X fun o => w643525 (A o) (X o)) u = w831599 (v908891 X A) u := by
  refine w542026 (fun o o' e => ?_) (fun o o' e => ?_) u
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by rw [e.1, e.2]⟩
  · simp only [Prod.mk.injEq] at e ⊢
    refine ⟨e.1, (h₀ (X o)).1 ?_⟩
    simp only
    rw [e.2, e.1]

theorem w432844 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {w643525 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => w643525 a d) (hfst : ∀ p d, (act p d).1 = w643525 p.1 d)
    {ξ : w889322 w (Γ × Φ)} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le w643525 (push ξ) y δ := by
  refine ⟨h₀, fun A X w611673 => ?_⟩
  obtain ⟨U, hU⟩ := w254399 Φ w611673
  obtain ⟨hAU, hX, hi⟩ := w250976.1 hU
  have w286148 : (fun o => act (v908891 A U o) (X o)) =
      v908891 (fun o => w643525 (A o) (X o)) (fun o => (act (A o, U o) (X o)).2) :=
    funext fun o => Prod.ext (hfst _ _) rfl
  have hU' := w143741 h.1 hU
  rw [w286148] at hU'
  obtain ⟨w610278, -, hi'⟩ := w250976.1 hU'
  have hd := h.2 (v908891 A U) X hU
  rw [w286148] at hd
  have w974855 : w521195 (y.Y X) := w755866 w.A.prod (y.mean X hX)
  have p1 := w680648 hi.symm (fun _ _ e => congrArg Prod.fst e) w974855 (y.fix X hX) (ξ.fix _ hAU)
  have p2 := w680648 hi'.symm (fun _ _ e => congrArg Prod.fst e) w974855 (y.fix X hX) (ξ.fix _ w610278)
  rw [w803767 h₀] at p2
  rw [w870069 ξ A U hAU, w870069 ξ _ _ w610278, w661912 _ (y.Y X), w661912 _ (y.Y X), ← p1, ← p2]
  refine (w200806 _ _ _).trans ?_
  rw [w661912 (y.Y X), w661912 (y.Y X)]
  exact hd

theorem w892136 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {w643525 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = w643525 a p.1) {ξ : w889322 w Γ} {y : w889322 w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le w643525 ξ (push y) δ := by
  have h₀ : ∀ d, Function.Bijective fun a => w643525 a d := fun d => by
    obtain ⟨φ⟩ := ‹Nonempty Φ›
    simpa only [hsnd] using h.1 (d, φ)
  refine ⟨h₀, fun A X w611673 => ?_⟩
  obtain ⟨U, hU⟩ := w848358 Φ w611673
  obtain ⟨hA, w651203, hi⟩ := w250976.1 hU
  have hact : (fun o => act (A o) (v908891 X U o)) = fun o => w643525 (A o) (X o) :=
    funext fun o => hsnd _ _
  have hU' := w143741 h.1 hU
  rw [hact] at hU'
  obtain ⟨hA', -, hi'⟩ := w250976.1 hU'
  have hd := h.2 A (v908891 X U) hU
  rw [hact] at hd
  have p1 := w680648 hi (fun _ _ e => congrArg Prod.fst e) (w755866 w.A.prod (ξ.mean A hA)) (ξ.fix A hA)
    (y.fix _ w651203)
  have p2 := w680648 hi' (fun _ _ e => congrArg Prod.fst e) (w755866 w.A.prod (ξ.mean _ hA'))
    (ξ.fix _ hA') (y.fix _ w651203)
  have e : ∀ u : w.A.M.F, w831599 (v908891 (fun o => w643525 (A o) (X o)) X) u = w831599 (v908891 A X) u := by
    intro u
    rw [w542026 (Z' := v908891 X fun o => w643525 (A o) (X o)) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩), w803767 h₀,
      w542026 (Z := v908891 X A) (Z' := v908891 A X) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)]
  rw [e] at p2
  rw [w870069 y X U w651203, ← p1, ← p2]
  exact (w200806 _ _ _).trans hd

theorem w452072 {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {w643525 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => w643525 a d)
    (hfst : ∀ p r, (act p r).1 = w643525 p.1 r.1) {ξ : w889322 w (Γ × Φ)} {y : w889322 w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le w643525 (push ξ) (push y) δ :=
  w892136 (act := fun a r => w643525 a r.1) (fun _ _ => rfl)
    (w432844 (w643525 := fun a r => w643525 a r.1) (fun r => h₀ r.1) hfst h)

end w920300.v477383.w694982
