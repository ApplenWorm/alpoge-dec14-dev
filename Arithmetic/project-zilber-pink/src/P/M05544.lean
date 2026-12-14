module

public import P.M40620

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w266426
open Flat (w844658)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : w930260}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem w169289.w415904 [Nonempty M] (ha : w169289 a μ φ) (w501155 : S → M) {U : Type} [Fintype U]
    [DecidableEq U] [Nonempty U] (y₀ : U → v297605) (hk : ∀ u, w925860 a φ (y₀ u) w501155) (q : Q → v297605)
    (hG : 0 < G) :
    (ext a μ φ w501155 q).ex F G ≤
      a.ex F G * Real.exp ((w844658 (Sum.elim y₀ q) - w844658 y₀) * Real.log (Fintype.card M) / G) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hp := w430269 (μ := μ) (φ := φ) w501155 y₀
  have h1 := (hp.w373349 ha (by rintro (w | u); exacts [w668983 w, hk u])
    fun s => (w033401 w501155 y₀ s).le).w222813 F hG
  let c : ∀ v, (ext a μ φ w501155 y₀).X v → M :=
    fun | .inl _, _ => Classical.arbitrary M | .inr _, m => m
  have hc : (ext a μ φ w501155 y₀).w602114 (univ.map .inr) c := by
    intro x hx u hu v w573381
    obtain ⟨s, rfl⟩ := hp.v688826 hx
    obtain ⟨u, -, rfl⟩ := mem_map.1 hu
    obtain ⟨v, -, rfl⟩ := mem_map.1 w573381
    rfl
  have hr : Set.range (fun v : (univ.map .inr : Finset (ext a μ φ w501155 y₀).V) =>
      (ext a μ φ w501155 y₀).y v) = Set.range y₀ := by
    ext p; constructor
    · rintro ⟨⟨v, w573381⟩, rfl⟩; obtain ⟨u, -, rfl⟩ := mem_map.1 w573381; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨⟨.inr u, mem_map_of_mem _ (mem_univ u)⟩, rfl⟩
  have h2 := w930260.w378895 F _ _ c hc (v₀ := .inr u₀) (mem_map_of_mem _ (mem_univ u₀)) q hG
  rw [w119177 _ _ hr, w119177 _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (w430269 (μ := μ) (φ := φ) w501155 q).w373349 (hp.w426217 (.inr u₀) (c (.inr u₀)) q)
    (by rintro (w | p) s s' h; exacts [h (Sum.inl (Sum.inl w)) rfl, h (Sum.inr p) rfl])
    fun s => ((w033401 (μ := μ) (φ := φ) w501155 q s).trans
      ((w033401 (μ := μ) (φ := φ) w501155 y₀ s).symm.trans
        (w587317 (φ := w725329 a μ φ w501155 y₀) _ _ _ s).symm)).le
  exact (h3.w222813 F hG).trans (h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem w944665 {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X,
      (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act (g : Γ) (x : X) : X := if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have hact (g : Γ) (s) : act g (f s) = f (s.1, g • s.2) := by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    simp only [act, dite_eq_left_of_eq_true (eq_true h)]; exact hf g _ _ h.choose_spec.symm
  have hout (g : Γ) (x) (h : ¬ ∃ s, x = f s) : act g x = x := dite_eq_right_of_eq_false (eq_false h)
  let _ : MulAction Γ X :=
    { smul := act
      one_smul x := by
        by_cases h : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := h; exact (hact 1 s).trans (by rw [one_smul])
        · exact hout 1 x h
      mul_smul g h x := by
        change act _ _ = act _ (act _ _)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx; rw [hact, hact, hact, mul_smul]
        · rw [hout _ _ hx, hout _ _ hx, hout _ _ hx] }
  exact ⟨MulAction.toPermHom Γ X, hact, fun g x hx => hout g x fun ⟨s, hs⟩ => hx s hs⟩

theorem w169289.w484402 [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ}
    {φ : I × M → ∀ v, a.X v}
    (ha : w169289 a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : w925860 a φ (a.y v₀) Prod.snd) (q : Q → v297605) (hG : 0 < G) :
    a.ex F G * Real.exp ((w844658 (Sum.elim a.y q) - w844658 a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  have hp := w430269 (μ := fun s : I × M => μ s.1) (φ := φ) Prod.snd fun _ : Unit => a.y v₀
  have h1 :=
    (ha.w373349 hp (fun v => (w668983 v).ext _ _) fun s => (w033401 _ _ s).ge).w222813 F hG
  choose ρ hρ w694965 using fun w => w944665 (Γ := Γ) (fun s : I × M => φ s w) (hφ w)
  let ρ₁ : ∀ v, Γ →* Equiv.Perm ((ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X v) :=
    fun | .inl w => ρ w | .inr _ => MulAction.toPermHom Γ M
  have key (g : Γ) (s) : (fun v => ρ₁ v g (w725329 a _ φ Prod.snd (fun _ : Unit => a.y v₀) s v)) =
      w725329 a (fun s => μ s.1) φ Prod.snd (fun _ : Unit => a.y v₀) (s.1, g • s.2) := by
    funext v; rcases v with w | _; exacts [hρ w g s, rfl]
  let c : (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X (Sum.inr ()) → M := id
  have h2 := w930260.w646654 (Γ := Γ) (M := M) F
    (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀) ρ₁ (fun g x => by
      have hq := hp; unfold w169289 at hq; rw [hq, hq]; symm
      refine Fintype.sum_equiv ((Equiv.refl I).prodCongr (MulAction.toPerm g : Equiv.Perm M)) _ _
        fun s => ?_
      exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
        ⟨fun h => by subst h; exact key g s, fun h => by
        exact funext fun v => (ρ₁ v g).injective (congrFun (h.trans (key g s).symm) v)⟩ rfl rfl)
    (by
      rintro (w | _) g x
      · by_cases h : ∃ s, x = φ s w
        · obtain ⟨s, rfl⟩ := h; exact (congrArg (a.wt w) (hρ w g s)).trans (hw w g s)
        · exact congrArg (a.wt w) (w694965 w g x fun s hs => h ⟨s, hs⟩)
      · rfl) (Sum.inr ()) c (by intros; rfl) q hG
  have hr :
      Set.range (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).y = Set.range a.y := by
    change Set.range (Sum.elim a.y fun _ : Unit => a.y v₀) = _
    rw [Set.Sum.elim_range, Set.range_const, Set.union_eq_left, Set.singleton_subset_iff]
    exact ⟨v₀, rfl⟩
  rw [w119177 _ _ hr, w119177 _ (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (hp.w426217 (Sum.inr ()) c q).w373349
    (w430269 (μ := fun s => μ s.1) (φ := φ) Prod.snd q)
    (by rintro ((w | _) | p); exacts [(w668983 w).ext _ _, hk.ext _ _, w496870 _ _ p])
    fun s => by
      have t1 := w587317 (φ := w725329 a _ φ Prod.snd fun _ : Unit => a.y v₀) (Sum.inr ()) c q s
      have t2 := w033401 (μ := fun s => μ s.1) (φ := φ) Prod.snd (fun _ : Unit => a.y v₀) s
      have w823203 := w033401 (μ := fun s => μ s.1) (φ := φ) Prod.snd q s
      exact ((t1.trans t2).trans w823203.symm).le
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (h2.trans (h3.w222813 F hG))

end action
end w357961.v174784.w266426
