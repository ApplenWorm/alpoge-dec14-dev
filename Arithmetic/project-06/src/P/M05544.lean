module

public import P.M40620

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w266426
open Flat (w844658)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : w930260}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem w169289.w415904 [Nonempty M] (ha : w169289 a μ φ) (w501155 : S → M) {U : Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀ : U → v297605) (hk : ∀ u, w925860 a φ (y₀ u) w501155) (q : Q → v297605) (hG : 0 < G) :
    (ext a μ φ w501155 q).ex F G ≤
      a.ex F G * Real.exp ((w844658 (Sum.elim y₀ q) - w844658 y₀) * Real.log (Fintype.card M) / G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ w501155 y₀
  have h₁ : w169289 a₁ μ (w725329 a μ φ w501155 y₀) := w430269 w501155 y₀
  have hle : a₁.ex F G ≤ a.ex F G := by
    refine (h₁.w373349 ha ?_ fun s => (w033401 w501155 y₀ s).le).w222813 F hG
    rintro (v | u)
    exacts [w668983 v, hk u]
  let T : Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c : ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT : ∀ v ∈ T, ∃ u, v = .inr u := fun v w573381 => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 w573381
    exact ⟨u, rfl⟩
  have hmem : ∀ u, (.inr u : a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have w039233 : a₁.w602114 T c := fun x hx u hu v w573381 => by
    obtain ⟨s, rfl⟩ := h₁.v688826 hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v w573381
    rfl
  have hrange : Set.range (fun v : T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, w573381⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v w573381
    exact ⟨u, rfl⟩
  have w150264 := w930260.w378895 F a₁ T c w039233 (hmem u₀) q hG
  rw [w119177 _ y₀ hrange, w119177 _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at w150264
  have w102701 : (ext a μ φ w501155 q).w671985 (a₁.w426217 (.inr u₀) (c (.inr u₀)) q) := by
    refine (w430269 w501155 q).w373349 (h₁.w426217 _ _ q) ?_ fun s =>
      ((w033401 w501155 q s).trans ((w587317 _ _ q s).trans (w033401 w501155 y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (w102701.w222813 F hG).trans (w150264.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem w944665 {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act : Γ → X → X := fun g x => if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1 : ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0 : ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let : MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g * g') x = act g (act g' x)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩

theorem w169289.w484402 [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ} {φ : I × M → ∀ v, a.X v}
    (ha : w169289 a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : w925860 a φ (a.y v₀) Prod.snd) (q : Q → v297605) (hG : 0 < G) :
    a.ex F G * Real.exp ((w844658 (Sum.elim a.y q) - w844658 a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.w733964, zero_mul]
    exact w930260.w068577 F G _
  let y₀ : Unit → v297605 := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := w725329 a (fun s => μ s.1) φ Prod.snd y₀
  have h₁ : w169289 a₁ (fun s => μ s.1) φ₁ := w430269 _ y₀
  have hle : a.ex F G ≤ a₁.ex F G :=
    (ha.w373349 h₁ (fun v => (w668983 v).ext _ _) fun s => (w033401 _ y₀ s).ge).w222813 F hG
  have hφ₁ : ∀ v (g : Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ w694965 using fun v => w944665 (fun s => φ₁ s v) (hφ₁ v)
  have hT : ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt : ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx : ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [w694965 v g x (not_exists.1 hx)]
  have hC := w930260.w646654 F a₁ ρ hT hwt (.inr ()) (fun m : M => m) (fun g m => hρ (.inr ()) g (i₀, m)) q hG
  have hrange : Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [w119177 a₁.y a.y hrange, w119177 (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have w102701 : (a₁.w426217 (.inr ()) (fun m : M => m) q).w671985 (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.w426217 _ _ q).w373349 (w430269 _ q) ?_ fun s =>
      (((w587317 _ _ q s).trans (w033401 _ y₀ s)).trans (w033401 _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(w668983 v).ext _ _, hk.ext _ _, w496870 _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (w102701.w222813 F hG))

end action
end w357961.v174784.w266426
