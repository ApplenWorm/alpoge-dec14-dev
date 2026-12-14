module

public import P.M09698
public import P.M08298
public import P.M89781
public import P.M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w268935

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.w047857 w920300.Filter

theorem w305557 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : w131897 → w799124 𝓔 N) (D : w131897 → (w536022 κ m → ZMod N₁)) (B' : w131897 → w231710 (κ := κ) Q),
      w369767 (fun o => (X₀ o, D o, B' o)) →
      ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y fun o => w137588 (X₀ o) (D o)).v463997 = 0 ∧ w521195 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y fun o => w137588 (X₀ o) (D o)) ∧ v050344 (v908891 X₀ D) ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y fun o => w137588 (X₀ o) (D o)) ∧
      ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y
            (fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o))).v463997 = 0 ∧
      v050344 (v908891 (fun o => w345773 1 (B' o) (X₀ o)) D) ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y
            (fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o))) := by
  refine ⟨0, 0, ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl w202795 _ 𝓔 _ w223642 _ _ Q _ _ _ J N₁ _ _ _ X₀ D B' hU
  have hU' : w369767 (v908891 B' (v908891 X₀ D)) := by
    let e : w799124 𝓔 N × ((w536022 κ m → ZMod N₁) × w231710 (κ := κ) Q) ≃ w231710 (κ := κ) Q × (w799124 𝓔 N × (w536022 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact v477383.w723595 (w322240 e.bijective) _ hU
  obtain ⟨-, hXD, -⟩ := (w250976).1 hU'
  have hf : Function.Bijective (fun p : w799124 𝓔 N × (w536022 κ m → ZMod N₁) => (w137588 p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 : x.2 = x'.2 := by
        funext α
        have h3 := congrFun (congrArg Prod.snd h1) α
        simp only [w137588, w961946] at h3
        exact add_right_cancel h3
      have w918091 : (w137588 x d).1 = (w137588 x' d).1 := congrArg Prod.fst h1
      have h0 : x.1 = x'.1 := w918091
      exact Prod.ext (Prod.ext h0 h2) rfl
    · rintro ⟨z, d⟩
      refine ⟨((z.1, fun α => z.2 α - (((d α).val : ℕ) : ZMod N)), d), ?_⟩
      refine Prod.ext (Prod.ext rfl (funext fun α => ?_)) rfl
      simp only [w137588, w961946]
      exact sub_add_cancel _ _
  have w815779 : w369767 (fun o => w137588 (X₀ o) (D o)) :=
    w063112.w812984 (E := (fun o => w137588 (X₀ o) (D o))) (E' := D)
      (w369767.comp hXD (w322240 hf))
  let B'' : w131897 → w231710 (κ := κ) Q := fun o => w345773 1 (B' o) (X₀ o)
  have hV : w369767 (v908891 B'' (v908891 X₀ D)) := by
    have h := w369767.w153800 hU' (fun p : w799124 𝓔 N × (w536022 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * w877402 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : w231710 (κ := κ) Q))
    exact h
  obtain ⟨w337293, w717609, w139459⟩ := (w250976).1 hV
  obtain ⟨-, w575570, -⟩ := (w250976).1 w717609
  have w574916 : Indep B'' D := w139459.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h; exact h.2)
  have w522918 : w369767 (v908891 B'' D) := (w250976).2 ⟨w337293, w575570, w574916⟩
  let F : ∀ α : w536022 κ m, w889322 w (ZMod (Q α.2)) := fun α => (J α).tow223076.tow889322
  let w385731 : w131897 → w231710 (κ := κ) Q := fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have w783890 : w369767 w385731 := by
    have h := w369767.w153800 w522918 (fun d : w536022 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : w231710 (κ := κ) Q))
    exact ((w250976).1 h).1
  refine ⟨(w518276 (N := N) 𝓔 F).mean _ w815779, w518011 ((w518276 (N := N) 𝓔 F).mean _ w815779),
    v050344.mono ((w518276 (N := N) 𝓔 F).fix _ w815779) ?_, (w889322.v361912 F).mean w385731 w783890, v050344.mono ((w889322.v361912 F).fix w385731 w783890) ?_⟩
  · intro ω ω' h
    simp only [v908891, Prod.mk.injEq] at h
    show w137588 (X₀ ω) (D ω) = w137588 (X₀ ω') (D ω')
    rw [h.1, h.2]
  · intro ω ω' h
    have w860464 : (v908891 B'' D ω).1 = (v908891 B'' D ω').1 := congrArg Prod.fst h
    have h2' : (v908891 B'' D ω).2 = (v908891 B'' D ω').2 := congrArg Prod.snd h
    have h1 : B'' ω = B'' ω' := w860464
    have h2 : D ω = D ω' := h2'
    show w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (B'' ω) (D ω) =
      w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (B'' ω') (D ω')
    rw [h1, h2]

end w920300.Filter.w268935
