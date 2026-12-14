module
public import P.M24467
public import P.M77547

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w779465

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w490728 {Γ Δ Θ w223361 Ω : Type} [Fintype Γ] [Fintype Δ] [DecidableEq Ω] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → w223361) (V : Γ → Δ → Ω)
    (b : w223361 → Ω → Θ → Θ) (hb : ∀ e u, Function.Injective (b e u))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (V a d) (φ a)) (w644953 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t)
    {τ h : ℝ} (w242663 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ w644953).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) (A : w131897 → Γ) (X : w131897 → Δ) (w611673 : w369767 fun o => (A o, X o)) :
    dist (w851296 w.A.tow058570 (fun o => φ (A o)) ⊞₂ w851296 w.A.tow058570 (fun o => ψ (X o)))
      (w851296 w.A.tow058570 (fun o => φ (act (A o) (X o))) ⊞₂ w851296 w.A.tow058570 (fun o => ψ (X o))) ≤
      2 * w001460 τ h := by
  classical
  have w671918 : w357961.w080701.w369767 (w357961.w080701.v908891 A X) := w611673
  have hL : w357961.w080701.Loc fun o => (A o, X o) := w611673.1
  have w005783 : w357961.w080701.w369767 (w357961.w080701.v908891 (fun o => act (A o) (X o)) X) :=
    w357961.w080701.w369767.w381272 w671918 fun d => Equiv.ofBijective _ (hact d)
  have hI1 : w357961.w080701.Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    (w357961.w080701.w369767.v255836 w671918).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hI2 : w357961.w080701.Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    (w357961.w080701.w369767.v255836 w005783).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  rw [← (w357961.w080701.w878789 (W := w.A.tow058570) hI1).1,
    ← (w357961.w080701.w878789 (W := w.A.tow058570) hI2).1]
  have w189426 : w357961.w080701.Loc (w357961.w080701.v908891 (fun o => φ (A o)) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ p.1, ψ p.2)
  have w685069 : w357961.w080701.Loc
      (w357961.w080701.v908891 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ (act p.1 p.2), ψ p.2)
  have hLU : w357961.w080701.Loc fun o => V (A o) (X o) := hL.comp fun p => V p.1 p.2
  have hπ : (w357961.w080701.v780494 fun o => V (A o) (X o) ≠ w644953) ≤ τ := by
    have e := w357961.w080701.v724198.w445639 w671918 (fun p : Γ × Δ => V p.1 p.2 ≠ w644953)
    rw [show (w357961.w080701.v780494 fun o => V (A o) (X o) ≠ w644953) = _ from e,
      Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_prod]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) w242663 ?_
    convert hτ using 3
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun p _ => by congr
  have w456038 := w883580.w006618 hLU w685069 (fun _ => w644953) t (fun o => ht _ _) w242663 hπ hh
  have w475049 := w883580.w006618 hLU w189426 (fun _ => w644953) t (fun o => ht _ _) w242663 hπ hh
  have m1 := w357961.w080701.w899499 (w357961.w080701.Loc.v908891 hLU w685069)
    (Z' := w357961.w080701.v908891 (w357961.w080701.v908891 (fun o => φ (A o)) (fun o => ψ (X o)))
      (w357961.w080701.v908891 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [w357961.w080701.v908891, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨?_, h2⟩, h1, h2⟩
      rw [hφ, hφ, hu, h2] at h1
      exact hb _ _ h1)
  have w066881 := w357961.w080701.w899499 (w357961.w080701.Loc.v908891 hLU w189426)
    (Z' := w357961.w080701.v908891 (w357961.w080701.v908891 (fun o => φ (A o)) (fun o => ψ (X o)))
      (w357961.w080701.v908891 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [w357961.w080701.v908891, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨h1, h2⟩, ?_, h2⟩
      rw [hφ, hφ, hu, h1, h2])
  have w532320 : 0 ≤ w001460 τ h := Real.sqrt_nonneg _
  have e1 : √(w357961.w080701.H (w357961.w080701.v908891
        (w357961.w080701.v908891 (fun o => φ (A o)) (fun o => ψ (X o)))
        (w357961.w080701.v908891 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      w357961.w080701.H (w357961.w080701.v908891 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) ≤
      w001460 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq w532320)
  have e2 : √(w357961.w080701.H (w357961.w080701.v908891
        (w357961.w080701.v908891 (fun o => φ (A o)) (fun o => ψ (X o)))
        (w357961.w080701.v908891 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      w357961.w080701.H (w357961.w080701.v908891 (fun o => φ (A o)) (fun o => ψ (X o)))) ≤
      w001460 τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq w532320)
  have hd := w357961.w080701.w626059 (W := w.A.tow058570) w189426 w685069
  linarith

end w920300.v193216.w779465
