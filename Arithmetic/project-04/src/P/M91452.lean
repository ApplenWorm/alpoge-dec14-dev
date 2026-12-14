module
public import P.M48156
public import P.M10743

@[expose] public section

noncomputable section
namespace w439130.v875870.w293026
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem w223199 (hPL : w110534) (hG : w767388 G) (hS : v074912.v602443 G) (hC : w242247 G)
    (hP : w260337 g P T) (hD : w798481.w360299 P T) {F : Type} [Field F] [NumberField F] (z : v294081 P.K F)
    (hz : w845992 (G^[7] (g + 1)) (P.x ∘ T) z) (R : ℝ)
    (hR : ∀ (a : InfinitePlace F → frames g P T) (b : FinitePlace F → frames g P T),
      w449595 (fun u : frames g P T => z.val (P.w965591 u)) (fun u i => z.val ((u : Fin P.n → P.K) i)) a b ≤ R)
    (ℓ : w877358 F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w : w877358 F, ∃ u : Fin P.n → P.K, (∀ i, w854558 g (P.x ∘ T) (u i)) ∧ P.w965591 u ≠ 0 ∧
      ℓ w ≤ Real.log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) + Real.log (w.bound (v038148 g))) :
    ∑ᶠ w, ℓ w ≤ R + 2 * finrank ℚ F * Real.log (g.factorial : ℝ) := by
  have : Finite (frames g P T) := (w578783 hG hC hP).1.to_subtype
  choose c hc using h
  let c' : w877358 F → frames g P T := fun w => ⟨c w, (hc w).1, (hc w).2.1⟩
  have w107972 := fun β : frames g P T => w309215 hG hS hP hD β.2 z hz
  have key := w662616 hPL (fun u : frames g P T => z.val (P.w965591 u))
    (fun u i => z.val ((u : Fin P.n → P.K) i)) (fun β => (w107972 β).2) (fun β i => (w107972 β).1 i) c'
    (v038148 g) ℓ hℓ (fun w => (hc w).2.2)
  have hsum := hR (fun v => c' (.inl v)) (fun v => c' (.inr v))
  have hcast : (((v038148 g : ℕ+) : ℕ) : ℝ) = (g.factorial : ℝ) := rfl
  rw [hcast] at key
  linarith

end w439130.v875870.w293026
