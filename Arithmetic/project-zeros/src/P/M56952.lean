module

public import P.M47732
public import P.M90396
public import P.M04769
public import P.M92972
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w703493

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098.v811615 w920300.v468098.w784141

variable {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

theorem w071548 {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) {D R o ε : ℝ}
    (s : v568754 w sc h η
      (fun p : Fin N₄ × (((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) =>
        w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) p.2.1)
      (fun p => 2 ^ F (p.2.1.2 : ℕ)) D R o ε) :
    Nonempty (v568754 w sc h η
      (w771498.w323308 r fun t : Fin (v426013.w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => v426013.w137773 η β r h₀ t.1)
      (w771498.w674901 r F) D R o ε) := by
  classical
  obtain ⟨eK⟩ : Nonempty (((Φ × Fin N₂) × Fin N₃) × Fin N₄ ≃ Fin (Fintype.card Φ * N₂ * N₃ * N₄)) :=
    ⟨((((((Fintype.equivFin Φ).prodCongr (Equiv.refl (Fin N₂))).trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin N₃))).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin N₄))).trans finProdFinEquiv⟩
  obtain ⟨s', -⟩ := w166959
    ({ toFun := fun a => ((eK.symm a.1.2).2, (((a.1.1, (eK.symm a.1.2).1.1), a.2), (eK.symm a.1.2).1.2))
       invFun := fun p => ((p.2.1.1.1, eK ((p.2.1.1.2, p.2.2), p.1)), p.2.1.2)
       left_inv := fun a => by simp
       right_inv := fun p => by simp } :
      (Fin (v426013.w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1) ≃
        Fin N₄ × (((Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) s
  obtain ⟨s'', -⟩ := v568754.w884142
    (P' := w771498.w323308 r fun t : Fin (v426013.w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => v426013.w137773 η β r h₀ t.1) (funext fun a => rfl) s'
  exact ⟨s''⟩

theorem w532747 {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) :
    ∑ α : (Fin (v426013.w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1),
        w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) =>
          v426013.w137773 η β r h₀ t.1) α) η r 0 (w771498.w355499 η) * (F α.2 : ℝ) =
      (N₃ * N₄ : ℝ) * ∑ α : (Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        w189047.wt (w771498.w323308 r (fun t : Fin (v426013.w809580 β r h₀) × (Φ × Fin N₂) => v426013.w137773 η β r h₀ t.1) α) η r 0
          (w771498.w355499 η) * (F α.2 : ℝ) := by
  classical
  have key : ∀ (Λ' : Type) [Fintype Λ'] (G : Fin (v426013.w809580 β r h₀) → Fin (r + 1) → ℝ),
      ∑ a : (Fin (v426013.w809580 β r h₀) × Λ') × Fin (r + 1), G a.1.1 a.2 = (Fintype.card Λ' : ℝ) * ∑ t, ∑ l, G t l := by
    intro Λ' _ G
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h1 := key (Fin (Fintype.card Φ * N₂ * N₃ * N₄)) (fun (t : Fin (v426013.w809580 β r h₀)) (l : Fin (r + 1)) => w189047.wt (w771498.w323308 r (fun t' : Fin (v426013.w809580 β r h₀) => v426013.w137773 η β r h₀ t') (t, l)) η r 0 (w771498.w355499 η) * (F l : ℝ))
  have h2 := key (Φ × Fin N₂) (fun (t : Fin (v426013.w809580 β r h₀)) (l : Fin (r + 1)) => w189047.wt (w771498.w323308 r (fun t' : Fin (v426013.w809580 β r h₀) => v426013.w137773 η β r h₀ t') (t, l)) η r 0 (w771498.w355499 η) * (F l : ℝ))
  refine Eq.trans h1 (Eq.trans ?_ (congrArg (fun z => (N₃ * N₄ : ℝ) * z) h2).symm)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end w920300.v468098.w167928.w703493
