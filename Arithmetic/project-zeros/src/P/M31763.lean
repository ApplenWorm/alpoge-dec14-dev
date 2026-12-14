module

public import P.M71440
public import P.M07945
import P.M62551
import P.M74183
import P.M81169
import P.M94857

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w470689

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w462082 (w : w883580.w178017) {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ φ, w.w514595 sc q (a φ)) :
    w623087 (w255945 r (w889322.v361912 fun φ => (J φ).tow223076.tow889322))
      (v173046.w782227 (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1) 0 := by
  classical
  intro X hX
  set V : σ × Fin (r + 1) → w131897 → ZMod q := fun α o => X o α
  obtain ⟨hV, w418712⟩ := w834876.1 (show w369767 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := w525773 w418712 (x := fun α => (J α.1).tow223076.tow889322.Y (V α))
    (fun α => ⟨w755866 w.A.prod ((J α.1).tow223076.tow889322.mean _ (hV α)), (J α.1).tow223076.tow889322.fix _ (hV α)⟩)
  have e : (w255945 r (w889322.v361912 fun φ => (J φ).tow223076.tow889322)).Y X =
      (v173046.w782227 (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1).Y X := by
    show (w381257 Finset.univ fun l : Fin (r + 1) => ((r - (l : ℕ) : ℕ) : ℝ≥0) •
        w381257 Finset.univ fun φ : σ => (J φ).tow223076.tow889322.Y (V (φ, l))) =
      w381257 Finset.univ fun α : σ × Fin (r + 1) =>
        (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0) • (J α.1).tow223076.tow889322.Y (V α)
    simp only [add_zero]
    have hu : ∀ α : σ × Fin (r + 1), ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) • (J α.1).tow223076.tow889322.Y (V α) ∈ 𝒦 :=
      fun α => hK.smul _ _ (hmem α)
    rw [hK.w909269 (Equiv.prodComm (Fin (r + 1)) σ).toEmbedding hu
      (fun α hα => absurd ⟨(Equiv.prodComm (Fin (r + 1)) σ).symm α,
        (Equiv.prodComm (Fin (r + 1)) σ).apply_symm_apply α⟩ hα),
]
    refine Eq.symm ((hK.w010747 (τ := σ)
      (w := fun p : Fin (r + 1) × σ => ((r - (p.1 : ℕ) : ℕ) : ℝ≥0) • (J p.2).tow223076.tow889322.Y (V (p.2, p.1)))
      (fun p => hu (p.2, p.1))).trans ?_)
    congr 1
    funext l
    exact (w357961.w080701.w024786 ((r - (l : ℕ) : ℕ) : ℝ≥0) Finset.univ
      fun φ : σ => (J φ).tow223076.tow889322.Y (V (φ, l))).symm
  rw [e, dist_self]

end w920300.v599355.w470689
