module
public import P.M09698
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w620648

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.w047857 w920300.Filter

theorem v993887 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (w536022 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : w131897 → w799124 𝓔 N) (D : w131897 → (w536022 κ m → ZMod N₁)) (B' : w131897 → w231710 (κ := κ) Q)
    (h : w369767 (fun o => (X₀ o, D o, B' o))) :
    w369767 (v908891 B' (fun o => w137588 (X₀ o) (D o))) ∧
    Loc X₀ ∧ Loc D ∧ Loc B' ∧ Loc (fun o => w345773 1 (B' o) (X₀ o)) ∧
    Indep (v908891 X₀ D) B' ∧ Indep X₀ (v908891 (fun o => w345773 1 (B' o) (X₀ o)) D) ∧
    w704569 (v908891 (fun o => w345773 1 (B' o) (X₀ o)) X₀) (v908891 B' X₀) ∧
    w704569 (v908891 B' X₀) (v908891 (fun o => w345773 1 (B' o) (X₀ o)) X₀) := by
  classical
  have hL : Loc (fun o => (X₀ o, D o, B' o)) := h.1
  have w266882 : ∀ (b : w231710 (κ := κ) Q) (x : w799124 𝓔 N), w345773 (-1) (w345773 1 b x) x = b := by
    intro b x
    funext α
    simp only [w345773]
    push_cast
    ring
  have w319936 : ∀ (b : w231710 (κ := κ) Q) (x : w799124 𝓔 N), w345773 1 (w345773 (-1) b x) x = b := by
    intro b x
    funext α
    simp only [w345773]
    push_cast
    ring
  let e₁ : w799124 𝓔 N × (w536022 κ m → ZMod N₁) × w231710 (κ := κ) Q ≃
      (w231710 (κ := κ) Q × w799124 𝓔 N) × (w536022 κ m → ZMod N₁) :=
    { toFun := fun p => ((p.2.2, w137588 p.1 p.2.1), p.2.1)
      invFun := fun q => ((q.1.2.1, fun α => q.1.2.2 α - ((q.2 α).val : ZMod N)), q.2, q.1.1)
      left_inv := by
        rintro ⟨⟨e, r⟩, d, b⟩
        show ((e, fun α => r α + ((d α).val : ZMod N) - ((d α).val : ZMod N)), d, b) = ((e, r), d, b)
        simp only [add_sub_cancel_right]
      right_inv := by
        rintro ⟨⟨b, ⟨e, r⟩⟩, d⟩
        show ((b, (e, fun α => r α - ((d α).val : ZMod N) + ((d α).val : ZMod N))), d) = ((b, (e, r)), d)
        simp only [sub_add_cancel] }
  have h1 : w369767 (v908891 (v908891 B' (fun o => w137588 (X₀ o) (D o))) D) := w523873 h e₁
  let e₂ : w799124 𝓔 N × (w536022 κ m → ZMod N₁) × w231710 (κ := κ) Q ≃
      w799124 𝓔 N × w231710 (κ := κ) Q × (w536022 κ m → ZMod N₁) :=
    { toFun := fun p => (p.1, w345773 1 p.2.2 p.1, p.2.1)
      invFun := fun q => (q.1, q.2.2, w345773 (-1) q.2.1 q.1)
      left_inv := by
        rintro ⟨x, d, b⟩
        show (x, d, w345773 (-1) (w345773 1 b x) x) = (x, d, b)
        rw [w266882]
      right_inv := by
        rintro ⟨x, c, d⟩
        show (x, w345773 1 (w345773 (-1) c x) x, d) = (x, c, d)
        rw [w319936] }
  have h2 : w369767 (v908891 X₀ (v908891 (fun o => w345773 1 (B' o) (X₀ o)) D)) := w523873 h e₂
  have h3 : w369767 (v908891 (v908891 X₀ D) B') := w523873 h (Equiv.prodAssoc _ _ _).symm
  refine ⟨w812984 h1, Loc.w966344 hL (fun _ _ hh => congrArg Prod.fst hh),
    Loc.w966344 hL (fun _ _ hh => congrArg (fun p => p.2.1) hh),
    Loc.w966344 hL (fun _ _ hh => congrArg (fun p => p.2.2) hh),
    Loc.w966344 hL (fun _ _ hh => congrArg (fun p => w345773 1 p.2.2 p.1) hh),
    (w250976.1 h3).2.2, (w250976.1 h2).2.2, ?_, ?_⟩
  · intro ω ω' hh
    simp only [v908891, Prod.mk.injEq] at hh ⊢
    exact ⟨by rw [hh.1, hh.2], hh.2⟩
  · intro ω ω' hh
    simp only [v908891, Prod.mk.injEq] at hh ⊢
    refine ⟨?_, hh.2⟩
    rw [← w266882 (B' ω) (X₀ ω), hh.1, hh.2, w266882]

end w920300.Filter.w620648
