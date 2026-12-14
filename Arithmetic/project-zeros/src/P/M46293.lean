module

public import P.M45825
public import P.M20150
public import P.M81318
public import P.M01722
public import P.M74183

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w566687

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w072852 : ∀ w568087 : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ r : ℕ, E.v886155 m r q' → ∀ k : κ, ∃ Ê : w131897 → w778835 E.w.D (E.P ^ r),
      w369767 (fun o => (Ê o, (fun k' => E.w377375 w683382 X w698149 k' o), fun b : {b : ι // b ≠ w683382 k} => w698149 b.1 o)) ∧
      v780494 (fun o => Ê o ≠ E.v163401 r (X k) o) ≤ E.sc.τ / 8 := by
  intro w568087
  obtain ⟨c, hc⟩ := w541013.w048108 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF r hS k
  obtain ⟨hU, hV⟩ := v993887 E w683382 m q q' X w698149 w568087 hF
  have hU' : w369767 (fun o => (w698149 (w683382 k) o, ((fun k' => E.w377375 w683382 X w698149 k' o),
      fun b : {b : ι // b ≠ w683382 k} => w698149 b.1 o))) := by
    have h1 := w357961.w080701.w063112.w523873 hU
      ((Equiv.prodCongr (Equiv.piSplitAt (w683382 k) fun _ : ι => w778835 E.w.D q') (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
    exact h1
  obtain ⟨W, hWU, hW⟩ := hc E hE r q' (w698149 (w683382 k))
    (fun o => ((fun k' => E.w377375 w683382 X w698149 k' o), fun b : {b : ι // b ≠ w683382 k} => w698149 b.1 o)) hU' hS.2.1
  let G : ((κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k} → w778835 E.w.D q')) → w778835 E.w.D (E.P ^ r) :=
    fun v => w909024 (E.w.v072991 1) (E.P ^ r) (w136914 (E.w.v072991 1) (v.1 k))
  let e : w778835 E.w.D (E.P ^ r) × ((κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k} → w778835 E.w.D q')) ≃
      w778835 E.w.D (E.P ^ r) × ((κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k} → w778835 E.w.D q')) :=
    { toFun := fun p => (p.1 + G p.2, p.2)
      invFun := fun p => (p.1 - G p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun o => W o + E.v163401 r (E.w377375 w683382 X w698149 k) o, ?_, ?_⟩
  · exact w357961.w080701.w063112.w523873 hWU e
  · have hk := (hV k).2.2 r
    have h0 := w357961.w080701.v724198.w814336 fun o => W o ≠ E.v163401 r (w698149 (w683382 k)) o
    have hle := w357961.w080701.v724198.w268309 (A := fun o => W o + E.v163401 r (E.w377375 w683382 X w698149 k) o ≠ E.v163401 r (X k) o)
      (B := fun o => W o ≠ E.v163401 r (w698149 (w683382 k)) o)
      (C := fun o => E.v163401 r (X k) o ≠ E.v163401 r (w698149 (w683382 k)) o + E.v163401 r (E.w377375 w683382 X w698149 k) o)
      (fun o hB hC hA => by
        push_neg at hB hC
        exact hA (by rw [hB, hC]))
    linarith

end w920300.w566687

end
