import P.M88350

noncomputable section

namespace w439130.w824234

open MvPolynomial NumberField Module Height w351061 V.w052580 V.w618655

namespace w287546

theorem w748205 (hL : w173926) {R : Type} [CommRing R] (p : v107705) (z : ℕ → R) :
    p.val z = aeval z (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hL p p).2.2.2.2.2.1 R z

theorem w527919 {F : Type} [Field F] [NumberField F] {N M : ℕ} (y : Fin N → F)
    (y' : Fin (M + 1) → F) (h0 : y' 0 = 1) (h : ∀ k, y k = 0 ∨ ∃ j, y k = y' j) :
    logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := by
  have h1 : ∀ k, ∃ o : Fin (M + 1) ⊕ Fin 1, y k = Sum.elim y' (0 : Fin 1 → F) o := fun k =>
    (h k).elim (fun e => ⟨.inr 0, by simp [e]⟩) fun ⟨j, e⟩ => ⟨.inl j, by simp [e]⟩
  choose φ hφ using h1
  have e : (Fin.cons 1 y : Fin (N + 1) → F) =
      Sum.elim y' (0 : Fin 1 → F) ∘ (Fin.cons (Sum.inl 0) φ : Fin (N + 1) → Fin (M + 1) ⊕ Fin 1) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [h0]
    · simp [hφ]
  rw [e]
  exact (logHeight_comp_le _ _).trans (logHeight_sumElim_zero_eq y').le

end w287546

open w287546 in
theorem w109872 : w287546 := by
  intro hL hB hC w908336 w634891
  refine ⟨w336478, w127057.to_comp, fun G hG N T c η x s hT hg w573381 hbelow hs => ?_⟩
  have w240261 : w336478 (T, c) ≤ s := hs
  simp only [w336478] at w240261
  have hlen := w799936 w573381
  by_cases hD : c.1.val (v918387 T x) = 0
  · exact Or.inl (w333626 hC hB w573381 (by omega) hD)
  by_cases hR : w371575 (G s + s) T x
  · exact Or.inl hR
  right
  obtain ⟨⟨δ, hδ⟩, -⟩ := w634891 (w397363 c N T η) T.length (w975244 w573381 hT) (w847446 w573381 hT hL hg)
  choose T' hT' using w285382 w573381 hT δ hg
  intro F _ _ i y hy
  let w977481 : ℕ → ℂ := v189870 (1 / c.1.val (v918387 T η)) (v918387 (List.range N) η)
  let w975828 : ℕ → F := v189870 (1 / c.1.val (v918387 T (w518276 y))) (w518276 y)
  have w592256 := w086823 w573381 hT hbelow hD i hy
  let y' : Fin ((v908891 w573381 δ).M + 1) → F := fun j => (c.2.1.getD j []).val w975828
  have w721131 : ∀ j, aeval w977481 (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = c.v724479 N T η j := fun j =>
    (w748205 hL _ w977481).symm
  have hy' : ∀ j : Fin ((v908891 w573381 δ).M + 1), aeval w975828 (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) = y' j := fun j =>
    (w748205 hL _ w975828).symm
  have hX : ∀ k < N, aeval w977481 (X (k + 1) : MvPolynomial ℕ ℤ) = η k := fun k hk => by
    simp [w977481, w757863, hk]
  have w983376 : ∀ k (hk : k < N), aeval w975828 (X (k + 1) : MvPolynomial ℕ ℤ) = y ⟨k, hk⟩ := fun k hk => by
    simp [w975828, w518276, hk]
  have hQs : ∀ b : Fin ((v908891 w573381 δ).M + 1), size (c.2.2.1.getD b []) ≤ s := fun b =>
    (w772991 _ [] size rfl b).trans (by omega)
  have w819823 : ∀ k : ℕ, size (c.2.2.2.2.1.getD k ([], [])).1 + size (c.2.2.2.2.1.getD k ([], [])).2 ≤
      (c.2.2.2.2.1.map fun u => size u.1 + size u.2).sum := fun k =>
    w772991 _ ([], []) (fun u => size u.1 + size u.2) rfl k
  have w982678 := hG s (v908891 w573381 δ) T' c.2.2.2.1 (fun k => w796404 c N T η k)
    (by show c.2.1.length - 1 + 1 ≤ s; omega)
    (by convert w087130 w573381 hT hg using 1; funext l; exact hT' l)
    (fun b => w995260 w573381 hT δ T' hT' hL hC hB b (hQs b))
    (fun _ => w002415 hB s)
    (by show c.2.2.2.1 + (T.length + 1) ≤ s; omega)
    (fun k => w050964 w573381 hT δ hδ T' hT' hC hB hg k (by have := w819823 k; omega)
      (by have := w819823 k; omega))
    ⟨0, rfl⟩
    (fun k => w910665 w573381 hT δ hδ hL w908336 k.2)
    (by simpa [Fin.val_succ] using w111503 w573381 hT hL hg)
    F y' ?_
  · rcases w982678 with hE | hH
    · refine absurd ?_ hR
      have hu : ∀ l, i ((y' ∘ T') l) = x (T.get l) := by
        intro l
        have hl : T.get l < N := hT _ (List.get_mem _ _)
        have e := w592256 (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD (T' l) [])) (X (T.get l + 1))
          (by rw [w721131, hX _ hl]; exact congrArg Subtype.val (hT' l))
        rw [hy', w983376 _ hl] at e
        show i (y' (T' l)) = _
        rw [e, hy]
      obtain ⟨H, w152520, hb, h0⟩ := w007237 i (y' ∘ T') hu hE
      exact ⟨H, w152520, w586498 hB (by omega) hb, h0⟩
    · have h0 : y' 0 = 1 := by
        have e := w592256 (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD 0 [])) 1
          (by rw [w721131, map_one]; exact w573381.2.1)
        rw [map_one] at e
        rw [← hy' 0]
        simp only [Fin.val_zero]
        exact e
      have hk : ∀ k, y k = 0 ∨ ∃ j, y k = y' j := by
        intro k
        rcases w573381.2.2.2.2.1 k k.2 with h | ⟨j, hj, h⟩
        · left
          have e := w592256 (X (k + 1)) 0 (by rw [hX _ k.2, map_zero]; exact h)
          rw [map_zero, w983376 _ k.2] at e
          exact e
        · right
          have hj' : j < (v908891 w573381 δ).M + 1 := by show j < c.2.1.length - 1 + 1; omega
          refine ⟨⟨j, hj'⟩, ?_⟩
          have e := w592256 (X (k + 1)) (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j []))
            (by rw [hX _ k.2, w721131]; exact h)
          rw [w983376 _ k.2] at e
          exact e.trans (hy' ⟨j, hj'⟩)
      have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      have h3 := (div_le_iff₀ hd).1 hH
      calc logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ logHeight y' := w527919 y y' h0 hk
        _ ≤ G (s + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := h3
        _ = _ := by push_cast; ring
  · intro f hf
    have h1 : aeval w977481 (aeval (fun j : Fin ((v908891 w573381 δ).M + 1) =>
        v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (c.2.1.getD j [])) f) = 0 := by
      rw [w922060]
      simp only [w721131]
      have h4 := congrArg (v602423 c N T η) hf
      rw [map_zero, w306758] at h4
      exact h4
    have h2 := transfer w573381 hT hbelow hD i hy _ h1
    rw [w922060] at h2
    convert h2 using 3
    funext j
    exact (hy' j).symm

end w439130.w824234

