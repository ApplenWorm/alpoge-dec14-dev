import P.M12584

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]

theorem w319253 {ι ι' : Type} [Finite ι] [Finite ι'] {x : ι → F} {y : ι' → F}
    (h : ∀ l, ∃ m, x l = y m) : logHeight x ≤ logHeight y := by
  choose φ hφ using h
  rw [show x = y ∘ φ from funext hφ]
  exact logHeight_comp_le φ y

theorem w461682 (h : w299671 e C) {σ ι B : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype B]
    [DecidableEq B] (β : ι → B) {f : σ → ι} (hf : Injective f) {ρ : ι → MvPolynomial ι ℤ} (hn : Fintype.card ι ≤ n)
    (hρ : ∀ l ∉ range f, v721114 β n (ρ l)) {x : ι → F} (hx : v114827 f ρ x) :
    (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ v721114 (β ∘ f) (e n) H ∧ aeval (x ∘ f) H = 0) ∨ ∃ v, v359387 f ρ x v ∧
      logHeight (fun I : {I : σ → ι // β ∘ I = β ∘ f} => w349835 v I.1) ≤ ∑ s, w485692 β x (β (f s)) +
        (1 / (n + 1) : ℝ) * ∑ b, w485692 β x b + C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  let E : σ ⊕ {l // l ∉ range f} ≃ ι := .ofBijective (Sum.elim f Subtype.val)
    ⟨hf.sumElim Subtype.val_injective fun s l hl => l.2 ⟨s, hl⟩, fun l => by
      by_cases hl : l ∈ range f
      · exact hl.elim fun s hs => ⟨.inl s, hs⟩
      · exact ⟨.inr ⟨l, hl⟩, rfl⟩⟩
  have hE : ∀ s, E.symm (f s) = .inl s := fun s => E.symm_apply_eq.2 rfl
  have hxE : (x ∘ E) ∘ E.symm = x := by ext l; simp
  have key : ∀ (w : _ → F) (l : ι), ∑ m, w m * aeval (x ∘ E) (pderiv m (rename E.symm (ρ l))) =
      v739766 x (w ∘ E.symm) (ρ l) := fun w l => (w172535 E.symm (x ∘ E) w (ρ l)).trans (by rw [hxE])
  set M : Matrix {l // l ∉ range f} {l // l ∉ range f} F :=
    .of fun i j => aeval (x ∘ E) (pderiv (.inr j) (rename E.symm (ρ i))) with hM
  have w557112 : M.det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, w344452⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hx.unique (Sum.elim 0 u ∘ E.symm) (fun s => by simp [hE]) fun l hl => by
      rw [← key, Fintype.sum_sum_type, ← Pi.zero_apply (M := fun _ => F) (⟨l, hl⟩ : {l // l ∉ range f}), ← w344452]
      simp [hM, Matrix.mulVec, dotProduct, mul_comm]
    exact hu (funext fun j => by simpa using congrFun this (E (.inr j)))
  choose u hu using fun s : σ => Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 w557112.isUnit) fun i => -aeval (x ∘ E) (pderiv (.inl s) (rename E.symm (ρ i)))
  have htan : ∀ s (i : {l // l ∉ range f}), ∑ m, Sum.elim (fun t => if s = t then 1 else 0) (u s) m *
      aeval (x ∘ E) (pderiv m (rename E.symm (ρ i))) = 0 := fun s i => by
    have := congrFun (hu s) i
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (u s _), this, add_neg_cancel]
  have hb : ∀ b, w485692 (β ∘ E) (x ∘ E) b ≤ w485692 β x b := fun b =>
    w319253 fun l => ⟨⟨E l.1, l.2⟩, rfl⟩
  refine (h n σ _ B (β ∘ E) (fun i => rename E.symm (ρ i)) ((Fintype.card_congr E).trans_le hn)
    (fun i => w723486 id (fun l => by simp) E.symm.injective (hρ i i.2)) F (x ∘ E)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s))
    (fun i => by rw [aeval_rename, hxE]; exact hx.zero i i.2) w557112 (fun _ _ => rfl) htan).imp_right fun hI => ?_
  refine ⟨fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s) ∘ E.symm,
    ⟨fun s t => by simp [hE], fun s l hl => (key _ l).symm.trans (htan s ⟨l, hl⟩)⟩, le_trans ?_ (hI.trans ?_)⟩
  · refine w319253 fun I => ⟨⟨E.symm ∘ I.1, funext fun s => ?_⟩, rfl⟩
    exact (congrArg β (E.apply_symm_apply _)).trans (congrFun I.2 s)
  · gcongr with s _ b
    exacts [hb _, hb _]

end w974679
