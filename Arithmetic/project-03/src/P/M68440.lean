module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F : Type} [Field F] [Algebra w687479 F] {g : ℕ} {s : w267866} {v : Valuation F ℝ≥0}

private theorem w733693 {a : Matrix (Fin g) (Fin g) F} (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine v.map_sum_le fun σ _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_one' ?_ (Finset.prod_le_one' fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

private theorem w400039 (hB : w135282) {T f : Fin g → F} {ψ φ : F} (hT : w012146 v T) (hf : ∀ i, v (f i) ≤ 1)
    (e : v489398 w687479 ψ T = v489398 w687479 φ f) : v ψ ≤ v φ := by
  choose a ha hd using fun i => hT.span (f i) (hf i)
  obtain ⟨h₁, -, h₃⟩ := hB w687479 F g T
  rw [h₁ φ f (Matrix.of a) hd] at e
  rw [((h₃ hT.basis).1 _).unique rfl e, map_mul]
  exact mul_le_of_le_one_right' (w733693 ha)

public theorem w781104 : w916577 := by
  intro hB hC hG hE hF hS hX F _ _ s v g
  have w667821 (T : Fin g → F) (w573381 : w399005 s v) (hT : v359387 w687479 T) (hg : w549286 s.v v T) :
      ∃ T' : Fin g → F, w167902 s v T' := by
    obtain ⟨T', b, g', sep⟩ := hS F s v g T hT hg
    obtain ⟨y, hy⟩ := hX F s v g T' w573381 b sep
    let E := adjoin w687479 (Set.range T')
    let t : Fin g → E := fun i => ⟨T' i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have top : adjoin w687479 (Set.range t) = ⊤ := by
      apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    have w290733 : w549286 s.v (v.comap (algebraMap E F)) t := fun P => by
      rw [← g' P, Valuation.comap_apply]
      exact congrArg v (MvPolynomial.aeval_algebraMap_apply F t P).symm
    exact ⟨T', w573381, hE.1 E F s v y g t (hG w687479 E g t s s.v _ (hC s).1 top w290733).1 hy (hE.2 E s _ g t top w290733), g',
      sep, y, hy⟩
  refine ⟨w667821, ?_⟩
  rintro _ _ ⟨w573381, T, ψ, hT, rfl, rfl⟩
  refine ⟨?_, fun f φ hf e => w400039 hB hT hf e⟩
  obtain ⟨T', h⟩ := w667821 T w573381 hT.basis (hF F s v g T w573381 hT)
  obtain ⟨ψ', e, -⟩ := ((hB w687479 F g T').2.2 h.frame.basis).1 (v489398 w687479 ψ T)
  exact ⟨T', ψ', h, e, le_antisymm (w400039 hB h.frame hT.mem e.symm) (w400039 hB hT h.frame.mem e)⟩

end w439130.w611278.Dual
