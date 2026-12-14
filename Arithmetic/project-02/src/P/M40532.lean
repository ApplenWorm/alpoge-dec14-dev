import P.M82316

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

theorem w608758 (hb : w338792 L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {c : Ω} (hc : b c ≤ 1) : b (γ c - c) < 1 := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  have h1 : γ c - c = γ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, hL]; ring
  rw [h1]
  exact b.map_sub_lt (by rwa [← hγ]) hl

theorem w056024 (hK : w184750 L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a)) (p : Polynomial Ω) :
    w902116 b (p.map γ) = w902116 b p := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hK.w571671 (p.map γ)
    rw [hk, coeff_map, ← hγ]
    exact hK.coeff p k
  · obtain ⟨k, hk⟩ := hK.w571671 p
    rw [hk, hγ, ← coeff_map]
    exact hK.coeff _ k

theorem w783575 (hb : w338792 L b) (hK : w184750 L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {p : Polynomial Ω} (hp : w902116 b p ≤ 1) :
    w902116 b (p.map γ - p) < 1 := by
  obtain ⟨k, hk⟩ := hK.w571671 (p.map γ - p)
  rw [hk, coeff_sub, coeff_map]
  exact w608758 hb γ hγ hL ((hK.coeff p k).trans hp)

end Local

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem w516120 (C : v861911 L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (p : Polynomial Ω) :
    C.ρ γ (aeval C.X.x p) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp [aeval_monomial, C.w144029, C.fix]

theorem w591464 (C : v861911 L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (l : L) :
    γ (algebraMap L Ω l) = algebraMap L Ω l := by
  have hy : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have hz : algebraMap L Ω l ∈ C.N.1 := C.N.1.algebraMap_mem (⟨algebraMap L Ω l, hy⟩ : L⟮t⟯)
  exact γ.commutes (⟨algebraMap L Ω l, hz⟩ : C.N.1)

theorem w003659
    (w358084 : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b) :
    ∀ (n : ℕ) (p : Fin n → w267866 L t → Prop), (∀ j, w181039 (p j)) → w181039 fun b => ∀ j, p j b
  | 0, _, _ => ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩
  | n + 1, p, h => by
    obtain ⟨a, ha, H⟩ := w358084 _ _ (h 0) (w003659 w358084 n (fun j => p j.succ) fun j => h j.succ)
    exact ⟨a, ha, fun b hb => Fin.forall_fin_succ.2 (H b hb)⟩


theorem w732429 {b : Valuation Ω ℝ≥0} (hb : w338792 L b) (hK : w184750 L b) (C : v861911 L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (hγ : ∀ a, b a = b (γ a)) {w : Valuation F ℝ≥0}
    (hw : ∀ p, w (aeval C.X.x p) = w902116 b p) {c : F} {p q : Polynomial Ω} (hq : w902116 b q = 1) (hp : w902116 b p ≤ 1)
    (w173639 : c * aeval C.X.x q = aeval C.X.x p) : w (C.ρ γ c - c) < 1 := by
  have hL : ∀ l : L, (γ : Ω →+* Ω) (algebraMap L Ω l) = algebraMap L Ω l := w591464 C γ
  have hγ' : ∀ a, b a = b ((γ : Ω →+* Ω) a) := hγ
  have hρ : C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω)) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
    rw [← w516120, ← w516120, ← map_mul, w173639]
  have hq' : w (aeval C.X.x (q.map (γ : Ω →+* Ω))) = 1 := by
    rw [hw, w056024 hK _ hγ', hq]
  have w770969 : w (C.ρ γ c) ≤ 1 := by
    have h1 := congrArg w hρ
    rw [map_mul, hq', mul_one, hw, w056024 hK _ hγ'] at h1
    rw [h1]
    exact hp
  have w759487 : (C.ρ γ c - c) * aeval C.X.x q =
      aeval C.X.x (p.map (γ : Ω →+* Ω) - p) - C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω) - q) := by
    simp only [map_sub]
    linear_combination hρ - w173639
  have hlt : w ((C.ρ γ c - c) * aeval C.X.x q) < 1 := by
    rw [w759487]
    apply w.map_sub_lt
    · rw [hw]
      exact w783575 hb hK _ hγ' hL hp
    · rw [map_mul, hw]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) w770969)
        (w783575 hb hK _ hγ' hL hq.le)
  rwa [map_mul, hw, hq, mul_one] at hlt

theorem w398464 : w811580 := by
  intro hC hA hPL w282145 w932139 w353937 w939350 w252782 hAI hAF L Ω F _ _ _ _ _ _ t ht C
  have hML := hA.mean L Ω t ht
  have hnc : ∀ c : Ω, C.X.x ≠ algebraMap Ω F c := by
    intro c h
    have h1 := C.X.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have hfd : FiniteDimensional Ω⟮C.X.x⟯ F := (hC.w438562 Ω F C.X.x hnc).1
  have : CharZero Ω := w030724.w734117 (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : CharZero Ω⟮C.X.x⟯ := inferInstance
  have w592256 : Transcendental Ω C.X.x := w904007 hnc
  let e := Module.finBasis Ω⟮C.X.x⟯ F
  let d := (Algebra.traceForm Ω⟮C.X.x⟯ F).dualBasis (traceForm_nondegenerate Ω⟮C.X.x⟯ F) e
  choose w685173 w238911 using fun i => C.cont (d i)
  obtain ⟨a0, ha0, H⟩ := w003659 hML.both _
    (fun i b => (∀ γ : Ω ≃ₐ[C.N.1] Ω, b.w492574 γ b → ∀ a ∈ (w685173 i).1, γ a = a) ∧
      (∀ w, w549286 b.1 w C.X.x → w (d i) ≤ 1) ∧ (∀ w, w549286 b.1 w C.X.x → w (e i) ≤ 1))
    fun i => hML.both _ _ (hAF L Ω t ht C.N (w685173 i))
      (hML.both _ _ (hAI L Ω F t ht _ _ hnc) (hAI L Ω F t ht _ _ hnc))
  refine ⟨a0, ha0, fun b hb γ hγ f hf w hw => ?_⟩
  have H' := H b hb
  have w632953 : w338792 L b.1 := w939350 L Ω t ht b
  have hK : w184750 L b.1 := hPL L Ω b.1 w632953
  obtain ⟨n, v, -, w573381⟩ := w932139 L Ω F b.1 w632953 C.X.x w592256 hfd
  obtain ⟨j, rfl⟩ := (w573381 w).1 hw
  have w111912 : ∀ j', w549286 b.1 (v j') C.X.x := fun j' => (w573381 (v j')).2 ⟨j', rfl⟩
  have hc : ∀ i, v j (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) ≤ 1 := fun i =>
    (w353937 L Ω F b.1 w632953 C.X.x (Fin (n + 1)) v w573381 (f * e i)
      (fun j' => by rw [map_mul]; exact mul_le_one' (hf _ (w111912 j')) ((H' i).2.2 _ (w111912 j'))) j).1
  have w354342 : f = ∑ i, (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) * d i := by
    conv_lhs => rw [← d.sum_repr f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Algebra.smul_def]
    rfl
  have w204888 := w282145 L Ω F b.1 w632953 (v j) C.X.x hw
  rw [w354342, map_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, w238911 i γ ((H' i).1 γ hγ), ← sub_mul, map_mul]
  obtain ⟨p, q, hq, hpq⟩ := w204888.2.2 Unit fun _ => Algebra.trace Ω⟮C.X.x⟯ F (f * e i)
  have hp : w902116 b.1 (p ()) ≤ 1 := (hpq ()).1 ▸ hc i
  exact (mul_le_of_le_one_right (by positivity) ((H' i).2.1 _ hw)).trans_lt
    (w732429 w632953 hK C γ hγ w204888.1 hq hp (hpq ()).2)

end w439130.w902588.w984841
