module
public import P.M53833
public import P.M91785

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E] [Algebra w687479 Ω] {s : w267866}
  {a : F →ₐ[w687479] Ω} {b : E →ₐ[w687479] Ω} {w : Valuation Ω ℝ≥0}

private theorem symm (hw : v767183 s w) (f : v810589 s w a b) : v810589 s w b a := by
  classical
  intro n y hy x
  have one : ∀ i, w (b (y i)) ≤ 1 := fun i => by
    have := hy (Pi.single i 1)
    rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp), Pi.single_eq_same, one_smul] at this
    exact this ▸ Finset.sup_le fun j _ => by by_cases h : j = i <;> simp [Pi.single_apply, h]
  refine le_antisymm (w.map_sum_le fun i _ => ?_) (not_lt.1 fun lt => ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (one i)).trans (Finset.le_sup (f := fun i => w (a (x i))) (Finset.mem_univ i))
  obtain ⟨i₀, -, max⟩ := Finset.exists_mem_eq_sup Finset.univ
    ((Finset.lt_sup_iff.1 lt).imp fun _ h => h.1) fun i => w (a (x i))
  obtain ⟨d, hd⟩ := hw.2 (a (x i₀))
  have d₀ : 0 < s.v d := hd ▸ max ▸ zero_le.trans_lt lt
  have w942729 : ∀ (c : w687479) (r : Ω), w (c • r) = s.v c * w r := fun c r => by rw [Algebra.smul_def, map_mul, hw.1]
  obtain ⟨m, z, hz, hc⟩ := w577525 (v := w578634 w a) (fun c => (congrArg w (a.commutes c)).trans (hw.1 c))
    (List.ofFn fun i => d⁻¹ • x i) (List.forall_mem_ofFn_iff.2 fun i => by
      change w (a _) ≤ 1
      rw [map_smul, w942729, map_inv₀, inv_mul_le_iff₀ d₀, mul_one, ← hd, ← max]
      exact Finset.le_sup (f := fun i => w (a (x i))) (Finset.mem_univ i))
  choose c hc using List.forall_mem_ofFn_iff.1 hc
  have e : ∑ j, a (z j) * b (∑ i, c i j • y i) =
      d⁻¹ • ∑ i, b (y i) * a (x i) - ∑ i, b (y i) * a (d⁻¹ • x i - ∑ j, c i j • z j) := by
    simp only [map_sub, map_sum, map_smul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.smul_sum,
      mul_smul_comm, sub_sub_cancel]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have small : w (∑ j, a (z j) * b (∑ i, c i j • y i)) < 1 := e ▸ (w.map_sub _ _).trans_lt (max_lt
    (by rwa [w942729, map_inv₀, inv_mul_lt_iff₀ d₀, mul_one, ← hd, ← max]) (w.map_sum_lt one_ne_zero fun i _ => by
      rw [map_mul]
      exact (mul_le_of_le_one_left' (one i)).trans_lt (hc i)))
  rw [f m z hz, Finset.sup_lt_iff zero_lt_one] at small
  have w882928 : w578634 w a (∑ j, c i₀ j • z j) < 1 := by
    rw [hz, Finset.sup_lt_iff zero_lt_one]
    exact fun j h => (Finset.le_sup (f := fun i => s.v (c i j)) (Finset.mem_univ i₀)).trans_lt (hy _ ▸ small j h)
  have := (w578634 w a).map_add_lt (hc i₀) w882928
  rw [sub_add_cancel] at this
  change w (a _) < 1 at this
  rw [map_smul, w942729, map_inv₀, hd, inv_mul_cancel₀ d₀.ne'] at this
  exact this.false

private theorem w290733 (f : v810589 s w a b) {g : ℕ} {T : Fin g → F} (h : w549286 s.v (w578634 w a) T) :
    w204336 b w (a ∘ T) := by
  classical
  let _ := (b : E →+* Ω).toAlgebra
  intro P
  let e := P.support.equivFin.symm
  have sup : ∀ u : (Fin g →₀ ℕ) → ℝ≥0, (Finset.univ.sup fun i => u (e i)) = P.support.sup u := fun u =>
    le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (e i).2) (Finset.sup_le fun d hd => by
      simpa using Finset.le_sup (f := fun i => u (e i)) (Finset.mem_univ (e.symm ⟨d, hd⟩)))
  have := f _ (fun i => MvPolynomial.aeval T (MvPolynomial.monomial (e i).1 (1 : w687479))) (fun c => by
    have co : ∀ i, (∑ j, c j • MvPolynomial.monomial (e j).1 (1 : w687479)).coeff (e i).1 = c i := fun i => by
      simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Subtype.val_inj]
    have := h (∑ j, c j • MvPolynomial.monomial (e j).1 1)
    simp only [map_sum (MvPolynomial.aeval T), map_smul] at this
    refine this.trans (le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.sup_le fun i _ => ?_))
    · rw [MvPolynomial.coeff_sum]
      refine s.v.map_sum_le fun j _ => .trans ?_ (Finset.le_sup (f := fun i => s.v (c i)) (Finset.mem_univ j))
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    · obtain c₀ | c₀ := eq_or_ne (c i) 0
      · simp [c₀]
      · exact Finset.le_sup_of_le (MvPolynomial.mem_support_iff.2 ((co i).trans_ne c₀)) (by rw [co])) fun i => P.coeff (e i)
  rw [sup fun d => w (b (P.coeff d))] at this
  refine .trans (congrArg w ?_) this
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.sum_coe_sort, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by
    simp [MvPolynomial.aeval_monomial, Finsupp.prod, mul_comm, RingHom.algebraMap_toAlgebra]

public theorem w472613 : w195811 := by
  intro _ hD F E Ω _ _ _ _ _ _ a b s w hw f
  refine ⟨symm hw f, fun _ _ => w290733 f, fun g ⟨T, h⟩ => ?_⟩
  let _ := (b : E →+* Ω).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := w687479) (S := E) (A := Ω) fun c => (b.commutes c).symm
  have := h.frame.basis.2
  refine hD w687479 F E Ω a g T inferInstance (algebraicIndependent_iff.2 fun P hP => ?_)
  have := w290733 f h.w290733 P
  rw [hP, map_zero, eq_comm, ← bot_eq_zero, Finset.sup_eq_bot_iff] at this
  exact MvPolynomial.ext _ _ fun d => by_contra fun ne => ne (by simpa using this d (MvPolynomial.mem_support_iff.2 ne))

end w439130.w611278.w561494
