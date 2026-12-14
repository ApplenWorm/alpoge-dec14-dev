import P.M28110

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Matrix MvPolynomial w581521 w399838.B.w265724
theorem v036057 (alg : w399838.B.w655437) : w602770 := fun A κ _ Y θ b u h Δ p fb m h0 n0 w277002 w802905 w538570 u0 => by
  classical
  obtain ⟨d, S, ind, q⟩ := alg A κ Y θ h Δ ⟨p, m, h0⟩ fb
  replace q : ∀ b u, v364617 Y θ h b u → ∃ Q, w647678 S Y θ b u Q ∧ Q.natDegree ≤ Δ := fun b u o =>
    (q b u ⟨o.1.1, o.1.2, o.2⟩).imp fun _ a => ⟨⟨a.1, a.2.2⟩, a.2.1⟩
  choose R r _ using fun c => q _ _ (w802905 c)
  obtain ⟨Q₀, q0, -⟩ := q _ _ (w538570 0 (isHomogeneous_zero _ _ _))
  have w022064 : ∀ {Q : Polynomial (MvPolynomial (Fin d) ℂ)}, Q.Monic → {a | Q.eval₂ (eval (S *ᵥ θ p)) a = 0}.Finite := fun a => by
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map] using Polynomial.finite_setOf_isRoot (a.map (eval (S *ᵥ θ p))).ne_zero
  have s0 : S *ᵥ θ p ≠ 0 := fun z => n0 (funext fun c => by_contra fun n => Set.infinite_range_of_injective (mul_left_injective₀ n)
    ((w022064 (r c).1).subset (Set.range_subset_iff.2 fun s => by simpa [mulVec_smul, z] using (r c).v081207 m s)))
  have fin : {v : κ → ℂ | (∀ c, v c ∈ {a | (R c).eval₂ (eval (S *ᵥ θ p)) a = 0}) ∧ S *ᵥ v = S *ᵥ θ p ∧ v ≠ θ p}.Finite :=
    (Set.Finite.pi' fun c => w022064 (r c).1).subset fun _ a => a.1
  have := fin.to_subtype
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun v : fin.toFinset => (Submodule.span ℂ {θ p}).mkQ v) fun v z => by
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 z)
    obtain ⟨-, e1, e2⟩ := fin.mem_toFinset.1 v.2
    rw [← e] at e1 e2
    exact e2 (by rw [smul_left_injective ℂ s0 ((mulVec_smul _ _ _).symm.trans (e1.trans (one_smul _ _).symm)), one_smul])
  obtain ⟨ℓ, l1, w079641⟩ : ∃ ℓ : MvPolynomial κ ℂ, ℓ.IsHomogeneous 1 ∧ ∀ v, eval v ℓ = (f ∘ₗ (Submodule.span ℂ {θ p}).mkQ) v :=
    ⟨∑ c, X c * C ((f ∘ₗ (Submodule.span ℂ {θ p}).mkQ) (Pi.single c 1)), .sum _ _ _ fun c _ => (isHomogeneous_X _ c).mul (isHomogeneous_C _ _),
      fun v => by conv_rhs => rw [pi_eq_sum_univ' v]
                  simp only [map_sum, map_mul, eval_X, eval_C, map_smul, smul_eq_mul]⟩
  obtain ⟨t, ht⟩ := (Set.Finite.image2 (fun v a => -a / eval v ℓ ^ b) fin (w022064 q0.1)).exists_notMem
  have hL : (C t * ℓ ^ b).IsHomogeneous b := by simpa using (isHomogeneous_C _ t).mul (l1.pow b)
  have Lp : eval (θ p) (C t * ℓ ^ b) = 0 := by simp [w079641, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _), w277002.ne']
  have Lv : ∀ v ∈ fin.toFinset, Q₀.eval₂ (eval (S *ᵥ θ p)) (0 - eval v (C t * ℓ ^ b)) ≠ 0 := fun v i z => ht ⟨v, fin.mem_toFinset.1 i, _, z, by
    simp [pow_ne_zero b ((w079641 v).trans_ne (hf ⟨v, i⟩))]⟩
  generalize C t * ℓ ^ b = L at hL Lp Lv
  obtain ⟨Q₁, w087246, w105579⟩ := q _ _ (w538570 L hL)
  obtain ⟨Q, w358612, w862949, w343697⟩ := v540313 ind (w538570 L hL).2.1 w087246 fun c => ⟨_, r c⟩
  have ev : ∀ v, eval v (Q.eval₂ (v642264 S) L) = Q.eval₂ (eval (S *ᵥ v)) (eval v L) := fun v => by rw [Polynomial.hom_eval₂, w258334]
  refine ⟨Q.eval₂ (v642264 S) L, ⟨⟨_, Nat.mul_le_mul_right b (w862949.trans w105579), ?_⟩, fun _ => trivial⟩, fun z => ?_, fun x i z => ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine .sum _ _ _ fun j l => ?_
    have := ((w358612.2.1 j).aeval _ fun i => IsHomogeneous.sum .univ _ (0 + 1) fun c _ => (isHomogeneous_C _ (S i c)).mul
      (isHomogeneous_X _ c)).mul (hL.pow j)
    rwa [zero_add, one_mul, mul_comm b, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 l))] at this
  · obtain ⟨z, w617143, w020316, w209388⟩ := w343697 _ _ ((ev _).symm.trans z)
    have w569478 : ∀ (Q : Polynomial (MvPolynomial (Fin d) ℂ)) R, (∀ x ∈ Y, ∀ s : ℂ, Q.eval₂ (eval (S *ᵥ (s • θ x)))
        (eval (Sum.elim (s • θ x) fun _ => s ^ b * (u x + eval (θ x) L)) R) = 0) → Q.eval₂ (eval (S *ᵥ θ p)) (eval z R) = 0 := fun Q R a => by
      rw [← w020316, ← w496797]
      refine w617143 _ fun y i => ?_
      obtain ⟨s, -, x, i', rfl⟩ := w084880.1 i
      exact (w496797 _ R).trans (a x i' s)
    by_cases c : z ∘ Sum.inl = θ p
    · obtain ⟨s, -, x, i, rfl⟩ := w084880.1 ((w538570 L hL).2.2 z w617143 (c ▸ h0))
      exact u0 (add_eq_right.1 (((w538570 L hL).1.1 x i p m s c.symm).trans w209388))
    refine Lv _ (fin.mem_toFinset.2 ⟨fun c => ?_, w020316, c⟩) ?_
    · simpa using w569478 (R c) (X (.inl c)) fun x i s => by simpa using (r c).v081207 i s
    · have := w569478 Q₀ (X (.inr ()) - rename Sum.inl L) fun x i s => by
        simpa [eval_rename, mul_add, w479638 hL] using q0.v081207 i s
      rwa [map_sub, eval_X, eval_rename, w209388, Lp] at this
  · simpa only [ev, z, zero_add] using w358612.2.2 x i
end w837530.v821721
