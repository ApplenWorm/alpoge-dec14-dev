import P.M72019
import P.M95212
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open w955610.D w955610.w803503 Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra w687479 Ω]
theorem w343678 [IsAlgClosed Ω] (K : IntermediateField w687479 Ω) (η : Fin N → Ω) [FiniteDimensional K (adjoin K (range η))] {ρ : Ω}
    (m : ρ ∈ K) (n : ρ ≠ 0) : ∃ (c : Fin N → w687479) (β : Fin (finrank K (adjoin K (range η))) → Ω),
    LinearIndependent K (fun i : Fin (finrank K (adjoin K (range η))) => (∑ l, c l • η l) ^ (i : ℕ)) ∧
      ∀ g ∈ adjoin K (range η), ∃ t : _ → K, g = ∑ i, (t i : Ω) * β i ∧ ∀ i, ∃ (J : Type) (_ : Fintype J) (τ : J → Ω ≃ₐ[K] Ω),
        (t i : Ω) = ∑ j, τ j (g * (ρ * ∑ l, c l • η l) ^ (i : ℕ)) := by
  classical
  haveI := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  obtain ⟨y, hy, ext⟩ : ∃ y : Fin N → adjoin K (range η), (∀ l, (y l : Ω) = η l) ∧
      ∀ φ ψ : adjoin K (range η) →ₐ[K] Ω, φ ∘ y = ψ ∘ y → φ = ψ :=
    ⟨fun l => ⟨η l, subset_adjoin _ _ (mem_range_self l)⟩, fun _ => rfl, fun φ ψ h =>
      IntermediateField.adjoin_algHom_ext K (by rintro _ ⟨l, rfl⟩; exact congrFun h l)⟩
  generalize adjoin K (range η) = L at *
  obtain ⟨c, hc⟩ := w611696 (k := w687479) (range fun φ : L →ₐ[K] Ω => φ ∘ y) (finite_range _)
  have e : ∀ φ : L →ₐ[K] Ω, φ (∑ l, algebraMap w687479 K (c l) • y l) = ∑ l, c l • φ (y l) := fun φ => by
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ => (map_smul φ _ _).trans (algebraMap_smul K _ _)
  have e0 := e L.val
  simp only [IntermediateField.coe_val, hy] at e0
  have li := linearIndependent_pow (K := K) (∑ l, algebraMap w687479 K (c l) • y l)
  rw [(Field.primitive_element_iff_minpoly_natDegree_eq K _).1 ((Field.primitive_element_iff_algHom_eq_of_eval' K Ω
    (fun _ => IsAlgClosed.splits _) _).2 fun φ ψ h => ext φ ψ (hc ⟨φ, rfl⟩ ⟨ψ, rfl⟩ ((e φ).symm.trans (h.trans (e ψ)))))] at li
  generalize ∑ l, algebraMap w687479 K (c l) • y l = θ at li e0
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank K L)) K L, ∀ i, (b i : Ω) = (ρ * θ) ^ (i : ℕ) :=
    ⟨basisOfLinearIndependentOfCardEqFinrank' _ (li.units_smul fun i => Units.mk0 (⟨ρ, m⟩ : K)
      (fun k => n (congrArg Subtype.val k)) ^ (i : ℕ)) (by simp), fun i => by
      simp [basisOfLinearIndependentOfCardEqFinrank', Units.smul_def, mul_pow, Algebra.smul_def]⟩
  refine ⟨c, fun i => b.traceDual i, ?_, fun g hg => ⟨b.traceDual.repr ⟨g, hg⟩, ?_, fun i => ?_⟩⟩
  · simpa [Function.comp_def, e0] using li.map' L.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  · simpa [Algebra.smul_def] using congrArg Subtype.val (b.traceDual.sum_repr ⟨g, hg⟩).symm
  · choose τ hτ using fun σ : L →ₐ[K] Ω => v905798 ((w879837 L.val fun _ : Unit => ⟨g, hg⟩ * b i).trans (w879837 σ _).symm)
    refine ⟨_, inferInstance, τ, ?_⟩
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← e0, ← hb]
    exact (trace_eq_sum_embeddings (K := K) (L := L) Ω).trans (Finset.sum_congr rfl fun σ _ => (congrFun (hτ σ) ()).symm)
theorem w912222 {ξ : Fin N → Ω} {D : ℕ} {a : Ω} (h : w357067 w687479 ξ D a) (τ : Ω ≃ₐ[adjoin w687479 (range ξ)] Ω) : w357067 w687479 ξ D (τ a) := by
  intro O hO
  obtain ⟨w, w579066, w247127, w187560⟩ := w302855 (O.comap (τ : Ω →+* Ω)) ξ a D (h _ fun c =>
    (congrArg (· ∈ O) (τ.commutes (algebraMap w687479 _ c))).mpr (hO c))
  have : τ w = w ∧ O.valuation w ≤ max 1 (w874281 O ξ) := by
    rcases w247127 with rfl | ⟨j, rfl⟩
    · simp
    · exact ⟨τ.commutes ⟨_, subset_adjoin _ _ (mem_range_self j)⟩, le_max_of_le_right (w975473 O ξ j)⟩
  refine le_trans ((w456248 O (pow_ne_zero D w579066)).2 ?_) ((map_pow _ _ _).trans_le (pow_le_pow_left' this.2 D))
  simpa [this.1, div_eq_mul_inv] using w187560
theorem w896221 [IsAlgClosed Ω] {ξ η : Fin N → Ω} (i : v658437 ξ)
    [FiniteDimensional (adjoin w687479 (range ξ)) (adjoin (adjoin w687479 (range ξ)) (range η))] {r : w047994 N} {D : ℕ}
    (r1 : r.totalDegree ≤ D) (r2 : aeval ξ r ≠ 0) (w080042 : ∀ l, w357067 w687479 ξ D (aeval ξ r * η l)) {a : ℕ}
    (ha : finrank (adjoin w687479 (range ξ)) (adjoin (adjoin w687479 (range ξ)) (range η)) = a) (p q : ℕ) :
    (a * (p + N).choose N : ℕ) ≤ Module.rank w687479 (w720778 w687479 ξ η p a) ∧
      Module.rank w687479 (w720778 w687479 ξ η p q) ≤ (a * (p + D * q + D * a + N).choose N : ℕ) := by
  have w217705 := w407519 (F := adjoin w687479 (range ξ)) fun l => subset_adjoin _ _ (mem_range_self (f := ξ) l)
  obtain ⟨c, β, li, H⟩ := w343678 _ η (w217705 r) r2
  subst ha
  have w693887 : ∑ l, c l • η l = aeval η (∑ l, c l • X l : w047994 N) := by simp
  have w950310 : (∑ l, c l • X l : w047994 N).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun l _ => (totalDegree_smul_le _ _).trans (totalDegree_X l).le
  have hr : ∀ (B : w047994 N) q, B.totalDegree ≤ q → w357067 w687479 ξ (D * q) (aeval ξ r ^ q * aeval η B) := fun B q hB O hO => by
    rw [map_mul, map_pow, pow_mul]
    refine (mul_le_mul' le_rfl (w333789 η hB O hO)).trans ((mul_pow _ _ _).ge.trans (pow_le_pow_left' ?_ q))
    have := w333789 ξ r1 O hO
    rw [mul_max, mul_one]
    refine max_le this (Finset.sup_induction (p := fun x => O.valuation (aeval ξ r) * x ≤ max 1 (w874281 O ξ) ^ D)
      ((mul_zero _).trans_le zero_le') (fun a x b y => ?_) fun l _ =>
      (map_mul _ _ _).ge.trans (w080042 l O hO))
    rcases le_total a b with k | k <;> simpa [k]
  refine ⟨?_, ?_⟩
  · have l1 : LinearIndependent w687479 fun m : Fin N →₀ ℕ => (⟨_, w217705 (monomial m 1)⟩ : adjoin w687479 (range ξ)) :=
      .of_comp (adjoin w687479 (range ξ)).val.toLinearMap ((basisMonomials (Fin N) w687479).linearIndependent.map'
        (aeval ξ : w047994 N →ₐ[w687479] Ω).toLinearMap (LinearMap.ker_eq_bot.2 i))
    have w079641 := linearIndependent_smul (l1.comp (Subtype.val : ((Finset.range (p + 1)).biUnion fun j =>
      (Finset.univ : Finset (Fin N)).finsuppAntidiag j) → _) Subtype.val_injective) li
    refine le_trans ?_ ((rank_span w079641).ge.trans (Submodule.rank_mono (Submodule.span_mono ?_)))
    · rw [Cardinal.mk_range_eq _ w079641.injective, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_right _ (w604450 N p)
    · rintro _ ⟨⟨⟨m, hm⟩, j⟩, rfl⟩
      obtain ⟨s, s1, s2⟩ := Finset.mem_biUnion.1 hm
      refine ⟨monomial m 1, (∑ l, c l • X l) ^ (j : ℕ), (totalDegree_monomial_le _ _).trans ?_,
        (totalDegree_pow _ _).trans ((Nat.mul_le_mul j.2.le w950310).trans_eq (mul_one _)), by rw [map_pow, ← w693887]; rfl⟩
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact (Finset.mem_finsuppAntidiag.1 s2).1.trans_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 s1))
  · refine le_trans (Submodule.rank_mono (Submodule.span_le.2 ?_)) (w444833 ξ (fun j => β j / aeval ξ r ^ q) _)
    rintro _ ⟨A, B, hA, hB, rfl⟩
    have m1 : ∀ P : w047994 N, aeval ξ P ∈ adjoin (adjoin w687479 (range ξ)) (range η) := fun P =>
      IntermediateField.algebraMap_mem _ (⟨aeval ξ P, w217705 P⟩ : adjoin w687479 (range ξ))
    have w066881 : aeval η B ∈ (adjoin (adjoin w687479 (range ξ)) (range η)).restrictScalars w687479 := w407519 (fun l =>
      (IntermediateField.mem_restrictScalars w687479).2 (subset_adjoin _ _ (mem_range_self l))) B
    obtain ⟨t, t1, t2⟩ := H (aeval ξ A * (aeval ξ r ^ q * aeval η B)) (mul_mem (m1 A)
      (mul_mem (pow_mem (m1 r) q) ((IntermediateField.mem_restrictScalars w687479).1 w066881)))
    rw [mul_left_comm, mul_comm, ← eq_div_iff (pow_ne_zero q r2), Finset.sum_div] at t1
    rw [t1]
    refine sum_mem fun j _ => Submodule.subset_span ?_
    obtain ⟨J, _, τ, e⟩ := t2 j
    refine (w003350 i (t j).2 fun O hO => ?_).imp fun Q k => ⟨j, k.1, by rw [k.2, mul_div_assoc]⟩
    rw [e]
    refine O.valuation.map_sum_le fun s _ => w912222 (fun O hO => ?_) _ O hO
    rw [map_mul, map_mul, pow_add, pow_add, mul_pow, w693887, ← map_pow (aeval η)]
    exact mul_le_mul' (mul_le_mul' (w333789 ξ hA O hO) (hr B q hB O hO)) ((hr _ j ((totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ w950310).trans_eq (mul_one _))) O hO).trans
        (pow_le_pow_right' (le_max_left _ _) (Nat.mul_le_mul_left _ j.2.le)))
theorem w123849 (int : w299484) : w942768 := fun N => by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), fun T S Ω' _ _ w005195 η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[w687479] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank w687479 (w720778 w687479 w005195 η' p q) = finrank w687479 (w720778 w687479 (φ ∘ w005195) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule w687479 Ω => finrank w687479 U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [v713420, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, w851393 w687479 (φ ∘ w005195) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ w005195 = ξ at t i al
  generalize φ ∘ η' = η at t al
  have w741901 : ∀ s, w851393 w687479 ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [w179986 ξ l, al l]
  obtain ⟨r, r1, r2, w080042, -⟩ := int T S Ω _ Sum.inl 1 h d t w741901 (by simp) (by simp)
  obtain ⟨f1, f2⟩ := w862551 (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact w741901) (adjoin w687479 (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin w687479 (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (v153280 ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := w896221 (η := η) i r1 r2 (fun l => w080042 (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (w181628 h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := w019502 h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (w181628 h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith

end w901613.K
