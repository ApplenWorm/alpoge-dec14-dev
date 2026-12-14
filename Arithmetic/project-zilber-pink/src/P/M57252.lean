import Mathlib
import P.M34023
import P.M71663
import P.M54936
import P.M83854
import P.M47671

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial w099071 w211692 w160848

namespace w510821.w526154

noncomputable section

theorem w262600 {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have w928189 : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', w928189, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := w099071.C.w066518.w242273 K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') w928189

theorem w599980 {F E : IntermediateField ℚ ℂ} (hFE : F ≤ E) (K₀ : IntermediateField F ℂ)
    [FiniteDimensional F K₀] : ∃ K0 : IntermediateField E ℂ, FiniteDimensional E K0 ∧
      Module.finrank E K0 ≤ Module.finrank F K₀ ∧ ∀ y ∈ K₀, y ∈ K0 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K₀
  have hFa : IsIntegral F (α : ℂ) := (IsIntegral.of_finite F α).map K₀.val
  let ι : F →+* E := (IntermediateField.inclusion hFE).toRingHom
  have hcomp : (algebraMap E ℂ).comp ι = algebraMap F ℂ := RingHom.ext fun _ => rfl
  have w527694 : ((minpoly F (α : ℂ)).map ι).Monic := (minpoly.monic hFa).map ι
  have w000881 : Polynomial.aeval (α : ℂ) ((minpoly F (α : ℂ)).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval F _
  have w686179 : IsIntegral E (α : ℂ) := ⟨_, w527694, by rw [← Polynomial.aeval_def]; exact w000881⟩
  refine ⟨IntermediateField.adjoin E {(α : ℂ)}, IntermediateField.adjoin.finiteDimensional w686179, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank w686179]
    calc (minpoly E (α : ℂ)).natDegree ≤ ((minpoly F (α : ℂ)).map ι).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E _ w000881) w527694.ne_zero
      _ = (minpoly F (α : ℂ)).natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
      _ ≤ Module.finrank F K₀ := by
          rw [show minpoly F (α : ℂ) = minpoly F α from
            minpoly.algebraMap_eq (algebraMap K₀ ℂ).injective α]
          haveI : Module.Free F K₀ := Module.Free.of_divisionRing F K₀
          exact minpoly.natDegree_le α
  · intro y hy
    have h1 : (⟨y, hy⟩ : K₀) ∈ IntermediateField.adjoin F {α} := by rw [hα]; exact IntermediateField.mem_top
    have h2 : y ∈ (IntermediateField.adjoin F {α}).map K₀.val :=
      (IntermediateField.mem_map _).2 ⟨⟨y, hy⟩, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h4 : (IntermediateField.adjoin F {(α : ℂ)}).toSubfield ≤
        (IntermediateField.adjoin E {(α : ℂ)}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨w, rfl⟩ | hz)
      · exact (IntermediateField.adjoin E {(α : ℂ)}).algebraMap_mem ⟨w, hFE w.2⟩
      · exact IntermediateField.subset_adjoin E _ hz
    exact h4 h2

theorem w332363 {σ : Type} (k : IntermediateField ℚ ℂ) {F : MvPolynomial σ ℂ} (h : ∀ m, F.coeff m ∈ k) :
    ∃ F' : MvPolynomial σ k, MvPolynomial.map (algebraMap k ℂ) F' = F :=
  (mem_range_map_iff_coeffs_subset (f := algebraMap k ℂ)).2 fun _ hz =>
    (mem_coeffs_iff.1 hz).elim fun m e => ⟨⟨_, h m⟩, e.2.symm⟩

theorem w913582 (w456038 L : IntermediateField ℚ ℂ) {n : ℕ} (x : Fin n → ℂ) {w250134 : Type} (g : w250134 → Fin n)
    (hind : AlgebraicIndependent w456038 fun s => x (g s)) (l : Fin n) (hl : ∀ s, g s ≠ l)
    (G : MvPolynomial (Fin n) ℂ) (w736210 : G ≠ 0) (hk : ∀ m, G.coeff m ∈ w456038) (hL : ∀ m, G.coeff m ∈ L)
    (w573381 : ∀ j ∈ G.vars, j = l ∨ ∃ s, g s = j) (hxL : ∀ s, x (g s) ∈ L) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ G.totalDegree ∧ (∀ j, P.coeff j ∈ L) ∧
      P.eval (x l) = aeval x G := by
  classical
  obtain ⟨f, hfX, hfC, w029106⟩ : ∃ f : Fin n → Polynomial ℂ, f l = Polynomial.X ∧
      (∀ s, f (g s) = Polynomial.C (x (g s))) ∧ ∀ j, j ≠ l → (¬ ∃ s, g s = j) → f j = 0 :=
    ⟨fun j => if j = l then Polynomial.X else if ∃ s, g s = j then Polynomial.C (x j) else 0,
      by simp, fun s => by simp [hl s], fun j h1 h2 => by simp [h1, h2]⟩
  have hf1 : ∀ j, (f j).natDegree ≤ 1 := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.natDegree_X_le
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC, Polynomial.natDegree_C]; exact zero_le_one
    · rw [w029106 j h1 h2, Polynomial.natDegree_zero]; exact zero_le_one
  have w524057 : ∀ j, f j ∈ Polynomial.lifts (algebraMap L ℂ) := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.X_mem_lifts _
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC]; exact Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hxL s⟩
    · rw [w029106 j h1 h2]; exact zero_mem _
  have w354342 : aeval f G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [aeval_def, eval₂_eq, Polynomial.algebraMap_eq]
  refine ⟨aeval f G, ?_, ?_, ?_, ?_⟩
  ·
    have hginj : Function.Injective g := Function.Injective.of_comp (f := x) hind.injective
    let y' : Option w250134 → Fin n := fun o => o.elim l g
    have hy' : Function.Injective y' := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (hl b)
      · exact absurd h (hl a)
      · exact congrArg some (hginj h)
    have w012822 : (G.vars : Set (Fin n)) ⊆ Set.range y' := fun j hj => by
      rcases w573381 j hj with rfl | ⟨s, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some s, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range G y' hy' w012822
    have w305288 : ∀ m, Q.coeff m ∈ w456038 := fun m => by
      rw [← coeff_rename_mapDomain y' hy' Q m, hQ]; exact hk _
    obtain ⟨Q', rfl⟩ := w332363 w456038 w305288
    let φ : MvPolynomial w250134 w456038 →ₐ[w456038] ℂ := aeval fun s => x (g s)
    have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 hind
    have hhom : (aeval (f ∘ y') : MvPolynomial (Option w250134) w456038 →ₐ[w456038] Polynomial ℂ) =
        (Polynomial.mapAlgHom φ).comp (optionEquivLeft w456038 w250134).toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro (_ | s)
      · simp [y', hfX]
      · simp [y', hfC, φ]
    have key : aeval f G = Polynomial.map (φ : MvPolynomial w250134 w456038 →+* ℂ) (optionEquivLeft w456038 w250134 Q') := by
      rw [← hQ, aeval_rename, aeval_map_algebraMap, hhom]
      rfl
    intro h0
    rw [key] at h0
    have h1 : optionEquivLeft w456038 w250134 Q' = 0 :=
      Polynomial.map_injective (φ : MvPolynomial w250134 w456038 →+* ℂ) hφ (by rw [h0, Polynomial.map_zero])
    have h2 : Q' = 0 := (optionEquivLeft w456038 w250134).injective (by rw [h1, map_zero])
    exact w736210 (by rw [← hQ, h2, map_zero, map_zero])
  · rw [w354342]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := G.support) _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le (s := d.support) (f := fun i => f i ^ d i)).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (d i) (hf1 i)).trans (le_of_eq (mul_one _)))).trans ?_
    exact le_totalDegree hd
  · have hmem : aeval f G ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [w354342]
      exact sum_mem fun d _ => mul_mem (Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hL d⟩)
        (prod_mem fun i _ => pow_mem (w524057 i) _)
    intro j
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem j
    rw [← hc]; exact c.2
  · have h1 : ∀ Q : MvPolynomial (Fin n) ℂ,
        Polynomial.eval (x l) (aeval f Q) = aeval (fun j => (f j).eval (x l)) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [h1, aeval_def, aeval_def]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    have w731994 : i ∈ G.vars := (mem_vars i).2 ⟨c, (mem_support_iff).2 hc, hi⟩
    rcases w573381 i w731994 with rfl | ⟨s, rfl⟩
    · rw [hfX, Polynomial.eval_X]
    · rw [hfC, Polynomial.eval_C]

theorem w990015 (w536589 : w160848.w558279) : w210499 := by
  intro A B n e D K q hA hU hFG he hq w868476
  classical
  obtain ⟨r, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have w356766 : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  have hG : ∀ S : Finset (Fin n), ∃ G : MvPolynomial (Fin n) ℂ, S.card = w211692.w455328 q + 1 →
      G ∈ q ∧ G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ (K : Set ℂ) := fun S => by
    by_cases hS : S.card = w211692.w455328 q + 1
    · obtain ⟨G, h1, h2, h3, h4, h5⟩ := w868476 S hS
      exact ⟨G, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose w639849 hGf using hG
  obtain ⟨w648733, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let w779472 : Finset ℂ := (w648733.biUnion fun g => g.coeffs) ∪
    ((Finset.univ : Finset (Finset (Fin n))).biUnion fun S => (w639849 S).coeffs) ∪ Finset.univ.image t
  let w421579 : Set ℂ := (algebraicClosure ℚ ℂ : Set ℂ) ∪ (w779472 : Set ℂ)
  let w456038 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ w421579
  have w935674 : w421579.Countable :=
    ((Algebraic.countable ℚ ℂ).mono fun z hz => (mem_algebraicClosure_iff).1 hz).union w779472.countable_toSet
  have w578897 : Countable w456038 := by
    have e : (w456038 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ w421579) : Set ℂ) := by
      show ((w456038.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ w421579)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ w421579) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union w935674)
    have h3 : ((w456038 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have w988464 : ∀ z ∈ w421579, z ∈ w456038 := fun z hz => IntermediateField.subset_adjoin ℚ w421579 hz
  have w839977 : ∀ z ∈ w779472, z ∈ w456038 := fun z hz => w988464 z (Or.inr (Finset.mem_coe.2 hz))
  have hk : ∀ g ∈ w648733, g ∈ Set.range (MvPolynomial.map (algebraMap w456038 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, w839977 c (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)))⟩, rfl⟩
  have w654377 : ∀ S m, (w639849 S).coeff m ∈ w456038 := fun S m => by
    by_cases h0 : (w639849 S).coeff m = 0
    · rw [h0]; exact zero_mem _
    · exact w839977 _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, coeff_mem_coeffs m h0⟩)))
  have w256465 : ∀ i, t i ∈ w456038 := fun i =>
    w839977 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  have w305288 : ∀ z, w974330 z → z ∈ w456038 := fun z hz => w988464 z (Or.inl (w211692.Z.w798481.w709853 hz))
  obtain ⟨x, hx, ⟨w250134, hSC, y, hcard, hind⟩, hrel⟩ := w211692.Z.w100673.v950857
    w211692.Z.w197219.w891605 w211692.Z.w197219.w479984 w456038 w578897 q hq w648733 hgs hk
  have w259650 : Function.Injective y := Function.Injective.of_comp (f := x) hind.injective
  haveI : Fintype w250134 := Fintype.ofFinite w250134
  let w459056 : w250134 ≃ Fin (Fintype.card w250134) := Fintype.equivFin w250134
  let u : Fin (Fintype.card w250134) → ℂ := fun j => x (y (w459056.symm j))
  let t2 : Fin (Fintype.card w250134 + r) → ℂ := fun j => Sum.elim u t (finSumFinEquiv.symm j)
  have hu : AlgebraicIndependent w456038 u := hind.comp w459056.symm w459056.symm.injective
  have w342257 : AlgebraicIndependent ℚ t2 :=
    (ht.sumElim_of_tower (S := w456038) (fun z ⟨i, hi⟩ => ⟨⟨t i, w256465 i⟩, hi⟩) hu).comp _
      finSumFinEquiv.symm.injective
  let E : IntermediateField ℚ ℂ := w099071.C.w297251 t2
  have w475601 : ∀ j, t2 j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hxE : ∀ s, x (y s) ∈ E := fun s => by
    have := w475601 (finSumFinEquiv (Sum.inl (w459056 s)))
    simpa [t2, u] using this
  have w021880 : ∀ i, t i ∈ E := fun i => by
    have := w475601 (finSumFinEquiv (Sum.inr i))
    simpa [t2] using this
  have hFE : w099071.C.w297251 t ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact w021880 i)
  obtain ⟨K0, w998411, w284902, w101142⟩ := w599980 hFE K₀
  have w887286 : ∀ z ∈ E, z ∈ K0 := fun z hz => K0.algebraMap_mem ⟨z, hz⟩
  have w242591 : ∀ a ∈ K0, ∀ j, (Polynomial.X - Polynomial.C a).coeff j ∈ K0 := by
    intro a ha j
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem K0 | exact zero_mem K0 | exact ha
  have halg : ∀ l, IsAlgebraic E (x l) ∧ (minpoly E (x l)).natDegree ≤ D * e := by
    intro l
    by_cases hl : ∃ s, y s = l
    · obtain ⟨s, rfl⟩ := hl
      obtain ⟨h1, h2⟩ := w262600 K0 (x (y s)) (Polynomial.X - Polynomial.C (x (y s)))
        (Polynomial.X_sub_C_ne_zero _) (w242591 _ (w887286 _ (hxE s))) (by simp)
      refine ⟨h1, h2.trans ?_⟩
      rw [Polynomial.natDegree_X_sub_C, mul_one]
      exact w284902.trans (hrank.trans (Nat.le_mul_of_pos_right D he))
    · push_neg at hl
      have w604852 : l ∉ Finset.univ.image y := by simpa using hl
      have hS : (insert l (Finset.univ.image y)).card = w211692.w455328 q + 1 := by
        rw [Finset.card_insert_of_notMem w604852, Finset.card_image_of_injective _ w259650,
          Finset.card_univ, ← hcard, Nat.card_eq_fintype_card]
      obtain ⟨w305340, w736210, w779249, w405861, hGK⟩ := hGf _ hS
      obtain ⟨P, hP0, w513159, hPc, hPe⟩ := w913582 w456038 (K0.restrictScalars ℚ) x y hind l hl _ w736210
        (w654377 _) (fun m => (IntermediateField.mem_restrictScalars ℚ).2 (w101142 _ (w356766 _ (hGK m))))
        (fun j hj => by
          rcases Finset.mem_insert.1 (w405861 hj) with h | h
          · exact Or.inl h
          · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
            exact Or.inr ⟨s, hs⟩)
        (fun s => (IntermediateField.mem_restrictScalars ℚ).2 (w887286 _ (hxE s)))
      have hz : P.eval (x l) = 0 := hPe.trans (hx _ w305340)
      obtain ⟨h1, h2⟩ := w262600 K0 (x l) P hP0
        (fun j => (IntermediateField.mem_restrictScalars ℚ).1 (hPc j)) hz
      exact ⟨h1, h2.trans (Nat.mul_le_mul (w284902.trans hrank) (w513159.trans w779249))⟩
  have hL := w536589 (A : ℝ) B (by exact_mod_cast hA) hU (Fintype.card w250134 + r) t2 w342257 (D * e)
  have key : (((2 * A * D * e) ^ w927159 B : ℕ) : ℝ) = (2 * (A : ℝ) * ((D * e : ℕ) : ℝ)) ^ w927159 B := by
    push_cast; ring
  refine ⟨fun i c hc w264725 => ?_, fun i k N ⟨z, hz, w815141⟩ w479665 => ?_⟩
  · have hxi : x i = c := w264725 x hx
    have h := (hL.2 (x i) (halg i).1 (halg i).2 (by rw [hxi]; exact hc)).1
    rw [hxi, ← key] at h
    exact h
  · have hM : w528275 N (x i) (x k) := w479665 x hx
    have hnc : ¬ w974330 (x i) := by
      intro w672386
      have hmem := w305288 _ w672386
      have h0 : aeval x (X i - C (⟨x i, hmem⟩ : w456038) : MvPolynomial (Fin n) w456038) = 0 := by simp
      have h1 := hz _ (hrel _ h0)
      have h2 : z i = x i := by simpa [sub_eq_zero] using h1
      exact w815141 (h2 ▸ w672386)
    have h := hL.1 (x i) (x k) N (halg i).1 (halg k).1 (halg i).2 (halg k).2 hnc hM
    rw [← key] at h
    exact_mod_cast h

end

end w510821.w526154

namespace w510821

theorem w187066 : w160848.w558279 → w210499 := w510821.w526154.w990015

end w510821
