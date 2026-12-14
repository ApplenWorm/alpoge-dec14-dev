import P.M96061


noncomputable section

open MvPolynomial w439130.V w439130.V.w052580

namespace w439130.w733592.w013223

theorem w306198 {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {H : MvPolynomial σ R} {d : ℕ} (hH : H.IsHomogeneous d) (c : S) (v : σ → S) :
    aeval (fun i => c * v i) H = c ^ d * aeval v H := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hH (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w454124 (Y : v827334 k K) : w546665 Y where
  count := 0
  size := 0
  eqn := fun j => j.elim0
  deg := fun j => j.elim0
  level := 1
  weight := fun j => j.elim0
  w124439 := one_pos
  homogeneous := fun j => j.elim0
  proper := fun j => j.elim0

theorem w085196 (O : ValuationSubring K) {z : K} (hz : z ∈ O) :
    ∃ u : K, O.valuation u = 1 ∧ KaehlerDifferential.D k K u = KaehlerDifferential.D k K z := by
  by_cases h : O.valuation z = 1
  · exact ⟨z, h, rfl⟩
  · refine ⟨1 + z, O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff z).2 hz) h), ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem w321350 (Y : v827334 k K) (O : ValuationSubring K) {p m : ℕ}
    {ω : w187923 k K p m} (h : w818004 k p m (O : Set K) ω) : (w454124 Y).v024771 O ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  choose u hu hD using fun a e i => w085196 (k := k) O (hz a e i)
  have hu0 : ∀ a, ∏ e, ∏ i, u a e i ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => by
      intro h0; simpa [h0] using hu a e i
  have hw : ∀ a e, w172914 k p (u a e) = w172914 k p (z a e) := fun a e => by
    simp only [w172914, hD]
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u, fun _ _ _ => none, fun a e i => hu a e i, fun a => ?_, ?_⟩
  · have hmem : c a * ∏ e, ∏ i, u a e i ∈ O := mul_mem (hc a) (prod_mem fun e _ =>
      prod_mem fun i _ => (O.valuation_le_one_iff _).1 (hu a e i).le)
    simpa [w454124] using (O.valuation_le_one_iff _).2 hmem
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (hu0 a)]
    simp only [hw]

section w667230

variable {k : Type} [Field k] (V : w475708 k)

theorem w240595 (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.v724479 P = algebraMap _ V.w045115 (Ideal.Quotient.mk V.ideal P) := by
  have h : (aeval V.v724479 : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.w045115) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.w045115).comp
        (Ideal.Quotient.mkₐ k V.ideal) :=
    algHom_ext fun i => by simp [w475708.v724479]
  exact congrArg (· P) h

theorem w355376 (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.v724479 P = 0 ↔ P ∈ V.ideal := by
  rw [w240595, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem w261923 (i : Fin (V.M + 1)) : V.v724479 i = 0 ↔ X i ∈ V.ideal := by
  rw [← w355376, aeval_X]

theorem w144128 : ∃ (Y : v827334 k V.v777681) (ι : Fin (Y.M + 1) → Fin (V.M + 1)),
    (∀ j, (Y.x j : V.w045115) = V.v724479 (ι j) / V.v724479 (ι 0)) ∧ (∀ j, X (ι j) ∉ V.ideal) ∧
      ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := by
  classical
  obtain ⟨b, hb⟩ := V.relevant
  let S := {i : Fin (V.M + 1) // X i ∉ V.ideal}
  have hcard : Fintype.card S = Fintype.card S - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨b, hb⟩⟩)).symm
  let e : Fin (Fintype.card S - 1 + 1) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let ι : Fin (Fintype.card S - 1 + 1) → Fin (V.M + 1) := fun j => (e j).1
  have hι : ∀ j, X (ι j) ∉ V.ideal := fun j => (e j).2
  have hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := fun i hi => ⟨e.symm ⟨i, hi⟩, by simp [ι]⟩
  have hc : ∀ j, V.v724479 (ι j) ≠ 0 := fun j => (w261923 V _).not.2 (hι j)
  have hmem : ∀ j, V.v724479 (ι j) / V.v724479 (ι 0) ∈ V.v777681 := fun j =>
    IntermediateField.subset_adjoin _ _ ⟨ι j, ι 0, hι 0, rfl⟩
  let x : Fin (Fintype.card S - 1 + 1) → V.v777681 := fun j => ⟨_, hmem j⟩
  refine ⟨{ M := Fintype.card S - 1, x := x, x_zero := ?_, x_ne := ?_, w501751 := ?_ }, ι,
    fun j => rfl, hι, hsurj⟩
  · exact Subtype.ext (div_self (hc 0))
  · intro j h
    exact div_ne_zero (hc j) (hc 0) (congrArg Subtype.val h)
  · rw [eq_top_iff]
    rintro y -
    have hle : V.v777681 ≤ IntermediateField.adjoin k (V.v777681.val '' Set.range x) := by
      change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.v724479 i / V.v724479 j} ≤ _
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, j, hj, rfl⟩
      by_cases hi : X i ∈ V.ideal
      · rw [(w261923 V i).2 hi, zero_div]
        exact zero_mem _
      · obtain ⟨a, rfl⟩ := hsurj i hi
        obtain ⟨a', rfl⟩ := hsurj j hj
        have h : V.v724479 (ι a) / V.v724479 (ι a') = (x a : V.w045115) / x a' := by
          simp only [x, div_div_div_cancel_right₀ (hc 0)]
        rw [h]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨x a, ⟨a, rfl⟩, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨x a', ⟨a', rfl⟩, rfl⟩)
    have hy : (y : V.w045115) ∈ (IntermediateField.adjoin k (Set.range x)).map V.v777681.val := by
      rw [IntermediateField.adjoin_map]
      exact hle y.2
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
    rwa [show z = y from Subtype.ext hzy] at hz

theorem w964460 (Y : v827334 k V.v777681) (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.w045115) = V.v724479 (ι j) / V.v724479 (ι 0)) (hc : V.v724479 (ι 0) ≠ 0)
    {H : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ} (hH : H.IsHomogeneous d) :
    aeval Y.x H = 0 ↔ rename ι H ∈ V.ideal := by
  have h : ((aeval Y.x H : V.v777681) : V.w045115) =
      (V.v724479 (ι 0))⁻¹ ^ d * aeval V.v724479 (rename ι H) := by
    have h2 : (fun i => V.v777681.val (Y.x i)) = fun i => (V.v724479 (ι 0))⁻¹ * V.v724479 (ι i) :=
      funext fun i => by
        change (Y.x i : V.w045115) = _
        rw [hx, div_eq_inv_mul]
    calc ((aeval Y.x H : V.v777681) : V.w045115) = V.v777681.val (aeval Y.x H) := rfl
      _ = aeval (fun i => V.v777681.val (Y.x i)) H := comp_aeval_apply _ _ _
      _ = aeval (fun i => (V.v724479 (ι 0))⁻¹ * V.v724479 (ι i)) H := by rw [h2]
      _ = (V.v724479 (ι 0))⁻¹ ^ d * aeval (V.v724479 ∘ ι) H := w306198 hH _ _
      _ = _ := by rw [aeval_rename]
  rw [← w355376, ← ZeroMemClass.coe_eq_zero, h]
  simp [hc]

end w667230

end w439130.w733592.w013223

namespace w439130.w733592

open w013223 in
theorem w844583 : w927896 := by
  intro w267588 k _ _ V F _ _ _ w692779 hspec
  apply w692779
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := w144128 V
  have hc : V.v724479 (ι 0) ≠ 0 := (w261923 V _).not.2 (hι 0)
  have w423081 : (w454124 Y).w778047 m τ f :=
    ⟨hp, hind, fun i O hO => w321350 Y O (hreg i O hO)⟩
  obtain ⟨G, g, hG, w860779, w312585⟩ := w267588 k V.v777681 Y (w454124 Y) p m τ f w423081 F ∅
  refine ⟨rename ι G, g, hG.rename_isHomogeneous,
    fun hmem => w860779 ((w964460 V Y ι hx hc hG).2 hmem), fun y hy => ?_⟩
  have w167635 : w405265 Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun H e hH w708344 => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have w598021 : X i ∉ V.ideal := fun w598021 => hi (by simpa using hy.2 _ w598021)
      obtain ⟨j, rfl⟩ := hsurj i w598021
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((w964460 V Y ι hx hc hH).1 w708344)
  have h := w312585 (y ∘ ι) w167635 fun w ⟨j, _⟩ => j.elim0
  rwa [← aeval_rename] at h

end w439130.w733592
