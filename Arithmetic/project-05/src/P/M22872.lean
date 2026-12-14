module
public import P.M77372
public import P.M04861

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w473788

namespace w794795
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

def v064536 (G : ω.w606158) (o o' : Fin (r + 1)) : Set (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Set.range (fun i => rename Sum.inl (ρ i)) ∪ Set.range (fun i => rename Sum.inr (ρ i)) ∪
    {X (Sum.inl o) - 1, X (Sum.inr o') - 1} ∪ {q | ∃ j w696705, ω.Λ w696705 = ∅ ∧ q = G.law j w696705}

theorem w760866 (G : ω.w606158) {o o' : Fin (r + 1)} {L : Type} [Field L] [Algebra k L]
    {x y : Fin (r + 1) → L} (hx : ω.w402805 o x) (hy : ω.w402805 o' y) {q} (hq : q ∈ v064536 G o o') :
    aeval (Sum.elim x y) q = 0 ∨ ∃ j w696705, ω.Λ w696705 = ∅ ∧ q = G.law j w696705 := by
  rcases hq with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | hq
  · left
    rw [aeval_rename, Sum.elim_comp_inl]
    exact hx.2.2 i
  · left
    rw [aeval_rename, Sum.elim_comp_inr]
    exact hy.2.2 i
  · left
    rcases hq with rfl | rfl
    · simp [hx.2.1]
    · simp [hy.2.1]
  · exact Or.inr hq

theorem w307008 (hρ : v178736 ρ) (G : ω.w606158) {o o' : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (ho' : ω.Λ o' = ∅) : Ideal.span (v064536 G o o') = ⊤ := by
  by_contra w713276
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ k M) ∘ X
  have w579418 : ∀ q ∈ v064536 G o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have w003287 : ∀ (b : Fin (r + 1)) (s : Fin (r + 1) → Fin (r + 1) ⊕ Fin (r + 1)), ω.Λ b = ∅ →
      (∀ i, rename s (ρ i) ∈ v064536 G o o') → X (s b) - 1 ∈ v064536 G o o' → ω.w402805 b (e ∘ s) := by
    intro b s hb w691115 hs
    refine ⟨hb, ?_, fun i => ?_⟩
    · have h := w579418 _ hs
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    · rw [← aeval_rename]
      exact w579418 _ (w691115 i)
  have hx := w003287 o Sum.inl ho (fun i => Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))) (Or.inl (Or.inr (Or.inl rfl)))
  have hy := w003287 o' Sum.inr ho' (fun i => Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    (Or.inl (Or.inr (Or.inr rfl)))
  obtain ⟨P, hP⟩ := v294081.w345183 hρ hx.2.2 ⟨o, ho, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := v294081.w345183 hρ hy.2.2 ⟨o', ho', by rw [hy.2.1]; exact one_ne_zero⟩
  obtain ⟨j, l, hjl⟩ := G.complete _ P Q _ _ hP hQ
  obtain ⟨w696705, w343778, hz⟩ := (G.sound _ P Q _ _ hP hQ j l hjl).v283658
  apply hz
  rw [Sum.elim_comp_inl_inr]
  exact w579418 _ (Or.inr ⟨j, w696705, w343778, rfl⟩)

theorem w713358 {σ L : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (p : MvPolynomial σ k)
    (hp : ∀ t ∈ p.coeffs, algebraMap k L t ∈ O) {x : σ → L} (hx : ∀ i, x i ∈ O) : aeval x p ∈ O := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hp _ (coeff_mem_coeffs m (mem_support_iff.mp hm)))
    (prod_mem fun i _ => pow_mem (hx i) _)

theorem w662674 {L : Type} [Field L] [Algebra k L] {O : ValuationSubring L} {P : ω.v294081 L} {x y}
    (hx : P.v753664 x) (hy : P.v753664 y) (h : w737083 ω.Λ O x) : w737083 ω.Λ O y := by
  obtain ⟨u, hu, rfl⟩ := hx.w317189 hy
  obtain ⟨o, ho, hxo, hO⟩ := h
  refine ⟨o, ho, by simp [hu, hxo], fun l => ?_⟩
  simpa [mul_div_mul_left _ _ hu] using hO l

theorem w533555 (hρ : v178736 ρ) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {P : ω.v294081 L} {x} (hP : P.v753664 x) (hx : w737083 ω.Λ O x) :
    ∃ o x', ω.w402805 o x' ∧ P.v753664 x' ∧ ∀ l, x' l ∈ O := by
  obtain ⟨o, ho, hxo, hO⟩ := hx
  have h := hP.smul (inv_ne_zero hxo)
  refine ⟨o, _, ⟨ho, ?_, v294081.v753664.v754373 hρ h⟩, h, fun l => ?_⟩
  · simp [hxo]
  · simpa [div_eq_inv_mul] using hO l

theorem w008760 (G : ω.w606158) {o o' : Fin (r + 1)} {n : ℕ}
    {f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hg : ∀ i, g i ∈ v064536 G o o')
    (hfg : ∑ i, f i * g i = 1) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hf : ∀ i, ∀ t ∈ (f i).coeffs, algebraMap k L t ∈ O)
    (w451795 : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O) {P Q : G.v294081 L} {x y}
    (hx : ω.w402805 o x) (hy : ω.w402805 o' y) (hPx : P.v753664 x) (w611094 : Q.v753664 y) (w538510 : ∀ l, x l ∈ O)
    (w598112 : ∀ l, y l ∈ O) : ∃ z, (P - Q).v753664 z ∧ w737083 ω.Λ O z := by
  have w578394 : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [w538510, w598112]
  obtain ⟨j, w696705, w343778, hv1⟩ : ∃ j w696705, ω.Λ w696705 = ∅ ∧ 1 ≤ O.valuation (aeval (Sum.elim x y) (G.law j w696705)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval (Sum.elim x y) (f i) * aeval (Sum.elim x y) (g i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases w760866 G hx hy (hg i) with h0 | ⟨j, w696705, w343778, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w713358 O _ (hf i) w578394))).trans_lt
          (hno j w696705 w343778)
    have h1 := congrArg (aeval (Sum.elim x y)) hfg
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  have hle : O.valuation (aeval (Sum.elim x y) (G.law j w696705)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (w713358 O _ (w451795 j w696705) w578394)
  have h1 := le_antisymm hle hv1
  have hz : aeval (Sum.elim x y) (G.law j w696705) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (aeval (Sum.elim x y) (G.law j w696705))⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  refine ⟨_, G.sound L P Q x y hPx w611094 j w696705 hz, w696705, w343778, hz, fun l => ?_⟩
  rw [div_eq_mul_inv]
  exact mul_mem (w713358 O _ (w451795 j l) w578394) hinv

end w794795

open w794795 in
theorem w035770 : w794795 := by
  intro k _ r ι ρ hρ ω G
  classical
  have hc : ∀ o o' : Fin (r + 1), ∃ (n : ℕ) (f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ω.Λ o = ∅ → ω.Λ o' = ∅ → (∀ i, g i ∈ v064536 G o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : ω.Λ o = ∅ ∧ ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) ∈ Ideal.span (v064536 G o o') := by
        rw [w307008 hρ G h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  obtain ⟨w737203, w868186, hz₀⟩ := (0 : G.v294081 k).2.2
  set z₀ := (0 : G.v294081 k).1.rep
  refine ⟨(Finset.univ.biUnion fun p : Fin (r + 1) × Fin (r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs) ∪
    (Finset.univ.biUnion fun p : Fin G.n × Fin (r + 1) => (G.law p.1 p.2).coeffs) ∪
    Finset.univ.image (fun l => z₀ l / z₀ w737203), fun L _ _ O hT => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap k L t ∈ O := fun o o' i t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩⟩)))
  have w451795 : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O := fun j l t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _, ht⟩)))
  have hsub : ∀ P Q : G.v294081 L, (∃ x, P.v753664 x ∧ w737083 ω.Λ O x) → (∃ x, Q.v753664 x ∧ w737083 ω.Λ O x) →
      ∃ z, (P - Q).v753664 z ∧ w737083 ω.Λ O z := by
    rintro P Q ⟨x, hPx, hx⟩ ⟨y, w611094, hy⟩
    obtain ⟨o, x', hx', w267805, w538510⟩ := w533555 hρ hPx hx
    obtain ⟨o', y', hy', w651556, w598112⟩ := w533555 hρ w611094 hy
    obtain ⟨hg, hfg'⟩ := hfg o o' hx'.1 hy'.1
    exact w008760 G hg hfg' O (hf o o') w451795 hx' hy' w267805 w651556 w538510 w598112
  have w579418 : ∃ x, (0 : G.v294081 L).v753664 x ∧ w737083 ω.Λ O x := by
    have h := G.w508735 hρ (Algebra.ofId k L) (v294081.w627354 (0 : G.v294081 k))
    rw [map_zero] at h
    refine ⟨_, h, w737203, w868186, (map_ne_zero _).2 hz₀, fun l => ?_⟩
    rw [← map_div₀]
    exact hT _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  refine ⟨AddSubgroup.ofSub {P | ∃ x, P.v753664 x ∧ w737083 ω.Λ O x} ⟨0, w579418⟩ fun P hP Q hQ => ?_,
    fun P x hP => ⟨fun ⟨y, hy, hI⟩ => w662674 hy hP hI, fun hI => ⟨x, hP, hI⟩⟩⟩
  obtain ⟨z, hz, hI⟩ := hsub P Q hP hQ
  exact ⟨z, by rwa [← sub_eq_add_neg], hI⟩

end w387988.w430892
