module

public import P.M83944

@[expose] public section

noncomputable section

namespace w439130.V.w052580

open MvPolynomial w439130.V.w618655

variable {K : Type} [Field K] [CharZero K]

private lemma w933288 {k : IntermediateField ℚ K} {S : Set K} {w : K} (hw : w ∈ k) :
    w ∈ IntermediateField.adjoin k S :=
  IntermediateField.algebraMap_mem (IntermediateField.adjoin k S) (⟨w, hw⟩ : k)

private lemma w048821 {a n : ℕ} (Y : Fin a ⊕ Fin n → K) (ϑ : K) (hY : AlgebraicIndependent ℚ Y)
    (w370961 : IsAlgebraic (gen Y) ϑ) (hgen : (gen fun o : Option _ => o.elim ϑ Y) = ⊤) :
    w502629 (gen (Y ∘ Sum.inl)) K n := by
  classical
  have h2 : IntermediateField.adjoin (gen Y) {ϑ} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ gen (fun o : Option _ => o.elim ϑ Y) := by rw [hgen]; trivial
    have hle : gen (fun o : Option _ => o.elim ϑ Y) ≤
        (IntermediateField.adjoin (gen Y) {ϑ}).restrictScalars ℚ := by
      apply IntermediateField.adjoin_le_iff.2
      rintro _ ⟨o, rfl⟩
      rcases o with _ | i
      · exact (IntermediateField.mem_restrictScalars _).2
          (IntermediateField.subset_adjoin _ _ (Set.mem_singleton ϑ))
      · exact (IntermediateField.mem_restrictScalars _).2
          (w933288 (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩))
    exact hle hw
  have h1 : Algebra.IsAlgebraic (gen Y) (IntermediateField.adjoin (gen Y) {ϑ}) :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (gen Y) K).2 (by
      rintro _ rfl; exact w370961)
  have halg : Algebra.IsAlgebraic (gen Y) K := by
    refine ⟨fun w => ?_⟩
    have hw : w ∈ IntermediateField.adjoin (gen Y) {ϑ} := by rw [h2]; trivial
    exact (h1.isAlgebraic ⟨w, hw⟩).algHom (IntermediateField.val _)
  have w343028 : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range Y)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  have hind : AlgebraicIndependent (Algebra.adjoin ℚ (Set.range (Y ∘ Sum.inl))) (Y ∘ Sum.inr) := by
    have h := hY.comp Sum.swap fun x w hxw => by simpa using congrArg Sum.swap hxw
    have he : Y ∘ Sum.swap = Sum.elim (Y ∘ Sum.inr) (Y ∘ Sum.inl) := by
      ext (i | i) <;> rfl
    rw [he] at h
    exact (AlgebraicIndependent.sumElim_iff.1 h).2
  refine ⟨Y ∘ Sum.inr, ?_⟩
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff, hind.isTranscendenceBasis_iff_isAlgebraic]
  have hres : (Algebra.adjoin (Algebra.adjoin ℚ (Set.range (Y ∘ Sum.inl)))
      (Set.range (Y ∘ Sum.inr))).restrictScalars ℚ = Algebra.adjoin ℚ (Set.range Y) := by
    rw [← Algebra.adjoin_algebraMap_image_union_eq_adjoin_adjoin]
    congr 1
    ext w
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Set.image_id, Set.mem_union,
      Set.mem_range, Function.comp_apply]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
  change Algebra.IsAlgebraic ((Algebra.adjoin (Algebra.adjoin ℚ (Set.range (Y ∘ Sum.inl)))
      (Set.range (Y ∘ Sum.inr))).restrictScalars ℚ) K
  rw [hres]
  exact w343028

private lemma w371487 {a n : ℕ} (Y : Fin a ⊕ Fin n → K) (ϑ : K)
    (hY : AlgebraicIndependent ℚ Y)
    (hgen : (gen fun o : Option _ => o.elim ϑ Y) = ⊤) : Nonempty (v827334 (gen (Y ∘ Sum.inl)) K) := by
  classical
  set t : K := if ϑ = 0 then 1 else ϑ with ht
  have w846707 : t ≠ 0 := by rw [ht]; split_ifs with h; exacts [one_ne_zero, h]
  refine ⟨⟨n + 1, Fin.cons 1 (Fin.cons t (Y ∘ Sum.inr)), rfl, ?_, ?_⟩⟩
  · intro b
    refine Fin.cases one_ne_zero (fun b => ?_) b
    refine Fin.cases ?_ (fun i => ?_) b
    · simpa using w846707
    · simpa using hY.ne_zero (Sum.inr i)
  · rw [eq_top_iff]
    intro w _
    have hw : w ∈ gen (fun o : Option _ => o.elim ϑ Y) := by rw [hgen]; trivial
    have hle : gen (fun o : Option _ => o.elim ϑ Y) ≤
        (IntermediateField.adjoin (gen (Y ∘ Sum.inl))
          (Set.range (Fin.cons 1 (Fin.cons t (Y ∘ Sum.inr)) : Fin (n + 2) → K))).restrictScalars
            ℚ := by
      apply IntermediateField.adjoin_le_iff.2
      rintro _ ⟨o, rfl⟩
      rcases o with _ | (i | i)
      · by_cases h : ϑ = 0
        · exact (IntermediateField.mem_restrictScalars _).2 (by simp only [h]; exact zero_mem _)
        · exact (IntermediateField.mem_restrictScalars _).2
            (IntermediateField.subset_adjoin _ _ ⟨Fin.succ 0, by simp [ht, h]⟩)
      · exact (IntermediateField.mem_restrictScalars _).2
          (w933288 (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩))
      · exact (IntermediateField.mem_restrictScalars _).2
          (IntermediateField.subset_adjoin _ _ ⟨i.succ.succ, by simp⟩)
    exact hle hw

private lemma w800391 {a N : ℕ} (y : Fin a → K) (z : Fin N → K)
    (w769612 : ∀ w : K, ∃ p q : K, p ∈ Algebra.adjoin (gen y) (Set.range z) ∧
      q ∈ Algebra.adjoin (gen y) (Set.range z) ∧ q ≠ 0 ∧ w = p / q) :
    gen (Sum.elim y z) = ⊤ := by
  have hy : gen y ≤ gen (Sum.elim y z) :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inl i, rfl⟩)
  have hsub : ∀ p ∈ Algebra.adjoin (gen y) (Set.range z), p ∈ gen (Sum.elim y z) := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin ℚ _ ⟨Sum.inr i, rfl⟩
    | algebraMap r => exact hy r.2
    | add x w _ _ hx hw => exact add_mem hx hw
    | mul x w _ _ hx hw => exact mul_mem hx hw
  rw [eq_top_iff]
  intro w _
  obtain ⟨p, q, hp, hq, -, rfl⟩ := w769612 w
  exact div_mem (hsub p hp) (hsub q hq)

omit [CharZero K] in
private lemma w663942 {k : Type} [Field k] [Algebra k K] (A : Subalgebra k K)
    (O : ValuationSubring K) (w287946 : ∀ x ∈ A, x ∈ O) {ι : Type} (s : Finset ι) (f c : ι → A)
    (h1 : ∑ i ∈ s, c i * f i = 1) : ∃ i ∈ s, ((f i : A) : K)⁻¹ ∈ O := by
  by_contra w713276
  push Not at w713276
  have hlt : ∀ i ∈ s, O.valuation ((c i : K) * (f i : K)) < 1 := by
    intro i hi
    have hf : O.valuation (f i : K) ≤ 1 := (O.valuation_le_one_iff _).2 (w287946 _ (f i).2)
    have hc : O.valuation (c i : K) ≤ 1 := (O.valuation_le_one_iff _).2 (w287946 _ (c i).2)
    have hf1 : O.valuation (f i : K) ≠ 1 := by
      intro w860464
      apply w713276 i hi
      rw [← O.valuation_le_one_iff, map_inv₀, w860464, inv_one]
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) (lt_of_le_of_ne hf hf1)
  have hsum := Valuation.map_sum_lt O.valuation one_ne_zero hlt
  have h1K : ∑ i ∈ s, (c i : K) * (f i : K) = 1 := by
    have := congrArg (fun x : A => (x : K)) h1
    simpa using this
  rw [h1K, map_one] at hsum
  exact lt_irrefl _ hsum

private lemma w826533 (w513829 : w463868)
    (hE : w884124) {a n : ℕ} (y : Fin a → K) (A : Subalgebra (gen y) K)
    (hA : w372872 n A) (w592256 : w502629 (gen y) K n) :
    ∃ (I : ℕ) (B : Fin I → w624375 y n), ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) →
      (∀ x ∈ A, x ∈ O) → ∃ i, ∀ l, (B i).x l ∈ O := by
  classical
  obtain ⟨s, hs⟩ := hA.1
  set z : Fin s.toList.length → K := fun i => s.toList.get i with w080598
  have hrange : Set.range z = ↑s := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_toList.1 (List.get_mem _ i)
    · intro hw
      obtain ⟨i, hi⟩ := List.get_of_mem (Finset.mem_toList.2 hw)
      exact ⟨i, hi⟩
  have w338755 : Algebra.adjoin (gen y) (Set.range z) = A := by rw [hrange, hs]
  have w737432 : ∀ i, z i ∈ A := fun i => w338755 ▸ Algebra.subset_adjoin ⟨i, rfl⟩
  set a' : Fin s.toList.length → A := fun i => ⟨z i, w737432 i⟩ with w178485
  have ha' : Algebra.adjoin (gen y) (Set.range a') = ⊤ := by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    exact w338755
  have htop : gen (Sum.elim y z) = ⊤ := w800391 y z (by rw [w338755]; exact hA.2.1)
  have hcoe : ∀ p : MvPolynomial (Fin s.toList.length) (gen y),
      ((aeval a' p : A) : K) = aeval z p :=
    fun p => MvPolynomial.comp_aeval_apply a' A.val p
  have hloc : ∀ m : {m : Ideal A // m.IsMaximal}, ∃ (f : A) (B : w624375 y n), f ∉ m.1 ∧
      ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, z i ∈ O) → (f : K)⁻¹ ∈ O →
        ∀ l, B.x l ∈ O := by
    rintro ⟨m, hm⟩
    obtain ⟨g, e, hg, hdm⟩ := w513829 (gen y) K n s.toList.length A a' ha' w592256 hA.2.1 m
      (hA.2.2.1 ⟨m, hm.isPrime⟩)
    have hg' : ∀ i, aeval z (g i) = 0 := fun i => by rw [← hcoe, hg i]; rfl
    have w579870 : aeval z (Matrix.of fun i j => pderiv (e j) (g i)).det ≠ 0 := by
      rw [← hcoe]
      intro h0
      apply hdm
      rw [show aeval a' (Matrix.of fun i j => pderiv (e j) (g i)).det = 0 from Subtype.ext h0]
      exact m.zero_mem
    obtain ⟨B, hB⟩ := hE K a n s.toList.length y z htop g e hg' w579870
    exact ⟨_, B, hdm, fun O hy hz hinv => hB O hy hz (by rw [← hcoe]; exact hinv)⟩
  choose f B hfm hB using hloc
  have w477261 : Ideal.span (Set.range f) = ⊤ := by
    by_contra w713276
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ w713276
    exact hfm ⟨m, hm⟩ (hle (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩))
  have h1 : (1 : A) ∈ Ideal.span (Set.range f) := by rw [w477261]; trivial
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h1
  refine ⟨c.support.card, fun t => B (c.support.equivFin.symm t), ?_⟩
  intro O w598112 w287946
  obtain ⟨i, hi, hinv⟩ := w663942 A O w287946 c.support f c (by
    rw [← hc, Finsupp.sum]; simp [smul_eq_mul])
  refine ⟨c.support.equivFin ⟨i, hi⟩, ?_⟩
  beta_reduce
  rw [Equiv.symm_apply_apply]
  exact hB i O w598112 (fun j => w287946 _ (w737432 j)) hinv

theorem w131169 : w670096 := by
  intro w513829 hE hC K _ _ a n Y ϑ hY w370961 hgen
  have w592256 := w048821 Y ϑ hY w370961 hgen
  obtain ⟨J, A, hA, hcov⟩ := hC (gen (Y ∘ Sum.inl)) K n w592256 (w371487 Y ϑ hY hgen)
  choose I B hB using fun j =>
    w826533 w513829 hE (Y ∘ Sum.inl) (A j) (hA j) w592256
  refine ⟨∑ j, I j, fun t => B (finSigmaFinEquiv.symm t).1 (finSigmaFinEquiv.symm t).2, ?_⟩
  intro O hO
  obtain ⟨j, hj⟩ := hcov O fun c => hO c c.2
  obtain ⟨i, hi⟩ := hB j O hO hj
  refine ⟨finSigmaFinEquiv ⟨j, i⟩, ?_⟩
  beta_reduce
  rw [Equiv.symm_apply_apply]
  exact hi

end w439130.V.w052580
