module
public import P.M15303

@[expose] public section

noncomputable section
namespace w387988.w530595
open Polynomial IntermediateField Module w387988.w897473

namespace w172633

variable {K : Type} [Field K] [Algebra ℚ K]

def w618751 (x : K) (N : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → (x ∈ O → g ∈ O) ∧ (x ∉ O → g / x ^ N ∈ O)

omit [Algebra ℚ K] in
private lemma w212961 {O : ValuationSubring K} {x : K} (hx : x ∉ O) : x⁻¹ ∈ O :=
  (O.mem_or_inv_mem x).resolve_left hx

omit [Algebra ℚ K] in
private lemma w905767 {O : ValuationSubring K} {x : K} (hx : x ∉ O) : x ≠ 0 :=
  fun h => hx (h ▸ O.zero_mem)

lemma w618751.mono {x g : K} {N M : ℕ} (h : w618751 x N g) (hNM : N ≤ M) : w618751 x M g := by
  intro O hO
  refine ⟨(h O hO).1, fun hx => ?_⟩
  have hx0 := w905767 hx
  have : g / x ^ M = g / x ^ N * x⁻¹ ^ (M - N) := by
    rw [inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_cancel' hNM]
  rw [this]
  exact mul_mem ((h O hO).2 hx) (pow_mem (w212961 hx) _)

lemma w618751.mul {x g h : K} {N M : ℕ} (hg : w618751 x N g) (hh : w618751 x M h) :
    w618751 x (N + M) (g * h) := by
  intro O hO
  refine ⟨fun hx => mul_mem ((hg O hO).1 hx) ((hh O hO).1 hx), fun hx => ?_⟩
  rw [pow_add, mul_div_mul_comm]
  exact mul_mem ((hg O hO).2 hx) ((hh O hO).2 hx)

lemma w618751.pow {x g : K} {N : ℕ} (hg : w618751 x N g) (j : ℕ) : w618751 x (N * j) (g ^ j) := by
  induction j with
  | zero => intro O _; simp [O.one_mem]
  | succ j ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hg

lemma w049564 (x : K) : w618751 x 1 x := by
  intro O _
  refine ⟨id, fun hx => ?_⟩
  rw [pow_one, div_self (w905767 hx)]
  exact O.one_mem

lemma w723325 {x f : K} (hf : ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    f ∈ O ∨ (x ∉ O ∧ f / x ^ 3 ∈ O)) : w618751 x 3 f := by
  intro O hO
  rcases hf O hO with h | ⟨hx, h⟩
  · refine ⟨fun _ => h, fun hx => ?_⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem h (pow_mem (w212961 hx) _)
  · exact ⟨fun h' => absurd h' hx, fun _ => h⟩

private lemma w713358 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {z : K} (hz : z ∈ O)
    (p : ℚ[X]) : aeval z p ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hO _) (pow_mem hz _)

omit [Algebra ℚ K] in
private lemma w619227 {O : ValuationSubring K} {p : K[X]} (hp : p.Monic) (hc : ∀ i, p.coeff i ∈ O) {z : K}
    (hz : p.eval z = 0) : z ∈ O := by
  have hl : p ∈ lifts (algebraMap O K) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  have : IsIntegral O z := ⟨q, hqm, by rw [eval₂_eq_eval_map, hq, hz]⟩
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact hw ▸ w.2

private lemma w914094 {x : K} (hx : x ≠ 0) {c : ℚ[X]} {n : ℕ} (hc : c.natDegree ≤ n) :
    aeval x c * x⁻¹ ^ n = aeval x⁻¹ (reflect n c) := by
  let := invertibleOfNonzero hx
  have h := eval₂_reflect_mul_pow (algebraMap ℚ K) x n c hc
  rw [invOf_eq_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

lemma w194449 {P : ℚ[X][X]} {x y : K} {n : ℕ} (hP : P.Monic) (hn : w027929 P n)
    (hy : P.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom y = 0) : w618751 x n y := by
  intro O hO
  set p : K[X] := P.map (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom with hp
  have w527694 : p.Monic := hP.map _
  have hpy : p.eval y = 0 := by rw [hp, eval_map]; exact hy
  have hcoeff : ∀ i, p.coeff i = aeval x (P.coeff i) := fun i => by simp [hp, coeff_map]
  refine ⟨fun hx => w619227 w527694 (fun i => hcoeff i ▸ w713358 hO hx _) hpy, fun hx => ?_⟩
  have hx0 := w905767 hx
  have hi := w212961 hx
  rw [div_eq_inv_mul, ← inv_pow]
  refine w619227 ((monic_scaleRoots_iff _).2 w527694) (fun i => ?_) (by rw [scaleRoots_eval_mul, hpy, mul_zero])
  rw [coeff_scaleRoots]
  rcases lt_or_ge i p.natDegree with h | h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    rw [hk, show i + k + 1 - i = k + 1 by omega, pow_succ', ← mul_assoc, hcoeff,
      w914094 hx0 (hn.2 i)]
    exact mul_mem (w713358 hO hi _) (pow_mem (pow_mem hi _) _)
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
    rcases h.lt_or_eq with h | h
    · rw [coeff_eq_zero_of_natDegree_lt h]; exact O.zero_mem
    · rw [← h, ← leadingCoeff, w527694.leadingCoeff]; exact O.one_mem


private lemma w992303 {A : Subalgebra ℚ K} {g : K}
    (h : ∀ O : ValuationSubring K, (∀ a ∈ A, a ∈ O) → g ∈ O) : IsIntegral A g := by
  by_contra hg
  have hg' : g ∉ (integralClosure A K).toSubring := hg
  obtain ⟨V, w410659, hgV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hg'
  exact hgV (h V fun a ha => w410659 (isIntegral_algebraMap (x := (⟨a, ha⟩ : A))))

private lemma w422541 {x g : K} {N : ℕ} (h : w618751 x N g) : IsIntegral (Algebra.adjoin ℚ {x}) g :=
  w992303 fun O hO => (h O fun c => hO _ (Subalgebra.algebraMap_mem _ c)).1
    (hO x (Algebra.subset_adjoin (Set.mem_singleton x)))

private lemma w518638 {x g : K} {N : ℕ} (h : w618751 x N g) :
    IsIntegral (Algebra.adjoin ℚ {x⁻¹}) (g / x ^ N) := by
  refine w992303 fun O hO => ?_
  have hc : ∀ c : ℚ, algebraMap ℚ K c ∈ O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
  have hi : x⁻¹ ∈ O := hO _ (Algebra.subset_adjoin (Set.mem_singleton _))
  by_cases hx : x ∈ O
  · rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ((h O hc).1 hx) (pow_mem hi _)
  · exact (h O hc).2 hx

private lemma w495036 {t : K} (ht : Transcendental ℚ t) {p q : ℚ[X]} {M e : ℕ}
    (h : aeval t p = t ^ M * aeval t⁻¹ q / t ^ e) : p.natDegree ≤ M := by
  have w846707 : t ≠ 0 := fun h0 => ht (h0 ▸ isAlgebraic_zero)
  let := invertibleOfNonzero (inv_ne_zero w846707)
  set r := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap ℚ K) t⁻¹ r q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have hr' : aeval t⁻¹ q * t ^ r = aeval t (reflect r q) := by
    rw [aeval_def, aeval_def, ← hr, mul_assoc, ← mul_pow, inv_mul_cancel₀ w846707, one_pow, mul_one]
  have key : aeval t (p * X ^ (e + r)) = aeval t (X ^ M * reflect r q) := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, h, ← hr', pow_add]
    field_simp
  have heq := (transcendental_iff_injective.1 ht) key
  by_cases hp0 : p = 0
  · simp [hp0]
  have h1 := natDegree_mul_X_pow (n := e + r) hp0
  have h2 : (X ^ M * reflect r q).natDegree ≤ M + r :=
    natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le M) (natDegree_reflect_le.trans (max_le le_rfl le_rfl)))
  rw [heq] at h1
  omega

private lemma w558450 {S : IntermediateField ℚ K} {z : K} (hz : z ∈ S) (p : ℚ[X]) : aeval z p ∈ S := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (S.algebraMap_mem _) (pow_mem hz _)

private lemma w201723 {t : K} {ι : Type} [Fintype ι] (ω : Basis ι ℚ⟮t⟯ K) {u w : ι → K} (hu : ∀ l, u l ∈ ℚ⟮t⟯)
    (hw : ∀ l, w l ∈ ℚ⟮t⟯) (h : ∑ l, u l * ω l = ∑ l, w l * ω l) (l : ι) : u l = w l := by
  have := Fintype.linearIndependent_iff.1 ω.linearIndependent (fun l => ⟨u l, hu l⟩ - ⟨w l, hw l⟩) (by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, AddSubgroupClass.coe_sub, sub_mul,
      Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h) l
  exact congrArg Subtype.val (sub_eq_zero.1 this)

private lemma v361618 (𝓑 : v354052 ℚ K)
    (h1 : ∀ f : K, IsIntegral (Algebra.adjoin ℚ {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → ℚ[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (h2 : ∀ f : K, IsIntegral (Algebra.adjoin ℚ {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → ℚ[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l))
    {M : ℕ} {g : K} (hg : w618751 𝓑.t M g) :
    g ∈ Submodule.span ℚ (Set.range fun p : Fin (𝓑.m + 1) × Fin (M + 1) => 𝓑.t ^ (p.2 : ℕ) * 𝓑.ω p.1) := by
  obtain ⟨c, hc⟩ := h1 g (w422541 hg)
  obtain ⟨c', hc'⟩ := h2 (g / 𝓑.t ^ M) (w518638 hg)
  have w846707 : 𝓑.t ≠ 0 := fun h0 => 𝓑.transcendental (h0 ▸ isAlgebraic_zero)
  have hmem : 𝓑.t ∈ ℚ⟮𝓑.t⟯ := mem_adjoin_simple_self ℚ 𝓑.t
  have hg' : g = ∑ l, (𝓑.t ^ M * aeval 𝓑.t⁻¹ (c' l) / 𝓑.t ^ 𝓑.d l) * 𝓑.ω l := by
    have : g = 𝓑.t ^ M * (g / 𝓑.t ^ M) := by field_simp
    rw [this, hc', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have w795580 : ∀ l, (c l).natDegree ≤ M := fun l => w495036 𝓑.transcendental
    (w201723 𝓑.ω (fun l => w558450 hmem _)
      (fun l => div_mem (mul_mem (pow_mem hmem _) (w558450 (inv_mem hmem) _)) (pow_mem hmem _))
      (hc.symm.trans hg') l)
  rw [hc]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (w795580 l)), Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, ⟨i, Finset.mem_range.1 hi⟩), rfl⟩)

private lemma w730717 {t : K} (ht : Transcendental ℚ t) :
    LinearIndependent ℚ fun i : ℕ => t ^ i := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h0 : aeval t (∑ j ∈ s, monomial j (g j)) = aeval t (0 : ℚ[X]) := by
    simpa [map_sum, aeval_monomial, Algebra.smul_def] using hg
  have := congrArg (coeff · i) ((transcendental_iff_injective.1 ht) h0)
  simpa [finsetSum_coeff, coeff_monomial, hi] using this

private lemma w546874 {P : ℚ[X][X]} {x y : K} (hM : w887255 P x y) (D : ℕ) :
    LinearIndependent ℚ fun p : Fin (D + 1) × Fin P.natDegree => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) := by
  have hfin : FiniteDimensional ℚ⟮x⟯ K := Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)
  have hint : IsIntegral ℚ⟮x⟯ y := IsIntegral.of_finite _ _
  have htop : ℚ⟮x⟯⟮y⟯ = ⊤ := by
    have h := adjoin_simple_adjoin_simple ℚ (E := K) (α := x) y
    rw [hM.adjoin_eq] at h
    exact eq_top_iff.2 fun z _ => (SetLike.ext_iff.1 h z).2 mem_top
  have w795580 : (minpoly ℚ⟮x⟯ y).natDegree = P.natDegree := by
    rw [← adjoin.finrank hint, htop, IntermediateField.finrank_top', hM.natDegree_eq]
  have hc : LinearIndependent ℚ⟮x⟯ fun j : Fin P.natDegree => y ^ (j : ℕ) :=
    (linearIndependent_pow y).comp (Fin.cast w795580.symm) (Fin.cast_injective _)
  have hx : LinearIndependent ℚ fun i : Fin (D + 1) => x ^ (i : ℕ) :=
    (w730717 hM.transcendental).comp _ Fin.val_injective
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hmem : ∀ j : Fin P.natDegree, (∑ i : Fin (D + 1), g (i, j) • x ^ (i : ℕ)) ∈ ℚ⟮x⟯ := fun j =>
    sum_mem fun i _ => by
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self ℚ x) _)
  have h1 := Fintype.linearIndependent_iff.1 hc (fun j => ⟨_, hmem j⟩) (by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    rw [← hg, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [Algebra.smul_def]; ring)
  exact Fintype.linearIndependent_iff.1 hx (fun i => g (i, p.2)) (congrArg Subtype.val (h1 p.2)) p.1


end w172633

open w172633 in
theorem w508307 (reduced : w861408) : w172633 := by
  intro K _ _ P x y f n hP hM hK hn hf
  obtain ⟨𝓑, rfl, h1, h2⟩ := reduced ℚ K hK _ hM.transcendental
  have hdn : P.natDegree ≤ n := hn.1
  have hcard : 𝓑.m + 1 = P.natDegree := by
    rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  set d := P.natDegree
  set D := (n + 2) ^ 3 with hD
  let v : (Fin (D + 1) × Fin d) ⊕ Fin (D + 1) → K :=
    Sum.elim (fun p => 𝓑.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) (fun i => 𝓑.t ^ (i : ℕ) * f)
  have hy := w194449 hP hn hM.root
  have hx := w049564 𝓑.t
  have w573381 : ∀ i, v i ∈ Submodule.span ℚ
      (Set.range fun p : Fin (𝓑.m + 1) × Fin (D + n * n + 3 + 1) => 𝓑.t ^ (p.2 : ℕ) * 𝓑.ω p.1) := by
    rintro (⟨i, j⟩ | i)
    · refine v361618 𝓑 h1 h2 (((hx.pow i).mul (hy.pow j)).mono ?_)
      have hj : n * (j : ℕ) ≤ n * n := Nat.mul_le_mul_left n ((Nat.le_of_lt j.2).trans hdn)
      have hi : (i : ℕ) ≤ D := Nat.le_of_lt_succ i.2
      linarith
    · exact v361618 𝓑 h1 h2 (((hx.pow i).mul (w723325 hf)).mono (by have := i.2; omega))
  have w578199 : ¬ LinearIndependent ℚ v := by
    intro hli
    have := FiniteDimensional.span_of_finite ℚ
      (Set.finite_range fun p : Fin (𝓑.m + 1) × Fin (D + n * n + 3 + 1) => 𝓑.t ^ (p.2 : ℕ) * 𝓑.ω p.1)
    have hle := (LinearIndependent.of_comp (Submodule.subtype _)
      (v := fun i => (⟨v i, w573381 i⟩ : Submodule.span ℚ _)) hli).fintype_card_le_finrank
    have hS := finrank_range_le_card (R := ℚ)
      fun p : Fin (𝓑.m + 1) × Fin (D + n * n + 3 + 1) => 𝓑.t ^ (p.2 : ℕ) * 𝓑.ω p.1
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hle hS
    have hS' : (𝓑.m + 1) * (D + n * n + 3 + 1) = d * (D + n * n + 3 + 1) := by rw [hcard]
    have w264725 : (D + 1) * d + (D + 1) ≤ d * (D + n * n + 3 + 1) := hle.trans (hS.trans hS'.le)
    have h3 : d * (n * n + 3) ≤ n * (n * n + 3) := Nat.mul_le_mul_right _ hdn
    have h4 : n * (n * n + 3) < D + 1 := by rw [hD]; nlinarith
    nlinarith [w264725, h3, h4]
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 w578199
  rw [Fintype.sum_sum_type] at hg
  simp only [v, Sum.elim_inl, Sum.elim_inr] at hg
  refine ⟨∑ p : Fin (D + 1) × Fin d, C (C (-g (.inl p)) * X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ),
    ∑ i : Fin (D + 1), C (g (.inr i)) * X ^ (i : ℕ), ⟨?_, fun k => ?_, fun hB => ?_, ?_, fun _ _ => trivial,
      fun _ => trivial⟩, ?_⟩
  · exact lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun p _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt p.2.2)) (Nat.sub_lt hM.natDegree_pos one_pos)
  · rw [finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ p.1.2)
    · simp
  · have hB' : ∑ i : Fin (D + 1), g (.inr i) • 𝓑.t ^ (i : ℕ) = 0 := by
      simpa [map_sum, Algebra.smul_def] using congrArg (aeval 𝓑.t) hB
    have hr := Fintype.linearIndependent_iff.1
      ((w730717 hM.transcendental).comp _ Fin.val_injective) _ hB'
    have hl := Fintype.linearIndependent_iff.1 (w546874 hM D) _ (by simpa [hr] using hg)
    rcases i₀ with p | i
    · exact hi₀ (hl p)
    · exact hi₀ (hr i)
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.2)
  · simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, aevalAeval_C, aevalAeval_Y, map_neg, Finset.sum_mul,
      neg_mul, Finset.sum_neg_distrib, Algebra.smul_def] at hg ⊢
    simp only [mul_assoc] at hg ⊢
    linear_combination hg

end w387988.w530595
