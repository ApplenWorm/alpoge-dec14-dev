module
public import P.M60333

@[expose] public section

noncomputable section
namespace w439130.V.w874488
open w351061 MvPolynomial

namespace w203079

variable (P : Pair)

theorem w142221 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    w806722 P b (p * p') = w806722 P b p * w806722 P b p' := map_mul _ _ _

theorem w578410 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) (e : ℕ) :
    w806722 P b (p ^ e) = w806722 P b p ^ e := map_pow _ _ _

theorem w274323 (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    w806722 P b (p + p') = w806722 P b p + w806722 P b p' := map_add _ _ _

theorem w113025 (b : Fin (P.M + 1)) (z : ℤ) : w806722 P b (C z) = z := by
  simp [w806722]

theorem w492101 (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : w806722 P b p ∈ P.w667821 b := by
  have h : w806722 P b p = aeval (fun i => P.x i / P.x b) (map (algebraMap ℤ ℚ) p) :=
    (aeval_map_algebraMap ℚ _ p).symm
  rw [h, Pair.w667821, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem w654537 (b : Fin (P.M + 1)) {y : P.K} (hy : y ∈ P.w667821 b) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, w806722 P b p = E * y := by
  let A : Subalgebra ℚ P.K :=
    { carrier := {y | ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, w806722 P b p = E * y}
      mul_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, p * p', ?_⟩
        rw [w142221, hp, hp']
        push_cast
        ring
      add_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, C (F : ℤ) * p + C (E : ℤ) * p', ?_⟩
        rw [w274323, w142221, w142221, w113025, w113025, hp, hp']
        push_cast
        ring
      algebraMap_mem' := fun r => by
        refine ⟨r.den, r.den_pos, C r.num, ?_⟩
        have hd : (r.den : P.K) ≠ 0 := by exact_mod_cast r.den_nz
        rw [w113025, eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd] }
  have hle : P.w667821 b ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_pos, X i, by simp [w806722]⟩)
  exact hle hy

theorem w159114 {ι : Type*} [Fintype ι] (β : ι → Fin (P.M + 1)) (y : ι → P.K)
    (hy : ∀ i, y i ∈ P.w667821 (β i)) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : ι → MvPolynomial (Fin (P.M + 1)) ℤ, ∀ i, w806722 P (β i) (p i) = E * y i := by
  classical
  choose E hE p hp using fun i => w654537 P (β i) (hy i)
  refine ⟨∏ i, E i, Finset.prod_pos fun i _ => hE i,
    fun i => C ((∏ j ∈ Finset.univ.erase i, E j : ℕ) : ℤ) * p i, fun i => ?_⟩
  rw [w142221, w113025, hp i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  push_cast
  ring

theorem w396534 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.w667821 b)) : P.w317210 b q 0 :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using (P.w667821 b).zero_mem⟩

theorem w807128 {ι : Type*} [Fintype ι] (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.w667821 b))
    (y : ι → P.K) (hy : ∀ i, P.w317210 b q (y i)) :
    ∃ s : P.w667821 b, s ∉ q.asIdeal ∧ ∀ i, (s : P.K) * y i ∈ P.w667821 b := by
  classical
  choose s hs hsy using hy
  refine ⟨∏ i, s i, ?_, fun i => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, -, hi⟩
    exact hs i hi
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Subalgebra.coe_mul, mul_assoc]
    exact (P.w667821 b).mul_mem (∏ j ∈ Finset.univ.erase i, s j).2 (hsy i)

theorem w704516 {A : Type*} [AddCommMonoid A] {T T' : ℕ} (h : T ≤ T') (F : ℕ → A)
    (hF : ∀ a, T ≤ a → F a = 0) : ∑ a : Fin T', F a = ∑ a : Fin T, F a := by
  rw [Fin.sum_univ_eq_sum_range F T', Fin.sum_univ_eq_sum_range F T]
  exact (Finset.sum_subset (Finset.range_mono h) fun a _ ha => hF a (by simpa using ha)).symm

theorem w391324 {m k N : ℕ} {f : Fin N → P.K} (hf : ∀ i, P.w248041 m k (f i)) (b : Fin (P.M + 1))
    (q : PrimeSpectrum (P.w667821 b)) :
    ∃ s : P.w667821 b, s ∉ q.asIdeal ∧ ∃ S : MvPolynomial (Fin (P.M + 1)) ℤ, w806722 P b S = s ∧
      ∃ (T : ℕ) (C : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ) (U : ℕ → Fin m → Fin P.n → P.K),
        (∀ T', T ≤ T' → ∀ i, w806722 P b S * (f i / P.x b ^ k) =
          ∑ a : Fin T', w806722 P b (C i a) * ∏ l, P.w965591 (U a l)) ∧
        ∀ a l i, U a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
          w806722 P b (S * P.g j ^ n) * U a l i = w806722 P b p ∧
          w806722 P b (S * P.g j ^ n) * (U a l i)⁻¹ = w806722 P b p' := by
  classical
  choose t c u hc hu heq using fun i => hf i b q
  have hu' : ∀ i a e i', u i a e i' ≠ 0 ∧ ∀ j, ∃ n : ℕ,
      P.w317210 b q (w806722 P b (P.g j) ^ n * u i a e i') ∧
      P.w317210 b q (w806722 P b (P.g j) ^ n * (u i a e i')⁻¹) := hu
  choose w713276 n hn₁ hn₂ using hu'
  let ι := Σ i, Fin (t i)
  let y : (Fin N × ι) ⊕ ((ι × Fin m × Fin P.n × Fin P.r) ⊕ (ι × Fin m × Fin P.n × Fin P.r)) → P.K :=
    Sum.elim (fun z => if z.2.1 = z.1 then c z.2.1 z.2.2 else 0)
      (Sum.elim (fun z => w806722 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          u z.1.1 z.1.2 z.2.1 z.2.2.1)
        (fun z => w806722 P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          (u z.1.1 z.1.2 z.2.1 z.2.2.1)⁻¹))
  have hy : ∀ z, P.w317210 b q (y z) := by
    rintro (⟨i, x⟩ | ⟨x, l, i', j⟩ | ⟨x, l, i', j⟩)
    · show P.w317210 b q (if x.1 = i then c x.1 x.2 else 0)
      split_ifs
      exacts [hc x.1 x.2, w396534 P b q]
    · exact hn₁ x.1 x.2 l i' j
    · exact hn₂ x.1 x.2 l i' j
  obtain ⟨s₀, hs₀, w712930⟩ := w807128 P b q y hy
  obtain ⟨E, hE, p, hp⟩ := w159114 P (fun _ => b)
    (fun o => Option.elim o (s₀ : P.K) fun z => (s₀ : P.K) * y z)
    (by rintro (_ | z); exacts [s₀.2, w712930 z])
  have hS : w806722 P b (p none) = (E : P.K) * s₀ := hp none
  have hpz : ∀ z, w806722 P b (p (some z)) = (E : P.K) * (s₀ * y z) := fun z => hp (some z)
  let e := Fintype.equivFin ι
  let w201609 : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ := fun i a =>
    if h : a < Fintype.card ι then p (some (Sum.inl (i, e.symm ⟨a, h⟩))) else 0
  let w916375 : ι → Fin m → Fin P.n → P.K := fun x => u x.1 x.2
  let w931262 : ℕ → Fin m → Fin P.n → P.K := fun a =>
    if h : a < Fintype.card ι then w916375 (e.symm ⟨a, h⟩) else fun _ _ => 1
  refine ⟨⟨_, w492101 P b (p none)⟩, ?_, p none, rfl, Fintype.card ι, w201609, w931262, ?_, ?_⟩
  · intro hmem
    have heq' : (⟨_, w492101 P b (p none)⟩ : P.w667821 b) = (E : P.w667821 b) * s₀ :=
      Subtype.ext (by show w806722 P b (p none) = _; rw [hS]; norm_cast)
    rw [heq'] at hmem
    rcases q.isPrime.mem_or_mem hmem with h | h
    · have w904687 : IsUnit (E : P.w667821 b) := by
        have h0 : IsUnit (E : ℚ) := (Nat.cast_ne_zero.2 hE.ne').isUnit
        simpa using h0.map (algebraMap ℚ (P.w667821 b))
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h w904687)
    · exact hs₀ h
  · intro T' hT' i
    have w579418 : ∀ a, Fintype.card ι ≤ a → w806722 P b (w201609 i a) * ∏ l, P.w965591 (w931262 a l) = 0 := by
      intro a ha
      simp [w201609, not_lt.2 ha, w806722]
    rw [w704516 hT' (fun a => w806722 P b (w201609 i a) * ∏ l, P.w965591 (w931262 a l)) w579418]
    calc w806722 P b (p none) * (f i / P.x b ^ k)
        = (E : P.K) * s₀ * ∑ a, c i a * ∏ l, P.w965591 (u i a l) := by rw [hS, ← heq i]
      _ = ∑ x : ι, (E : P.K) * s₀ * ((if x.1 = i then c x.1 x.2 else 0) * ∏ l, P.w965591 (u x.1 x.2 l)) := by
          rw [← Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_eq_single i (fun i' hi' => by simp [hi'])]
          simp
      _ = ∑ a : Fin (Fintype.card ι), w806722 P b (w201609 i a) * ∏ l, P.w965591 (w931262 a l) := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          have hlt : ((e x : Fin (Fintype.card ι)) : ℕ) < Fintype.card ι := (e x).2
          have hx : e.symm ⟨(e x : ℕ), hlt⟩ = x := by simp
          have hC : w201609 i (e x) = p (some (Sum.inl (i, x))) := by simp only [w201609, dif_pos hlt, hx]
          have hU : w931262 (e x) = w916375 x := by simp only [w931262, dif_pos hlt, hx]
          beta_reduce
          rw [hC, hU, hpz]
          simp only [y, w916375, Sum.elim_inl]
          ring
  · intro a l i'
    by_cases h : a < Fintype.card ι
    · have hU : w931262 a = w916375 (e.symm ⟨a, h⟩) := by simp only [w931262, dif_pos h]
      rw [hU]
      refine ⟨w713276 _ _ l i', fun j => ⟨n (e.symm ⟨a,    h⟩).1 (e.symm ⟨a, h⟩).2 l i' j,
        p (some (Sum.inr (Sum.inl (e.symm ⟨a, h⟩,          l, i', j)))),
        p (some (Sum.inr (Sum.inr (e.symm ⟨a, h⟩,          l, i', j)))), ?_, ?_⟩⟩
      · rw [hpz, w142221, w578410, hS]
        simp only [y, w916375, Sum.elim_inr, Sum.elim_inl]
        ring
      · rw [hpz, w142221, w578410, hS]
        simp only [y, w916375, Sum.elim_inr]
        ring
    · have hU : w931262 a = fun _ _ => 1 := by simp only [w931262, dif_neg h]
      rw [hU]
      exact ⟨one_ne_zero, fun j => ⟨0, p none   * P.g j ^ 0, p none * P.g j ^ 0, mul_one _,
        by rw [inv_one, mul_one]⟩⟩

end w203079

open w203079 in
theorem w770600 : w203079 := by
  classical
  intro P m k N f hf
  choose s hs S hS T C U w354342 hunit using fun b q => w391324 P hf b q
  have w313712 : ∀ b, ∃ c : PrimeSpectrum (P.w667821 b) →₀ P.w667821 b, (c.sum fun q a => a • s b q) = 1 := by
    intro b
    have htop : Ideal.span (Set.range (s b)) = ⊤ := by
      by_contra w713276
      obtain ⟨M', hM, hle⟩ := Ideal.exists_le_maximal _ w713276
      exact hs b ⟨M', hM.isPrime⟩ (hle (Ideal.subset_span (Set.mem_range_self _)))
    have h1 : (1 : P.w667821 b) ∈ Ideal.span (Set.range (s b)) := htop ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  choose c hc using w313712
  let ι := Σ b, (c b).support
  obtain ⟨E, hE, R, hR⟩ := w159114 P (fun x : ι => x.1)
    (fun x => (c x.1 x.2 : P.K)) (fun x => (c x.1 x.2).2)
  let e := Fintype.equivFin ι
  refine ⟨{ w497879 := Fintype.card ι
            w982453 := Finset.univ.sup fun x : ι => T x.1 x.2
            w667821 := fun t => (e.symm t).1
            s := fun t => S (e.symm t).1 (e.symm t).2
            r := fun t => R (e.symm t)
            den := E
            den_pos := hE
            partition := ?_
            c := fun t i a => C (e.symm t).1 (e.symm t).2 i a
            u := fun t a => U (e.symm t).1 (e.symm t).2 a
            expand := ?_
            unit := ?_ }⟩
  · intro b
    rw [Finset.sum_filter, Fintype.sum_equiv e.symm _
      (fun x : ι => if x.1 = b then w806722 P b (R x * S x.1 x.2) else 0) (fun _ => rfl),
      Fintype.sum_sigma, Fintype.sum_eq_single b (fun b' hb' => by simp [hb'])]
    simp only [if_true]
    have h1 : ∑ q ∈ (c b).support, (c b q : P.K) * s b q = 1 := by
      have := congrArg (fun z : P.w667821 b => (z : P.K)) (hc b)
      simpa [Finsupp.sum] using this
    calc ∑ q : (c b).support, w806722 P b (R ⟨b, q⟩ * S b q)
        = ∑ q : (c b).support, (E : P.K) * ((c b q : P.K) * s b q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have w574969 : w806722 P b (R ⟨b, q⟩) = E * (c b q : P.K) := hR ⟨b, q⟩
          rw [w142221, w574969, hS]
          ring
      _ = E := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (c b).support (fun q => (c b q : P.K) * s b q), h1, mul_one]
  · intro t i
    exact w354342 _ _ _ (Finset.le_sup (f := fun x : ι => T x.1 x.2) (Finset.mem_univ (e.symm t))) i
  · intro t a l i
    exact hunit _ _ a l i

end w439130.V.w874488
