import P.M05259
import P.M28784

namespace w439130.w705092.Cone
open v746865 w439130.V.w052580
open w772194 (w685947)

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem w218751 {κ : Type} {g : κ → K} {f : K} (h : w685947 k g f) (c : K) :
    w685947 k (fun j => g j / c) (f / c) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  refine ⟨j, ?_⟩
  simp only [div_eq_inv_mul, map_mul]
  exact IsOrderedMonoid.mul_le_mul_right _ _ hj _

private theorem w531060 {κ : Type} [Finite κ] [Nonempty κ] {m : ℕ} {g : κ → K}
    {v : Fin m → K} (w573381 : ∀ i, w685947 k g (v i)) {f : K}
    (hf : f ∈ Submodule.span k (Set.range v)) : w685947 k g f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (g j)
  refine ⟨j, Valuation.map_sum_le _ fun i _ => ?_⟩
  obtain ⟨j', hj'⟩ := w573381 i O hO
  rw [Algebra.smul_def, map_mul]
  have hc : O.valuation (algebraMap k K (c i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  calc O.valuation (algebraMap k K (c i)) * O.valuation (v i) ≤ O.valuation (v i) :=
        mul_le_of_le_one_left' hc
    _ ≤ O.valuation (g j') := hj'
    _ ≤ O.valuation (g j) := hj j'

private theorem w359308 {m l : ℕ} (w : Fin m → K) (ζ : Fin l → K)
    (hζ : ∀ i, ζ i ∈ Submodule.span k (Set.range w)) (t : K) :
    w546738 k (Fin.append ζ w) t = w546738 k w t := by
  unfold w546738
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hζ j)
      simp only [Fin.append_left, SetLike.mem_coe, ← hc, Finset.sum_div, smul_div_assoc]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) i)) _
    · simp only [Fin.append_right, SetLike.mem_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) j)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨Fin.natAdd l i, by simp⟩

private theorem w187924 (A : Subalgebra k K) (s : K) : A ≤ v108557 A s :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private theorem w389097 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ v108557 A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private theorem w495742 {A : Subalgebra k K} {s t : K} (ht : t ∈ A) (w846707 : t ≠ 0) :
    v108557 A s ≤ v108557 A (s * t) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | hx)
  · have hinv : s⁻¹ = t * (s * t)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ w846707, mul_one]
    rw [SetLike.mem_coe, hinv]
    exact Subalgebra.mul_mem _ (w187924 A _ ht) (w389097 A _)
  · exact w187924 A _ hx

private theorem w548140 {A : Subalgebra k K} {s t : K} (hs : s ∈ A) (ht : t ∈ A) (hs0 : s ≠ 0)
    (w846707 : t ≠ 0) : v108557 (v108557 A s) t = v108557 A (s * t) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [mul_comm]
      exact w495742 hs hs0 (w389097 A t)
    · exact w495742 ht w846707 hx
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe, mul_inv]
      exact Subalgebra.mul_mem _ (w187924 _ _ (w389097 A s)) (w389097 _ t)
    · exact w187924 _ _ (w187924 A s hx)

private theorem w008656 {A : Subalgebra k K} (q : PrimeSpectrum A) {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 := fun h =>
  ht (by rw [show t = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private theorem w876536 {A : Subalgebra k K} (q : PrimeSpectrum A) {ι : Type}
    [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ w730142 A q) :
    ∃ t : A, t ∉ q.asIdeal ∧ ∀ i, f i ∈ v108557 A t := by
  classical
  choose s hs w827350 using hf
  have w728137 : ∏ i, s i ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hs i hi
  refine ⟨∏ i, s i, w728137, fun i => ?_⟩
  have hA : ((∏ j, s j : A) : K) * f i ∈ A := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), MulMemClass.coe_mul,
      mul_comm ((s i : A) : K), mul_assoc]
    exact Subalgebra.mul_mem _ (Subtype.mem _) (w827350 i)
  have w713276 := w008656 q w728137
  have hfi : f i = ((∏ j, s j : A) : K) * f i * ((∏ j, s j : A) : K)⁻¹ := by
    field_simp
  rw [hfi]
  exact Subalgebra.mul_mem _ (w187924 A _ hA) (w389097 A _)

private theorem v056680.w260623.mono {P : v056680 K} {S T : Set K} (hST : S ⊆ T) {n : ℕ}
    {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len} (h : P.w260623 S z a l) :
    P.w260623 T z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i => ⟨(h1 i).1, fun j => hST ((h1 i).2 j)⟩, h2.imp (fun h => hST h) (fun h => hST h),
    hST h3, hST h4⟩

private theorem v056680.w260623.v625111 {A : Subalgebra k K} (q : PrimeSpectrum A)
    {P : v056680 K} {n : ℕ} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len}
    (h : P.w260623 (w730142 A q) z a l) : ∃ t : A, t ∉ q.asIdeal ∧ P.w260623 (v108557 A t) z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨v, w573381, w651042⟩ : ∃ v, (v = P.w 4 (l 4) ∨ v = (P.w 4 (l 4))⁻¹) ∧ v ∈ w730142 A q := by
    rcases h2 with h2 | h2
    · exact ⟨_, Or.inl rfl, h2⟩
    · exact ⟨_, Or.inr rfl, h2⟩
  obtain ⟨t, ht, hmem⟩ := w876536 q
    (Sum.elim (fun p : Fin 5 × Fin P.len => P.w p.1 p.2 / P.w p.1 (l p.1))
      ![v, P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i, (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2))])
    (by
      rintro (⟨i, j⟩ | m)
      · exact (h1 i).2 j
      · fin_cases m
        · exact w651042
        · exact h3
        · exact h4)
  refine ⟨t, ht, fun i => ⟨(h1 i).1, fun j => hmem (Sum.inl (i, j))⟩, ?_, hmem (Sum.inr 1),
    hmem (Sum.inr 2)⟩
  rcases w573381 with rfl | rfl
  · exact Or.inl (hmem (Sum.inr 0))
  · exact Or.inr (hmem (Sum.inr 0))

end

theorem w598536 : w734670 := by
  intro h hloc k K _ _ _ _ n P hY hn hP hdom
  obtain ⟨Y, w833111⟩ := hloc k K n P hY hn hP hdom
  obtain ⟨M, N, w, s, hw0, htop, w452917, hch⟩ := h.w978141 k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len),
      w449565 (![0, 1] : Fin (0 + 2) → K) R z 0 ∧ P.w260623 R z a l) fun b q hq => by
      obtain ⟨w387345, hlocal⟩ := w833111 b
      obtain ⟨z, a, l, hz, w604799⟩ := hlocal q hq
      obtain ⟨u, hu, hzu⟩ := h.w946033 k K n (0 + 2) ![0, 1] (Y.w667821 b) q z 0
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      obtain ⟨t, ht, hft⟩ := w604799.v625111 q
      have hu0 := w008656 q hu
      have w846707 := w008656 q ht
      have hut : ((u * t : Y.w667821 b) : K) = u * t := rfl
      refine ⟨u * t, fun hmul => (q.isPrime.mem_or_mem hmul).elim hu ht, z, a, l, ⟨?_, ?_⟩, ?_⟩
      · exact (h.away k K (Y.w667821 b) _ (u * t).2 (hut ▸ mul_ne_zero hu0 w846707)).2.1 w387345
      · rw [hut, ← w548140 u.2 t.2 hu0 w846707]
        exact (h.away k K (v108557 (Y.w667821 b) u) t (w187924 _ _ t.2) w846707).2.2 n (0 + 2) ![0, 1] z 0 hzu
      · rw [hut, mul_comm]
        exact hft.mono fun x hx => w495742 u.2 hu0 hx
  obtain ⟨ζ, w408051, w396909, w674020, w611045⟩ := h.w265628 k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h.w107538 k K n).1 _ w674020
  choose z a l hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := w452917 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have w175387 : ∀ i, w685947 k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using w611045 j
  have w221939 : ∀ i, w685947 k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine w531060 w452917 ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using w408051 j
    · rw [Fin.append_right]
      exact Submodule.subset_span (Set.mem_range_self (f := w) j)
  have hr : ∀ b, w546738 k (fun i => Fin.append ζ w i / ζ 0)
      (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) = w546738 k w (w (s b)) := by
    intro b
    rw [← w359308 w ζ w408051 (w (s b))]
    unfold w546738
    congr 2
    funext i
    simp only [Fin.append_right, div_div_div_cancel_right₀ w396909]
  refine ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := fun _ => 0
    D := D
    one := by simp only [Fin.append_left]; exact div_self w396909
    basis := by simpa only [Fin.append_left] using w674020
    dual := fun i j => by simpa only [Fin.append_left] using hD i j
    ne := fun b => div_ne_zero (by simpa only [Fin.append_right] using (hch b).1) w396909
    top := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h1 : w i / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) i, by simp⟩
      have h2 : 1 / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) 0, by simp [hw0]⟩
      have h3 := IntermediateField.div_mem _ h1 h2
      rwa [div_div_div_cancel_right₀ w396909, div_one] at h3
    dom := fun i => ⟨by
        convert w218751 (w175387 i) (ζ 0) using 1
        funext j
        simp,
      by
        convert w218751 (w221939 i) (ζ 0) using 1
        funext j
        simp⟩
    w667821 := fun b => by
      obtain ⟨hc, -⟩ := hza b
      rw [hr b]
      exact hc }, a, l, fun b => ?_⟩
  change P.w260623 (w546738 k (fun i => Fin.append ζ w i / ζ 0)
    (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) : Set K) (z b) (a b) (l b)
  rw [hr b]
  exact (hza b).2

end w439130.w705092.Cone
