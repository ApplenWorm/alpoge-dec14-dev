import P.M83913

noncomputable section

open scoped LaurentSeries
open Classical Polynomial

namespace w439130.w705092.w541206.v476208.w438592.w715122.w371107
open w439130.w705092.w541206

variable {K : Type} [Field K]

def w034968 (A : Subalgebra K K⸨X⸩) : Set ℕ := {k | ∃ f ∈ A, f.order = -(k : ℤ)}

def w022234 (A : Subalgebra K K⸨X⸩) (j : ℕ) (e : K⸨X⸩) : Prop :=
  e ∈ A ∧ (∀ n < -(j : ℤ), e.coeff n = 0) ∧ e.coeff (-(j : ℤ)) = 1 ∧
    ∀ i ∈ w034968 A, i ≠ j → e.coeff (-(i : ℤ)) = 0

theorem w511546 {x : K⸨X⸩} {m : ℤ} (w800715 : ∀ n < m, x.coeff n = 0)
    (hm : x.coeff m ≠ 0) : x.order = m := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hm rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  push Not at h
  exact (mt HahnSeries.coeff_order_eq_zero.mp hx) (w800715 _ h)

theorem w435148 (A : Subalgebra K K⸨X⸩) : 0 ∈ w034968 A := by
  exact ⟨1, A.one_mem, by simp⟩

theorem w019565 {A : Subalgebra K K⸨X⸩} {k : ℕ}
    (hk : k ∈ w034968 A) : ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := by
  obtain ⟨f, hf, hfo⟩ := hk
  by_cases h0 : f = 0
  · subst h0
    have w532320 : (k : ℤ) = 0 := by simpa using hfo.symm
    exact ⟨1, A.one_mem, one_ne_zero, by simp [w532320]⟩
  · exact ⟨f, hf, h0, hfo⟩

theorem w960466 {A : Subalgebra K K⸨X⸩} {i j : ℕ} (hi : i ∈ w034968 A)
    (hj : j ∈ w034968 A) : i + j ∈ w034968 A := by
  obtain ⟨f, hf, w029106, hfo⟩ := w019565 hi
  obtain ⟨h, hh, w767044, w094721⟩ := w019565 hj
  refine ⟨f * h, A.mul_mem hf hh, ?_⟩
  rw [HahnSeries.order_mul w029106 w767044, hfo, w094721]
  push_cast
  ring

theorem w986741 {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {z : K⸨X⸩} (hz : z ∈ A) (N : ℕ) (w800715 : ∀ n < -(N : ℤ), z.coeff n = 0)
    (hmid : ∀ i ≤ N, i ∈ w034968 A → z.coeff (-(i : ℤ)) = 0) : z = 0 := by
  by_contra h0
  have w472461 := hA z hz
  have w713276 : z.coeff z.order ≠ 0 := (mt HahnSeries.coeff_order_eq_zero.mp h0)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z.order = -(k : ℤ) := ⟨(-z.order).toNat, by omega⟩
  have w844260 : k ≤ N := by
    by_contra hlt
    exact w713276 (w800715 _ (by omega))
  exact w713276 (by rw [hk]; exact hmid k w844260 ⟨z, hz, hk⟩)

theorem w735013 (A : Subalgebra K K⸨X⸩) (j : ℕ) (hj : j ∈ w034968 A) :
    ∃ e, w022234 A j e := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  choose! E hE using ih
  obtain ⟨h, w147219, w767044, w094721⟩ := w019565 hj
  have hc : h.coeff (-(j : ℤ)) ≠ 0 := by rw [← w094721]; exact (mt HahnSeries.coeff_order_eq_zero.mp w767044)
  set c := h.coeff (-(j : ℤ))
  have w849906 : ∀ n < -(j : ℤ), h.coeff n = 0 := fun n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (w094721 ▸ hn)
  set T := (Finset.range j).filter (· ∈ w034968 A)
  have hT : ∀ i ∈ T, i < j ∧ i ∈ w034968 A := fun i hi => by
    simp only [T, Finset.mem_filter, Finset.mem_range] at hi
    exact hi
  set e := c⁻¹ • h - ∑ i ∈ T, (c⁻¹ * h.coeff (-(i : ℤ))) • E i
  have hcoeff : ∀ n, e.coeff n = c⁻¹ * h.coeff n - ∑ i ∈ T, c⁻¹ * h.coeff (-(i : ℤ)) * (E i).coeff n := by
    intro n
    simp [e, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  have w800715 : ∀ n < -(j : ℤ), e.coeff n = 0 := by
    intro n hn
    rw [hcoeff, w849906 n hn, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(hE i (hT i hi).1 (hT i hi).2).2.1 n (by have := (hT i hi).1; omega), mul_zero]
  refine ⟨e, ?_, w800715, ?_, ?_⟩
  · refine A.sub_mem (w806388 A _ w147219) (A.sum_mem fun i hi => ?_)
    exact w806388 A _ (hE i (hT i hi).1 (hT i hi).2).1
  · rw [hcoeff, inv_mul_cancel₀ hc]
    rw [Finset.sum_eq_zero fun i hi => by
      rw [(hE i (hT i hi).1 (hT i hi).2).2.2.2 j hj (by have := (hT i hi).1; omega), mul_zero]]
    simp
  · intro i' hi' w713276
    rcases lt_or_gt_of_ne w713276 with hlt | hgt
    · have w473983 : i' ∈ T := by simp [T, hlt, hi']
      rw [hcoeff, Finset.sum_eq_single i']
      · rw [(hE i' hlt hi').2.2.1]; ring
      · intro b hb hb'
        rw [(hE b (hT b hb).1 (hT  b hb).2).2.2.2 i' hi' (Ne.symm hb'), mul_zero]
      · intro h; exact absurd w473983 h
    · exact w800715 _ (by omega)

theorem w943106 {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {E : ℕ → K⸨X⸩} (hE : ∀ j ∈ w034968 A, w022234 A j (E j)) {v : K⸨X⸩} (w573381 : v ∈ A)
    (N : ℕ) (w800715 : ∀ n < -(N : ℤ), v.coeff n = 0) :
    v = ∑ j ∈ (Finset.range (N + 1)).filter (· ∈ w034968 A), v.coeff (-(j : ℤ)) • E j := by
  set F := (Finset.range (N + 1)).filter (· ∈ w034968 A)
  have hF : ∀ j ∈ F, j ≤ N ∧ j ∈ w034968 A := fun j hj => by
    simp only [F, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨by omega, hj.2⟩
  have hcoeff : ∀ n, (v - ∑ j ∈ F, v.coeff (-(j : ℤ)) • E j).coeff n =
      v.coeff n - ∑ j ∈ F, v.coeff (-(j : ℤ)) * (E j).coeff n := by
    intro n
    simp [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
  refine (sub_eq_zero.mp (w986741 hA ?_ N ?_ ?_))
  · exact A.sub_mem w573381 (A.sum_mem fun j hj => w806388 A _ (hE j (hF j hj).2).1)
  · intro n hn
    rw [hcoeff, w800715 n hn, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [(hE j (hF j hj).2).2.1 n (by have := (hF j hj).1; omega), mul_zero]
  · intro i hi w050955
    have w966920 : i ∈ F := by simp [F, w050955]; omega
    rw [hcoeff, Finset.sum_eq_single i]
    · rw [(hE i w050955).2.2.1]; ring
    · intro b hb hb'
      rw [(hE b (hF b hb).2).2.2.2 i w050955 (Ne.symm hb'), mul_zero]
    · intro h; exact absurd w966920 h

theorem w282778 {A : Subalgebra K K⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {v : K⸨X⸩} (w573381 : v ∈ A) : ∃ N : ℕ, ∀ n < -(N : ℤ), v.coeff n = 0 := by
  refine ⟨(-v.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  have := hA v w573381
  omega

theorem w323188 {A : Subalgebra K K⸨X⸩} {g : ℕ}
    (w473837 : {k : ℕ | k ∉ w034968 A}.encard = g) {k : ℕ} (hk : 2 * g ≤ k) :
    k ∈ w034968 A := by
  by_contra w976842
  let φ : ℕ → ℕ := fun i => if i ∈ w034968 A then k - i else i
  have hmaps : ∀ i ∈ Finset.range (g + 1), φ i ∈ {k : ℕ | k ∉ w034968 A} := by
    intro i hi
    simp only [Finset.mem_range] at hi
    by_cases h : i ∈ w034968 A
    · have hφ : φ i = k - i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      intro hki
      apply w976842
      have := w960466 h            hki
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · have hφ : φ i = i := by simp [φ, h]
      rw [Set.mem_ofPred_eq, hφ]
      exact h
  have hinj : Set.InjOn φ ↑(Finset.range (g + 1)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_cases h1 : i ∈ w034968 A <;> by_cases h2 : j ∈ w034968 A <;>
      simp only [φ, h1, h2, ↓reduceIte] at hij
    · omega
    · have : i = j := by omega
      subst this
      exact absurd h1 h2
    · have : i = j := by omega
      subst this
      exact absurd h2 h1
    · exact hij
  have hcard : ((Finset.range (g + 1)).image φ).card = g + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub : (↑((Finset.range (g + 1)).image φ) : Set ℕ) ⊆ {k : ℕ | k ∉ w034968 A} := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hmaps i hi
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, hcard, w473837] at this
  norm_cast at this
  omega

theorem w973904 {A : Subalgebra K K⸨X⸩} {g : ℕ} (hA : ∀ f ∈ A, f.order ≤ 0)
    (w473837 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g) :
    ∃ C : w569116 K g, C.v225906 ∧ C.v307400 ∧ C.ring = A := by
  have w181343 : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} = {k : ℕ | k ∉ w034968 A} := by
    ext k
    simp [w034968]
  rw [w181343] at w473837
  have w619423 : ∀ k, 2 * g ≤ k → k ∈ w034968 A := fun k hk =>
    w323188 w473837 hk
  choose! E hE using w735013 A
  let S : Finset ℕ := (Finset.range (2 * g)).filter (· ∉ w034968 A)
  have hS : ∀ j, j ∈ S ↔ j ∉ w034968 A := by
    intro j
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra h'
      exact h (w619423 j (by omega))
  have w420634 : (↑S : Set ℕ) = {k : ℕ | k ∉ w034968 A} := by
    ext j
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, hS]
  let C : w569116 K g := ⟨S, fun j => if j ∈ w034968 A then E j else 0⟩
  have hfA : ∀ j, C.f j ∈ A := by
    intro j
    simp only [C]
    split_ifs with h
    exacts [(hE j h).1, A.zero_mem]
  have w076856 : E 0 = 1 := by
    have h0 := hE 0 (w435148 A)
    refine sub_eq_zero.mp (w986741 hA (sub_mem h0.1 A.one_mem) 0 ?_ ?_)
    · intro n hn
      have w143865 : n ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, h0.2.1 n hn, HahnSeries.coeff_one]
      simp [w143865]
    · intro i hi _
      have : i = 0 := by omega
      subst this
      rw [HahnSeries.coeff_sub, h0.2.2.1, HahnSeries.coeff_one]
      simp
  have w477261 : ∀ v ∈ A, v ∈ Submodule.span K (Set.range C.f) := by
    intro v w573381
    obtain ⟨N, hN⟩ := w282778 hA w573381
    rw [w943106 hA hE w573381 N hN]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
    have : j ∈ w034968 A := (Finset.mem_filter.mp hj).2
    simp [C, this]
  have w633072 : C.ring = A := by
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hfA j)
    · intro v w573381
      refine Submodule.span_induction (p := fun x _ => x ∈ C.ring) (fun x hx => ?_) ?_
        (fun x y _ _ hx hy => C.ring.add_mem hx hy)
        (fun c x _ hx => w806388 C.ring c hx) (w477261 v w573381)
      · exact Algebra.subset_adjoin hx
      · exact C.ring.zero_mem
  refine ⟨C, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, w633072⟩
  · have := w473837
    rw [← w420634, Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  · intro i hi
    rw [hS] at hi
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact absurd (w435148 A) hi
      · exact h
    · by_contra h
      exact hi (w619423 i (by omega))
  · show (if 0 ∈ w034968 A then E 0 else 0) = 1
    simp only [w435148 A, ↓reduceIte, w076856]
  · intro j hj
    rw [hS] at hj
    show (if j ∈ w034968 A then E j else 0) = 0
    simp only [hj, ↓reduceIte]
  · intro j hj i hi
    rw [hS, not_not] at hj hi
    show (if j ∈ w034968 A then E j else 0).coeff _ = _
    simp only [hj, ↓reduceIte]
    split_ifs with hij
    · subst hij
      exact (hE i hj).2.2.1
    · exact (hE j hj).2.2.2 i hi hij
  · intro i j
    exact w477261 _ (A.mul_mem (hfA i) (hfA j))
  · intro j w hw
    show (if j ∈ w034968 A then E j else 0).coeff (w - j) = 0
    split_ifs with h
    · exact (hE j h).2.1 _ (by omega)
    · simp

end w439130.w705092.w541206.v476208.w438592.w715122.w371107
