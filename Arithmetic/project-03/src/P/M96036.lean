module
public import P.M77255
public import P.M22396
public import P.M62978

@[expose] public section

noncomputable section
namespace w387988.w233111
open NumberField Height Module w439130.V w439130.V.w618655

namespace w164386

theorem w334100 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : w015344 x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold w015344
  exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]

variable {F : Type} [Field F] [NumberField F]

theorem w735406 (w : FinitePlace F) : 0 ≤ w874488.w370835 w := Real.log_natCast_nonneg _

theorem w311876 (y : F) : {w : FinitePlace F | y ≠ 0 ∧ w y ≠ 1}.Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => hw.2

section w487288
variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def w992989 (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) : ℝ :=
  if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (I s)) ≠ 1 then w874488.w370835 w else 0

def w930613 (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
    (b : FinitePlace F → σ → σ ⊕ ν) : ℝ :=
  ∑ w : InfinitePlace F, w.mult * Real.log (w (w015344 x v (a w))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (w015344 x v (b w))) - w992989 z x (b w) w)

theorem w037072 (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) :
    w092658 z x v E ↔ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, w015344 x v (a w) ≠ 0) → (∀ w, w015344 x v (b w) ≠ 0) → w930613 z x v a b ≤ E := Iff.rfl

theorem w600810 (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) :
    0 ≤ w992989 z x I w := by
  unfold w992989
  split_ifs
  · exact w735406 w
  · exact le_rfl

theorem w224950 {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hz : ∀ j, z j ≠ 0 → w (z j) = 1) {s : σ} (hs : w (x (I s)) ≠ 1) : w992989 z x I w = w874488.w370835 w := by
  unfold w992989
  rw [if_pos ⟨hz, s, hs⟩]

theorem w875762 {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hx : ∀ s, w (x (I s)) = 1) : w992989 z x I w = 0 := by
  unfold w992989
  rw [if_neg fun h => h.2.elim fun s hs => hs (hx s)]

open Classical in
def w724905 (z : Z → F) (w : FinitePlace F) : ℝ := if ∀ j, z j ≠ 0 → w (z j) = 1 then 0 else w874488.w370835 w

theorem w013078 {z : Z → F} {w : FinitePlace F} (h : ∀ j, z j ≠ 0 → w (z j) = 1) : w724905 z w = 0 := by
  unfold w724905
  rw [if_pos h]

theorem w712458 {z : Z → F} {w : FinitePlace F} (h : ¬ ∀ j, z j ≠ 0 → w (z j) = 1) :
    w724905 z w = w874488.w370835 w := by
  unfold w724905
  rw [if_neg h]

theorem w110614 (z : Z → F) (w : FinitePlace F) : 0 ≤ w724905 z w := by
  unfold w724905
  split_ifs
  · exact le_rfl
  · exact w735406 w

end w487288

open Classical in
def w286768 {B ι : Type} (u : B → ι → F) (I : B) (w : FinitePlace F) : ℝ :=
  if ∃ i, w (u I i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

theorem w777518 {B ι : Type} (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    w449595 j u a b = ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) - w286768 u (b w) w) := rfl

theorem w028209 {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ∃ i, w (u I i) ≠ 1) :
    w286768 u I w = w874488.w370835 w := by
  unfold w286768
  rw [if_pos h]
  rfl

theorem w785531 {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ¬ ∃ i, w (u I i) ≠ 1) :
    w286768 u I w = 0 := by
  unfold w286768
  rw [if_neg h]

theorem w256570 {f : FinitePlace F → ℝ} (hf : Function.HasFiniteSupport f) (h0 : ∀ w, 0 ≤ f w)
    (s : Finset (FinitePlace F)) : ∑ w ∈ s, f w ≤ ∑ᶠ w, f w := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := s ∪ Set.Finite.toFinset hf)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w

theorem w974996 {Z : Type} [Fintype Z] (z : Z → F) (w : FinitePlace F) :
    w724905 z w ≤ ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) := by
  have h0 : ∀ j, 0 ≤ Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹) := fun j =>
    add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
  · rw [w013078 hg]
    exact Finset.sum_nonneg fun j _ => h0 j
  · rw [w712458 hg]
    push Not at hg
    obtain ⟨j, hj, hw⟩ := hg
    exact (w439130.w642147.Frame.w233111.w443222.w552892 w hj hw).trans
      (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))

theorem w371147 {Z : Type} [Fintype Z] (z : Z → F) (s : Finset (FinitePlace F)) :
    ∑ w ∈ s, w724905 z w ≤ 2 * ∑ j, logHeight₁ (z j) := by
  calc ∑ w ∈ s, w724905 z w ≤ ∑ w ∈ s, ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) :=
        Finset.sum_le_sum fun w _ => w974996 z w
    _ = ∑ j, (∑ w ∈ s, Real.posLog (w (z j)) + ∑ w ∈ s, Real.posLog (w (z j)⁻¹)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
    _ ≤ ∑ j, (logHeight₁ (z j) + logHeight₁ (z j)) := Finset.sum_le_sum fun j _ => add_le_add
        ((w256570 (w439130.w642147.Frame.w233111.w443222.w320837 (z j))
          (fun _ => Real.posLog_nonneg) s).trans (w439130.w642147.Frame.w233111.w443222.w295333 (z j)))
        ((w256570 (w439130.w642147.Frame.w233111.w443222.w320837 (z j)⁻¹)
          (fun _ => Real.posLog_nonneg) s).trans
            (w439130.w642147.Frame.w233111.w443222.w981883 (z j)))
    _ = 2 * ∑ j, logHeight₁ (z j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem w640098 {r : ℕ} {c : F} (hc : c ≠ 0) (s : Finset (FinitePlace F))
    (inf : Fin r → InfinitePlace F → ℝ) (w917866 : InfinitePlace F → ℝ) (fin : Fin r → FinitePlace F → ℝ)
    (w161629 w757149 : FinitePlace F → ℝ) (B : ℝ) (hinf : ∀ v, ∑ i, inf i v = w917866 v + v.mult * Real.log (v c))
    (hfin : ∀ w, ∑ i, fin i w ≤ w161629 w + Real.log (w c) + w757149 w)
    (hout : ∀ w ∉ s, (∀ i, fin i w = 0) ∧ w161629 w = 0 ∧ w c = 1) (w373821 : ∑ w ∈ s, w757149 w ≤ B) :
    ∑ i, (∑ v, inf i v + ∑ᶠ w, fin i w) ≤ ∑ v, w917866 v + ∑ᶠ w, w161629 w + B := by
  have hs : ∀ f : FinitePlace F → ℝ, (∀ w ∉ s, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ s, f w := fun f hf =>
    finsum_eq_sum_of_support_subset f fun w hw => by_contra fun h => hw (hf w h)
  have hpf := w439130.v262029.w487073.v631890.w315130 F c hc
  rw [hs (fun w => Real.log (w c)) fun w hw => by rw [(hout w hw).2.2, Real.log_one]] at hpf
  have h1 : ∑ i, ∑ᶠ w, fin i w = ∑ w ∈ s, ∑ i, fin i w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hs (fin i) fun w hw => (hout w hw).1 i
  have h2 : ∑ i, ∑ v, inf i v = ∑ v, w917866 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hinf v
  have h3 : ∑ w ∈ s, ∑ i, fin i w ≤ ∑ w ∈ s, (w161629 w + Real.log (w c) + w757149 w) :=
    Finset.sum_le_sum fun w _ => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  rw [Finset.sum_add_distrib, h1, h2, hs w161629 fun w hw => (hout w hw).2.1]
  linarith

section Product
variable {Z σ ν ι : Type} [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {r : ℕ} {z : Z → F} {U : Finset Z} {x : Fin r → σ ⊕ ν → F} {v : Fin r → σ → σ ⊕ ν → F} {X : ι → F}
  {V : U ⊕ Fin r × σ → ι → F} {Φ : (Fin r → σ → σ ⊕ ν) → U ⊕ Fin r × σ → ι}

theorem w231406 (hz : ∀ j ∈ U, z j ≠ 0)
    (w513829 : ∀ I, w015344 X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, w015344 (x i) (v i) (I i))
    {I : Fin r → σ → σ ⊕ ν} (hI : ∀ i, w015344 (x i) (v i) (I i) ≠ 0) : w015344 X V (Φ I) ≠ 0 := by
  rw [w513829]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hz j j.2))
    (Finset.prod_ne_zero_iff.2 fun i _ => hI i)

theorem w656669 (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2)) (I : Fin r → σ → σ ⊕ ν) (w : FinitePlace F) :
    w286768 (fun K s => X (K s)) (Φ I) w ≤ ∑ i, w992989 z (x i) (I i) w + w724905 z w := by
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => w600810 z (x i) (I i) w
  by_cases hk : ∃ k, w (X (Φ I k)) ≠ 1
  · rw [w028209 hk]
    by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
    · obtain ⟨k, hk⟩ := hk
      rcases k with j | q
      · rw [hX₁] at hk
        exact absurd (hg j (hz j j.2)) hk
      · rw [hX₂] at hk
        have h1 := w224950 (x := x q.1) hg hk
        have h2 : w992989 z (x q.1) (I q.1) w ≤ ∑ i, w992989 z (x i) (I i) w :=
          Finset.single_le_sum (fun i _ => w600810 z (x i) (I i) w) (Finset.mem_univ q.1)
        linarith [w110614 z w]
    · rw [w712458 hg]
      linarith
  · rw [w785531 hk]
    linarith [w110614 z w]

theorem w214326 (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2))
    (w513829 : ∀ I, w015344 X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, w015344 (x i) (v i) (I i))
    (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν)
    (ha : ∀ i w, w015344 (x i) (v i) (a i w) ≠ 0) (hb : ∀ i w, w015344 (x i) (v i) (b i w) ≠ 0) :
    ∑ i, w930613 z (x i) (v i) (a i) (b i) ≤ w449595 (w015344 X V) (fun K s => X (K s))
      (fun w => Φ fun i => a i w) (fun w => Φ fun i => b i w) + 2 * ∑ j, logHeight₁ (z j) := by
  obtain ⟨c, w215133⟩ : ∃ c : F, c = ∏ j : U, z j := ⟨_, rfl⟩
  have hc : c ≠ 0 := w215133 ▸ Finset.prod_ne_zero_iff.2 fun j _ => hz j j.2
  have hJ' : ∀ I, w015344 X V (Φ I) = c⁻¹ * ∏ i, w015344 (x i) (v i) (I i) := fun I => by
    rw [w513829, Finset.prod_inv_distrib, w215133]
  obtain ⟨s, hs⟩ : ∃ s : Finset (FinitePlace F), ∀ w ∉ s, w c = 1 ∧ (∀ j, z j ≠ 0 → w (z j) = 1) ∧
      (∀ i l, x i l ≠ 0 → w (x i l) = 1) ∧
        ∀ i I, w015344 (x i) (v i) I ≠ 0 → w (w015344 (x i) (v i) I) = 1 := by
    have hfin := ((w311876 c).union (Set.finite_iUnion fun j => w311876 (z j))).union
      ((Set.finite_iUnion fun p : Fin r × (σ ⊕ ν) => w311876 (x p.1 p.2)).union
        (Set.finite_iUnion fun p : Fin r × (σ → σ ⊕ ν) => w311876 (w015344 (x p.1) (v p.1) p.2)))
    refine ⟨hfin.toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
      not_and, not_not, Prod.forall] at hw
    exact ⟨hw.1.1 hc, hw.1.2, hw.2.1, hw.2.2⟩
  rw [w777518]
  unfold w930613
  refine w640098 hc s _ _ _ _ (w724905 z) _ ?_ ?_ ?_ (w371147 z s)
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (w015344 (x i) (v i) (a i w)) ≠ 0 := fun i => by simpa using ha i w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i), ← Finset.mul_sum]
    ring
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (w015344 (x i) (v i) (b i w)) ≠ 0 := fun i => by simpa using hb i w
    have w128125 := w656669 hz hX₁ hX₂ (fun i => b i w) w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i),
      Finset.sum_sub_distrib]
    linarith
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hs w hw
    have hx : ∀ i s, w (x i (b i w s)) = 1 := fun i s =>
      h3 i _ (w334100 (hb i w) s)
    refine ⟨fun i => ?_, ?_, h1⟩
    · rw [h4 i _ (hb i w), Real.log_one, w875762 (hx i), sub_zero]
    · rw [hJ', map_mul, map_inv₀, h1, map_prod, Finset.prod_eq_one fun i _ => h4 i _ (hb i w), inv_one, one_mul,
        Real.log_one, w785531, sub_zero]
      rintro ⟨k, hk⟩
      rcases k with j | q
      · rw [hX₁] at hk
        exact hk (h2 j (hz j j.2))
      · rw [hX₂] at hk
        exact hk (hx q.1 q.2)

end Product

theorem w554708 {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {r : ℕ}
    (hr : 0 < r) (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F) (E : Fin r → ℝ)
    (h : ∀ (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν),
      (∀ i w, w015344 (x i) (v i) (a i w) ≠ 0) → (∀ i w, w015344 (x i) (v i) (b i w) ≠ 0) →
        ∑ i, w930613 z (x i) (v i) (a i) (b i) ≤ ∑ i, E i) :
    ∃ i, w092658 z (x i) (v i) (E i) := by
  by_contra w713276
  have hi : ∀ i, ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, w015344 (x i) (v i) (a w) ≠ 0) ∧ (∀ w, w015344 (x i) (v i) (b w) ≠ 0) ∧
        E i < w930613 z (x i) (v i) a b := by
    intro i
    have hs : ¬ w092658 z (x i) (v i) (E i) := fun hs => w713276 ⟨i, hs⟩
    rw [w037072] at hs
    push Not at hs
    exact hs
  choose a b ha hb hlt using hi
  have hsum := h a b ha hb
  have hlt' : ∑ i, E i < ∑ i, w930613 z (x i) (v i) (a i) (b i) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ => hlt i
  linarith

end w164386

end w387988.w233111
