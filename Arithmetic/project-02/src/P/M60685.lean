module
public import P.M34135

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}

variable {ι : Type} {x : L} {y : ι → L}

theorem w919151 (hx : Transcendental w091031 (R.v711957 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent w091031⟮R.v711957 x⟯ fun j => R.v711957 (y j)) :
    R.w808210 fun q : ℕ × ι => x ^ q.1 * y q.2 := by
  have hxo := w133870 (R := R) hx
  refine ⟨fun q => mul_mem (hxo.mem q.1) (hy q.2), ?_⟩
  have hg : LinearIndependent w091031 fun i : ℕ => AdjoinSimple.gen w091031 (R.v711957 x) ^ i := by
    refine LinearIndependent.of_comp (w091031⟮R.v711957 x⟯.val.toLinearMap) ?_
    convert hxo.linearIndependent using 1
    ext i
    simp [w953031]
  convert linearIndependent_smul hg hli using 1
  ext q
  simp [w307955 (hxo.mem q.1) (hy q.2), w953031, Algebra.smul_def]

private theorem w621980 (s : Finset ι) (c : ι → k[X]) {N : ℕ} (hN : ∀ j ∈ s, (c j).natDegree < N) :
    ∑ j ∈ s, aeval x (c j) * y j = ∑ q ∈ Finset.range N ×ˢ s, (c q.2).coeff q.1 • (x ^ q.1 * y q.2) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [aeval_eq_sum_range' (hN j hj), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _

private theorem w947087 (s : Finset ι) (c : ι → k[X]) :
    ∀ j ∈ s, (c j).natDegree < s.sup (fun j => (c j).natDegree) + 1 :=
  fun _ hj => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) hj)

private theorem w842841 (hx : Transcendental w091031 (R.v711957 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent w091031⟮R.v711957 x⟯ fun j => R.v711957 (y j)) (s : Finset ι) (c : ι → k[X]) {j : ι}
    (hj : j ∈ s) (i : ℕ) :
    R.v055553 (algebraMap k L ((c j).coeff i)) ≤ R.v055553 (∑ j ∈ s, aeval x (c j) * y j) := by
  have hN := w947087 s c
  by_cases hi : i < s.sup (fun j => (c j).natDegree) + 1
  · rw [w621980 s c hN]
    exact (w919151 hx hy hli).w842702 _ (fun q => (c q.2).coeff q.1) (i := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hj⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((hN j hj).trans_le (not_lt.mp hi)), map_zero, map_zero]
    exact zero_le

private theorem w915080 (hx : Transcendental w091031 (R.v711957 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent w091031⟮R.v711957 x⟯ fun j => R.v711957 (y j)) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k[X]) :
    ∃ j ∈ s, ∃ i, R.v055553 (∑ j ∈ s, aeval x (c j) * y j) = R.v055553 (algebraMap k L ((c j).coeff i)) := by
  rw [w621980 s c (w947087 s c)]
  obtain ⟨q, hq, e⟩ := (w919151 hx hy hli).w637495
    ((Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)).product hs) (fun q => (c q.2).coeff q.1)
  exact ⟨q.2, (Finset.mem_product.mp hq).2, q.1, e⟩

private theorem w361114 (hx : Transcendental w091031 (R.v711957 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent w091031⟮R.v711957 x⟯ fun j => R.v711957 (y j)) {s : Finset ι} {c : ι → k[X]}
    (h : ∑ j ∈ s, aeval x (c j) * y j = 0) {j : ι} (hj : j ∈ s) : c j = 0 := by
  ext i
  have := w842841 hx hy hli s c hj i
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
  rw [coeff_zero]
  exact FaithfulSMul.algebraMap_injective k L (by rw [this, map_zero])

private theorem w887086 {g : L} (hg : g ∈ k⟮x⟯) :
    ∃ r q : k[X], aeval x q ≠ 0 ∧ g * aeval x q = aeval x r := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff (F := k) g).mp hg
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨r, q, hq, div_mul_cancel₀ _ hq⟩

theorem w023193 (hx : Transcendental w091031 (R.v711957 x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent w091031⟮R.v711957 x⟯ fun j => R.v711957 (y j)) : LinearIndependent k⟮x⟯ y := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg j hj => ?_
  choose r q hq hrq using fun l => w887086 (x := x) (g l).2
  have hQ : ∏ l ∈ s, aeval x (q l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hq l
  have key : ∀ l ∈ s, (g l : L) * ∏ m ∈ s, aeval x (q m) = aeval x (r l * ∏ m ∈ s.erase l, q m) := by
    intro l hl
    rw [← Finset.mul_prod_erase s _ hl, ← mul_assoc, hrq l, map_mul, map_prod]
  have hg' : ∑ l ∈ s, (g l : L) * y l = 0 := by simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
  have hsum : ∑ l ∈ s, aeval x (r l * ∏ m ∈ s.erase l, q m) * y l = 0 := by
    calc _ = ∑ l ∈ s, ((g l : L) * ∏ m ∈ s, aeval x (q m)) * y l :=
          Finset.sum_congr rfl fun l hl => by rw [← key l hl]
      _ = (∏ m ∈ s, aeval x (q m)) * ∑ l ∈ s, (g l : L) * y l := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [hg', mul_zero]
  have h0 : (g j : L) * ∏ m ∈ s, aeval x (q m) = 0 := by
    rw [key j hj, w361114 hx hy hli hsum hj, map_zero]
  exact_mod_cast (mul_eq_zero.mp h0).resolve_right hQ

theorem w059433 [w523590 k L] (hx : Transcendental w091031 (R.v711957 x)) :
    finrank w091031⟮R.v711957 x⟯ w084172 ≤ finrank k⟮x⟯ L := by
  have := w275895 (w133170 (R := R) hx)
  let b := Basis.ofVectorSpace w091031⟮R.v711957 x⟯ w084172
  choose y hy hyr using fun j => w337694 (R := R) (b j)
  have hli : LinearIndependent w091031⟮R.v711957 x⟯ fun j => R.v711957 (y j) := by
    simpa only [hyr] using b.linearIndependent
  have hind := w023193 hx hy hli
  have := hind.finite
  cases nonempty_fintype (Basis.ofVectorSpaceIndex w091031⟮R.v711957 x⟯ w084172)
  rw [finrank_eq_card_basis b]
  exact hind.fintype_card_le_finrank

theorem w012146.w988291 (h : R.w012146 x y) : R.w808210 fun q : ℕ × ι => x ^ q.1 * y q.2 :=
  w919151 h.w712338.transcendental h.mem h.linearIndependent

theorem w012146.w023193 (h : R.w012146 x y) : LinearIndependent k⟮x⟯ y :=
  v760493.w023193 h.w712338.transcendental h.mem h.linearIndependent

theorem w012146.v327114 [w523590 k L] (h : R.w012146 x y) : Finite ι := by
  have := w275895 (w133170 (R := R) h.w712338.transcendental)
  exact h.w023193.finite

theorem w012146.v547014 [Fintype ι] (h : R.w012146 x y) : Fintype.card ι = finrank k⟮x⟯ L := by
  rw [← h.w712338.finrank_eq, finrank_eq_card_basis (Basis.mk h.linearIndependent h.span_eq_top.ge)]

theorem w012146.w455334 [w523590 k L] (h : R.w012146 x y) :
    Submodule.span k⟮x⟯ (Set.range y) = ⊤ := by
  have := w275895 (w133170 (R := R) h.w712338.transcendental)
  have := h.v327114
  cases nonempty_fintype ι
  exact h.w023193.span_eq_top_of_card_eq_finrank' h.v547014

theorem w012146.w842702 [Fintype ι] (h : R.w012146 x y) (c : ι → k[X]) (j : ι) (i : ℕ) :
    R.v055553 (algebraMap k L ((c j).coeff i)) ≤ R.v055553 (∑ j, aeval x (c j) * y j) :=
  w842841 h.w712338.transcendental h.mem h.linearIndependent Finset.univ c
    (Finset.mem_univ j) i

theorem w012146.w958280 [Fintype ι] [Nonempty ι] (h : R.w012146 x y) (c : ι → k[X]) :
    ∃ j i, R.v055553 (∑ j, aeval x (c j) * y j) = R.v055553 (algebraMap k L ((c j).coeff i)) := by
  obtain ⟨j, -, i, e⟩ := w915080 h.w712338.transcendental h.mem h.linearIndependent
    Finset.univ_nonempty c
  exact ⟨j, i, e⟩

theorem w042951 (hx : Transcendental w091031 (R.v711957 x)) (p : k[X]) :
    (∀ i, R.v055553 (algebraMap k L (p.coeff i)) ≤ R.v055553 (aeval x p)) ∧
      ∃ i, R.v055553 (aeval x p) = R.v055553 (algebraMap k L (p.coeff i)) := by
  have hy : ∀ _ : Unit, (1 : L) ∈ R.W := fun _ => R.W.one_mem
  have hli : LinearIndependent w091031⟮R.v711957 x⟯ fun _ : Unit => R.v711957 (1 : L) := by
    simp only [w434179]
    exact (linearIndependent_subsingleton_index_iff _).mpr fun _ => one_ne_zero
  have e : aeval x p = ∑ j : Unit, aeval x ((fun _ => p) j) * (fun _ => (1 : L)) j := by simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [e]
    exact w842841 (y := fun _ => (1 : L)) hx hy hli Finset.univ (fun _ => p) (Finset.mem_univ ()) i
  · obtain ⟨_, _, i, h⟩ := w915080 (y := fun _ => (1 : L)) hx hy hli Finset.univ_nonempty
      (fun _ => p)
    exact ⟨i, by rw [e]; exact h⟩

end v760493

end w439130.w250134
