module

public import P.M64343

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w575358
variable {ι : Type*} [DecidableEq ι]

def v056680 (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem v056680.v333875 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : v056680 g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.image f).bddBelow
  simpa [Finset.filter_true_of_mem fun i hi => hc (Finset.mem_image_of_mem f hi)] using h c

theorem v056680.v354434 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : v056680 g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    v056680 g f (insert a P) (Function.update m a (g (insert a P) - g P)) := by
  intro c
  by_cases hc : c ≤ f a
  · rw [Finset.filter_true_of_mem fun i hi =>
      (Finset.mem_insert.1 hi).elim (· ▸ hc) fun hi => hc.trans (least i hi),
      Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, h.v333875]
    ring
  · simp only [Finset.filter_insert, hc, ↓reduceIte]
    rw [h c, Finset.sum_update_of_notMem fun hi => ha (Finset.mem_filter.1 hi).1]

theorem w417485 {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) :
    ∃ m, v056680 g f P m := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | w713276
    · exact ⟨0, fun c => by simp [h0]⟩
    obtain ⟨a, ha, w159613⟩ := P.exists_min_image f w713276
    obtain ⟨m, hm⟩ := ih (P.erase a) (Finset.erase_ssubset ha)
    have hw := hm.v354434 (Finset.notMem_erase a P) fun i hi => w159613 i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    exact ⟨_, hw⟩

private theorem w536236 [PartialOrder ι] {f : ι → ℝ} (hf : StrictMono f)
    {P D : Finset ι} (hD : IsUpperSet (D : Set ι)) (w758293 : D ⊆ P) {a : ι}
    (w159613 : ∀ i ∈ P, f a ≤ f i) : IsUpperSet ((D.erase a : Finset ι) : Set ι) := by
  intro x y hxy hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hD hxy hx.2⟩
  rintro rfl
  exact lt_irrefl _ ((hf (lt_of_le_of_ne hxy hx.1)).trans_le (w159613 x (w758293 hx.2)))

theorem w768999 [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, v056680 g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | w713276
    · refine ⟨0, fun c => by simp [h0], fun D hD _ => ?_⟩
      simp [Finset.subset_empty.1 hD, h0]
    obtain ⟨a, ha, w159613⟩ := P.exists_min_image f w713276
    have hPa := w536236 hf hP subset_rfl w159613
    obtain ⟨m, hm, hle⟩ := ih (P.erase a) (Finset.erase_ssubset ha) hPa
    have hw := hm.v354434 (Finset.notMem_erase a P) fun i hi => w159613 i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    refine ⟨_, hw, fun D w758293 hD => ?_⟩
    by_cases w200276 : a ∈ D
    · have key := sup D (P.erase a) hD hPa
      rw [Finset.union_erase_of_mem w200276, Finset.union_eq_right.2 w758293, Finset.inter_erase,
        Finset.inter_eq_left.2 w758293] at key
      have h1 := hle (D.erase a) (Finset.erase_subset_erase a w758293)
        (w536236 hf hD w758293 w159613)
      rw [← Finset.add_sum_erase D _ w200276, Function.update_self,
        Finset.sum_update_of_notMem (Finset.notMem_erase a D)]
      linarith
    · rw [Finset.sum_update_of_notMem w200276]
      exact hle D (Finset.subset_erase.2 ⟨w758293, w200276⟩) hD

variable [Fintype ι]

def w398375 (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem w818556 (m f : ι → ℝ) :
    w398375 (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * v036057 (f i) a := by
  funext a
  by_cases h : a ≤ 0 <;>
    simp [w398375, v036057, h, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite]

omit [DecidableEq ι] in
theorem w876314 (m f : ι → ℝ) : Integrable (w398375 (fun D => ∑ i ∈ D, m i) f) := by
  rw [w818556]
  exact integrable_finsetSum _ fun i _ => (w350915 (f i)).const_mul (m i)

omit [DecidableEq ι] in
theorem w398092 (m f : ι → ℝ) :
    ∫ a, w398375 (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  simp only [w818556]
  rw [integral_finsetSum _ fun i _ => (w350915 (f i)).const_mul (m i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, w314542]

omit [DecidableEq ι] in
theorem v056680.w971705 {g : Finset ι → ℝ} {f m : ι → ℝ} (h : v056680 g f Finset.univ m) :
    w398375 g f = w398375 (fun D => ∑ i ∈ D, m i) f := by
  funext a
  simp only [w398375, h a, h.v333875]

theorem w776897 {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (w398375 g f) := by
  obtain ⟨m, hm⟩ := w417485 h0 f Finset.univ
  rw [hm.w971705]
  exact w876314 m f

private theorem w998379 [PartialOrder ι] {g : Finset ι → ℝ} {f F m : ι → ℝ} (hf : Monotone f)
    (hw : v056680 g F Finset.univ m)
    (hle : ∀ D ⊆ Finset.univ, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) (a : ℝ) :
    w398375 g f a ≤ w398375 (fun D => ∑ i ∈ D, m i) f a := by
  have := hle (Finset.univ.filter fun i => a ≤ f i) (Finset.subset_univ _)
    fun x y hxy hx => by simp_all; exact hx.trans (hf hxy)
  simp only [w398375, hw.v333875]
  split_ifs <;> linarith

theorem w159592 [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f')
    (strict : StrictMono fun i => f i + f' i) :
    (∫ a, w398375 g f a) + ∫ a, w398375 g f' a ≤ ∫ a, w398375 g (fun i => f i + f' i) a := by
  obtain ⟨m, hw, hle⟩ := w768999 h0 sup strict Finset.univ (by simp [isUpperSet_univ])
  have w674330 := integral_mono (w776897 h0 f) (w876314 m f) (w998379 hf hw hle)
  have w399631 := integral_mono (w776897 h0 f') (w876314 m f') (w998379 hf' hw hle)
  rw [w398092] at w674330 w399631
  rw [hw.w971705, w398092]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end w357961.w560912.w575358
