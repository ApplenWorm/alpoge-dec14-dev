module
public import P.M21756
public import P.M32868

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

theorem w502087 {M : ℕ} (hM : 0 < M) : w703035 g M := by
  intro ι F hF hK
  set K := IntermediateField.adjoin ℚ {w794249 M}
  have w387345 : ∀ (k : K) (x : w034115 g), k • x = (k : ℂ) • x := fun _ _ => rfl
  have w819663 : ∀ i, w395818 (w528260 M) M (F i) := fun i =>
    w980476 hM (w666302 g M (hF i))
  have hcoeff : ∀ i d m, w852991 M d m (F i) ∈ K := fun i d m => (w819663 i).w266385 hM d m
  rw [linearIndependent_iff'] at hK ⊢
  intro s c hc
  let b := Module.Free.chooseBasis K ℂ
  have key : ∀ j, ∀ i ∈ s, b.repr (c i) j = 0 := by
    intro j
    apply hK s (fun i => b.repr (c i) j)
    simp only [w387345]
    have w125360 : w395818 ⊤ M (∑ i ∈ s, ((b.repr (c i) j : K) : ℂ) • F i) := by
      refine Finset.sum_induction _ (w395818 ⊤ M) (fun _ _ => w395818.add) ?_ ?_
      · simpa using w995490 (g := g) (L := ⊤) M (Subfield.zero_mem _)
      · intro i _
        exact ((w819663 i).mono le_top).smul (Subfield.mem_top _)
    refine w125360.w315538 hM fun d m => ?_
    have h0 := congrArg (w852991 M d m) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
    let a : ι → K := fun i => ⟨w852991 M d m (F i), hcoeff i d m⟩
    have h1 : ∑ i ∈ s, a i • c i = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    have h2 := congrArg (fun z => b.repr z j) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    have h3 : ∑ i ∈ s, (a i : ℂ) * ((b.repr (c i) j : K) : ℂ) = 0 := by
      have := congrArg (fun z : K => (z : ℂ)) h2
      push_cast at this
      exact this
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  intro i hi
  exact (b.repr.map_eq_zero_iff).1 (Finsupp.ext fun j => key j i hi)

end w439130.w611278
