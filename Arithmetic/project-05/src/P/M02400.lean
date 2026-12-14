module
public import P.M01028

@[expose] public section

namespace w439130.w409989.w451509

namespace w294810

theorem w116088 (N g : ℕ) :
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ w653881 m = g}.ncard) =
      ((Finset.Icc 1 N).filter (fun m => Squarefree m ∧ w653881 m = g)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp [and_assoc]

theorem w805257 (hB : w784078) (A : ℝ) (G N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ w653881 m ≤ G, (w653881 m : ℝ) ^ A =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ w653881 m = g}.ncard : ℝ) := by
  set s := (Finset.Icc 1 N).filter (fun m => Squarefree m ∧ w653881 m ≤ G)
  have hmaps : ∀ m ∈ s, w653881 m ∈ Finset.Icc 1 G := by
    intro m hm
    obtain ⟨hm1, -, w078760⟩ : m ∈ Finset.Icc 1 N ∧ Squarefree m ∧ w653881 m ≤ G := by
      simpa [s] using hm
    exact Finset.mem_Icc.2 ⟨(hB m (Finset.mem_Icc.1 hm1).1).1, w078760⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  have w839725 : g ≤ G := (Finset.mem_Icc.1 hg).2
  rw [Finset.sum_congr rfl (g := fun _ => (g : ℝ) ^ A) (fun m hm => by
    rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul, mul_comm, w116088]
  congr 3
  ext m
  simp only [s, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨h1, h2, h4 ▸ w839725⟩, h4⟩

end w294810

open w294810 in
theorem w365210 : w294810 := by
  intro w214820 hB A G N
  rw [w214820, ← w805257 hB, ← add_div]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 N).filter (fun m => Squarefree m)) (fun m => w653881 m ≤ G)]
  simp only [Finset.filter_filter, not_le]

end w439130.w409989.w451509
