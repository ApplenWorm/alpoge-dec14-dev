module
public import P.M82179

@[expose] public section

namespace w439130.v447140.v804606

private theorem w445111 {k : ℕ} {ι : Type} [Finite ι] (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : w607184 {x | ∃ l, x - c l ∈ H l} := by
  let e := Finite.equivFin ι
  refine ⟨Nat.card ι, c ∘ e.symm, H ∘ e.symm, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨e l, by simpa using hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨e.symm l, hl⟩

private theorem w873592 {k : ℕ} : w607184 (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem w402951 {k : ℕ} (c : Fin k → ℤ) (H : AddSubgroup (Fin k → ℤ)) :
    w607184 {x | x - c ∈ H} :=
  ⟨1, fun _ => c, fun _ => H, by ext x; simp⟩

private theorem w023947 {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, w607184 (E i)) : w607184 (⋃ i, E i) := by
  choose m c H w214820 using hE
  have hU : ⋃ i, E i = {x | ∃ p : (Σ i, Fin (m i)), x - c p.1 p.2 ∈ H p.1 p.2} := by
    ext x
    simp only [Set.mem_iUnion, w214820, Set.mem_ofPred_eq, Sigma.exists]
  rw [hU]
  exact w445111 (fun p : (Σ i, Fin (m i)) => c p.1 p.2)
    (fun p : (Σ i, Fin (m i)) => H p.1 p.2)

private theorem w475494 {k : ℕ} {ι : Type} (c : ι → Fin k → ℤ)
    (H : ι → AddSubgroup (Fin k → ℤ)) : w607184 {x | ∀ i, x - c i ∈ H i} := by
  by_cases h : ∃ x₀, ∀ i, x₀ - c i ∈ H i
  · obtain ⟨x₀, hx₀⟩ := h
    have hC : {x | ∀ i, x - c i ∈ H i} = {x | x - x₀ ∈ ⨅ i, H i} := by
      ext x
      simp only [Set.mem_ofPred_eq, AddSubgroup.mem_iInf]
      refine forall_congr' fun i => ?_
      have hx : x - c i = (x - x₀) + (x₀ - c i) := by abel
      rw [hx]
      exact add_mem_cancel_right (hx₀ i)
    rw [hC]
    exact w402951 x₀ _
  · have hC : {x | ∀ i, x - c i ∈ H i} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨x, hx⟩
    rw [hC]
    exact w873592

private theorem w139798 {k : ℕ} {ι : Type} [Finite ι] (E : ι → Set (Fin k → ℤ))
    (hE : ∀ i, w607184 (E i)) : w607184 (⋂ i, E i) := by
  choose m c H w214820 using hE
  have hI : ⋂ i, E i = ⋃ f : (∀ i, Fin (m i)), {x | ∀ i, x - c i (f i) ∈ H i (f i)} := by
    ext x
    simp only [Set.mem_iInter, w214820, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact Classical.skolem
  rw [hI]
  exact w023947 _ fun f => w475494 _ _

private def w186150 {G : Type} [CommGroup G] {k m : ℕ} (γ : Fin m → Fin k → G) :
    AddSubgroup (Fin k → ℤ) where
  carrier := {n | ∀ l, ∏ i, γ l i ^ n i = 1}
  zero_mem' := by
    intro l
    simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro l
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ha l, hb l, mul_one]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    intro l
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, ha l, inv_one]

private theorem w367763 {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (n : Fin k → ℤ) :
    n ∈ w186150 γ ↔ ∀ l, ∏ i, γ l i ^ n i = 1 :=
  Iff.rfl

private theorem w869551 {G : Type} [CommGroup G] {k m : ℕ}
    (γ : Fin m → Fin k → G) (c : Fin m → G) :
    w607184 {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} := by
  by_cases h : ∃ n₀ : Fin k → ℤ, ∀ l, ∏ i, γ l i ^ n₀ i = c l
  · obtain ⟨n₀, hn₀⟩ := h
    have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} =
        {n | n - n₀ ∈ w186150 γ} := by
      ext n
      simp only [Set.mem_ofPred_eq, w367763]
      refine forall_congr' fun l => ?_
      simp only [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hn₀ l,
        mul_inv_eq_one]
    rw [hC]
    exact w402951 n₀ _
  · have hC : {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hn => h ⟨n, hn⟩
    rw [hC]
    exact w873592

theorem w656880 : w621736 := by
  unfold w621736
  refine ⟨?_, ?_, ?_⟩
  · intro G _ k m γ c
    exact w869551 γ c
  · intro k ι _ E hE
    exact w023947 E hE
  · intro k ι _ E hE
    exact w139798 E hE

end w439130.v447140.v804606
