import P.M31453

noncomputable section
namespace w439130.v240138.w881490

variable {K : Type} [Field K]

def v054060 (U : Ultrafilter (ValuationSubring K)) : ValuationSubring K where
  carrier := {x | {W : ValuationSubring K | x ∈ W} ∈ U}
  zero_mem' := Filter.univ_mem' fun W => W.zero_mem
  one_mem' := Filter.univ_mem' fun W => W.one_mem
  add_mem' {x y} hx hy := Filter.mem_of_superset (Filter.inter_mem hx hy) fun W h => W.add_mem _ _ h.1 h.2
  mul_mem' {x y} hx hy := Filter.mem_of_superset (Filter.inter_mem hx hy) fun W h => W.mul_mem _ _ h.1 h.2
  neg_mem' {x} hx := Filter.mem_of_superset hx fun W h => W.neg_mem _ h
  mem_or_inv_mem' x := by
    rcases U.mem_or_compl_mem {W : ValuationSubring K | x ∈ W} with h | h
    · exact .inl h
    · exact .inr (Filter.mem_of_superset h fun W hW => (W.mem_or_inv_mem x).resolve_left hW)

theorem w698450 {U : Ultrafilter (ValuationSubring K)} {x : K} :
    x ∈ v054060 U ↔ {W : ValuationSubring K | x ∈ W} ∈ U := Iff.rfl

theorem v600148 (A : Set K) (s : ValuationSubring K → Finset K)
    (hs : ∀ W : ValuationSubring K, A ⊆ W → ↑(s W) ⊆ (W : Set K)) : ∃ T : Finset (ValuationSubring K),
    (∀ W ∈ T, A ⊆ W) ∧ ∀ W' : ValuationSubring K, A ⊆ W' → ∃ W ∈ T, ↑(s W) ⊆ (W' : Set K) := by
  by_contra c
  push Not at c
  obtain ⟨W₀, w783065, -⟩ := c ∅ (by simp)
  set X : Set (ValuationSubring K) := {W | A ⊆ W}
  set F : ValuationSubring K → Set (ValuationSubring K) := fun W => {W' | A ⊆ W' ∧ ¬ ↑(s W) ⊆ (W' : Set K)}
  have w083356 : (Filter.generate (F '' X)).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro t ht tfin
    obtain ⟨T, hT, fin, rfl⟩ := (Set.exists_subset_image_finite_and (p := (· = t))).1 ⟨t, ht, tfin, rfl⟩
    obtain ⟨W', h1, h2⟩ := c fin.toFinset (fun W h => hT (fin.mem_toFinset.1 h))
    exact ⟨W', Set.mem_sInter.2 fun _ ⟨W, hW, e⟩ => e ▸ ⟨h1, h2 W (fin.mem_toFinset.2 hW)⟩⟩
  set U := @Ultrafilter.of _ _ w083356
  have mF : ∀ W ∈ X, F W ∈ U := fun W h => Ultrafilter.of_le _ (Filter.mem_generate_of_mem ⟨W, h, rfl⟩)
  have hA : A ⊆ v054060 U := fun a ha => Filter.mem_of_superset (mF W₀ w783065) fun W h => h.1 ha
  have all : {W : ValuationSubring K | ↑(s (v054060 U)) ⊆ (W : Set K)} ∈ U := by
    have : {W : ValuationSubring K | ↑(s (v054060 U)) ⊆ (W : Set K)} =
        ⋂ x ∈ s (v054060 U), {W : ValuationSubring K | x ∈ W} := by ext W; simp [Set.subset_def]
    rw [this]
    exact (Filter.biInter_finset_mem _).2 fun x hx => hs _ hA hx
  have := Filter.inter_mem all (mF _ hA)
  exact U.empty_notMem (Filter.mem_of_superset this fun W h => h.2.2 h.1)

end w439130.v240138.w881490
