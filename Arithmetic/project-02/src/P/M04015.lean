import P.M31453

noncomputable section
namespace w439130.v240138
open scoped Classical

namespace w684730
variable {K : Type} [Field K]

theorem w868303 {κ : Type} (ρ : κ → K) (i j : κ) : ρ i / ρ j ∈ v449027 ρ j :=
  Subring.subset_closure (.inr ⟨i, rfl⟩)

theorem w604461 {κ : Type} {ρ : κ → K} {j : κ} {R : Subring K} :
    v449027 ρ j ≤ R ↔ (∀ q : ℚ, (q : K) ∈ R) ∧ ∀ i, ρ i / ρ j ∈ R := by
  simp [v449027, Subring.closure_le, Set.range_subset_iff]

theorem v586606 {ι : Type} [Fintype ι] (s : ι → Finset K) : ∃ (N : ℕ) (ρ : Fin N → K) (J : Finset (Fin N))
    (τ : Fin N → ι), (∀ i, ∃ j ∈ J, τ j = i) ∧ (∀ j, ρ j ≠ 0) ∧ (∀ j ∈ J, ↑(s (τ j)) ⊆ (v449027 ρ j : Set K)) ∧
    ∀ (W : ValuationSubring K) i, (∀ q : ℚ, (q : K) ∈ W) → ↑(s i) ⊆ (W : Set K) →
      ∃ j ∈ J, v449027 ρ j ≤ W.toSubring := by
  let v : ι → Finset K := fun i => (insert 1 (s i)).erase 0
  have v1 : ∀ i, (1 : K) ∈ v i := fun i => by simp [v]
  have v0 : ∀ i (a : v i), (a : K) ≠ 0 := fun i a => (Finset.mem_erase.1 a.2).1
  let e := Fintype.equivFin (ι × ∀ i, v i)
  let ρ : (∀ i, v i) → K := fun μ => ∏ i, (μ i : K)
  have w575353 : ∀ μ, ρ μ ≠ 0 := fun μ => Finset.prod_ne_zero_iff.2 fun i _ => v0 i _
  refine ⟨_, fun j => ρ (e.symm j).2, Finset.univ.filter fun j => ((e.symm j).2 (e.symm j).1 : K) = 1,
    fun j => (e.symm j).1, fun i => ⟨e (i, fun i => ⟨1, v1 i⟩), ?_, by simp⟩, fun j => w575353 _, fun j hj a ha => ?_,
    fun W i hq hs => ?_⟩
  · rw [Finset.mem_filter, e.symm_apply_apply]; exact ⟨Finset.mem_univ _, rfl⟩
  · obtain ⟨⟨i, μ⟩, rfl⟩ := e.surjective j
    rw [Finset.mem_filter, e.symm_apply_apply] at hj
    simp only [e.symm_apply_apply] at ha
    rcases eq_or_ne a 0 with rfl | a0
    · exact zero_mem _
    have w691979 : a ∈ v i := Finset.mem_erase.2 ⟨a0, Finset.mem_insert_of_mem ha⟩
    have := w868303 (fun j => ρ (e.symm j).2) (e (i, Function.update μ i ⟨a, w691979⟩)) (e (i, μ))
    simp only [e.symm_apply_apply] at this
    convert this using 1
    simp only [ρ]
    rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
    · simp [show (μ i : K) = 1 from hj.2]
    · intro b _ hb
      rw [Function.update_of_ne hb, div_self (v0 _ _)]
    · simp
  · have : ∀ i', ∃ b : v i', (i' = i → (b : K) = 1) ∧ ∀ a : v i', (a / b : K) ∈ W := fun i' => by
      by_cases h : i' = i
      · subst h
        refine ⟨⟨1, v1 _⟩, fun _ => rfl, fun a => ?_⟩
        rw [div_one]
        rcases Finset.mem_insert.1 (Finset.mem_erase.1 a.2).2 with h | h
        · rw [h]; exact one_mem _
        · exact hs h
      · obtain ⟨b, hb, hm⟩ := (v i').exists_max_image W.valuation ⟨1, v1 _⟩
        refine ⟨⟨b, hb⟩, fun c => absurd c h, fun a => (W.valuation_le_one_iff _).1 ?_⟩
        rw [map_div₀]
        exact div_le_one_of_le₀ (hm a a.2) zero_le
    choose μ h1 h2 using this
    refine ⟨e (i, μ), ?_, w604461.2 ⟨hq, fun j => ?_⟩⟩
    · rw [Finset.mem_filter, e.symm_apply_apply]; exact ⟨Finset.mem_univ _, h1 i rfl⟩
    · simp only [e.symm_apply_apply, ρ]
      rw [← Finset.prod_div_distrib]
      exact prod_mem fun i' _ => h2 i' _

theorem w552865 {W : ValuationSubring K} {x y : K} (hx : x ∈ W) {n n' : ℕ} (h : n ≤ n') (hy : x ^ n * y ∈ W) :
    x ^ n' * y ∈ W := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [pow_add, mul_assoc]
  exact mul_mem (pow_mem hx _) hy

theorem v625111 (W : ValuationSubring K) {x : K} (hx : x ∈ W) :
    ∃ W' : ValuationSubring K, W ≤ W' ∧ x⁻¹ ∈ W' ∧ ∀ y ∈ W', ∃ n : ℕ, x ^ n * y ∈ W := by
  let R : Subring K :=
    { carrier := {y | ∃ n : ℕ, x ^ n * y ∈ W}
      mul_mem' := fun ⟨n, h⟩ ⟨n', h'⟩ => ⟨n + n', by rw [pow_add, mul_mul_mul_comm]; exact mul_mem h h'⟩
      one_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨n, h⟩ ⟨n', h'⟩ => ⟨n + n', by
        rw [mul_add]; exact add_mem (w552865 hx (by omega) h) (w552865 hx (by omega) h')⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := fun ⟨n, h⟩ => ⟨n, by rw [mul_neg]; exact neg_mem h⟩ }
  have h : W.toSubring ≤ R := fun y hy => ⟨0, by simpa using hy⟩
  refine ⟨W.ofLE R h, h, ⟨1, ?_⟩, fun y hy => hy⟩
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · simp [x0]

theorem v259879 (w512847 : w364395) {ι : Type} [Fintype ι] (s : ι → Finset K) (g : ι → ι → Finset K)
    (h : ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → (∃ i, ↑(s i) ⊆ (W : Set K)) ∧ ∀ i i',
      ↑(s i) ⊆ (W : Set K) → ↑(s i') ⊆ (W : Set K) → ∀ a ∈ g i i', a ∈ W) :
    ∃ (κ : Type) (_ : Fintype κ) (r : κ → K) (τ : κ → ι), Function.Surjective τ ∧ (∀ j, r j ≠ 0) ∧
      ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j, ↑(s (τ j)) ⊆ (W : Set K) ∧ ∀ j', r j' / r j ∈ W ∧
        ∀ a ∈ g (τ j) (τ j'), r j' / r j * a ∈ W := by
  obtain ⟨N, ρ, J, τ, h1, h2, h3, h4⟩ := v586606 s
  have key : ∀ W : ValuationSubring K, ∃ (n : ℕ) (t : Finset K), Set.range (Rat.cast : ℚ → K) ⊆ W →
      ↑t ⊆ (W : Set K) ∧ ∃ j : J, s (τ j) ⊆ t ∧ ∀ j' : J, ρ j' / ρ j ∈ t ∧
        ∀ a ∈ g (τ j) (τ j'), (ρ j' / ρ j) ^ n * a ∈ t := fun W => by
    by_cases hq : Set.range (Rat.cast : ℚ → K) ⊆ W
    swap
    · exact ⟨0, ∅, fun c => absurd c hq⟩
    have hq' := Set.range_subset_iff.1 hq
    obtain ⟨i, hi⟩ := (h W hq').1
    obtain ⟨j, hj, hW⟩ := h4 W i hq' hi
    have hx : ∀ j', ρ j' / ρ j ∈ W := (w604461.1 hW).2
    have : ∀ (j' : J) (a : g (τ j) (τ j')), ∃ n : ℕ, (ρ j' / ρ j) ^ n * a ∈ W := fun j' a => by
      obtain ⟨W', a1, a2, a3⟩ := v625111 W (hx j')
      have q : ∀ q : ℚ, (q : K) ∈ W' := fun q => a1 (hq' q)
      have : v449027 ρ j' ≤ W'.toSubring := w604461.2 ⟨q, fun i => by
        have := mul_mem (a1 (hx i)) a2
        rwa [inv_div, div_mul_div_cancel₀ (h2 j)] at this⟩
      exact a3 _ ((h W' q).2 _ _ (fun y hy => a1 (hW (h3 j hj hy))) (fun y hy => this (h3 j' j'.2 hy)) a a.2)
    choose n hn using this
    obtain ⟨M, hM⟩ := (Set.finite_range fun p : Σ j' : J, g (τ j) (τ j') => n p.1 p.2).bddAbove
    refine ⟨M, s (τ j) ∪ Finset.univ.biUnion fun j' : J => insert (ρ j' / ρ j)
      ((g (τ j) (τ j')).image fun a => (ρ j' / ρ j) ^ M * a), fun _ => ⟨fun y hy => ?_, ⟨j, hj⟩,
        Finset.subset_union_left, fun j' => ⟨?_, fun a ha => ?_⟩⟩⟩
    · rcases Finset.mem_union.1 hy with hy | hy
      · exact hW (h3 j hj hy)
      obtain ⟨j', -, hy⟩ := Finset.mem_biUnion.1 hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx _
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact w552865 (hx _) (hM ⟨⟨j', a, ha⟩, rfl⟩) (hn j' ⟨a, ha⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)⟩)
  choose n t ht using key
  obtain ⟨T, hT, hc⟩ := (w512847 K).2 _ t fun W hW => (ht W hW).1
  refine ⟨J, inferInstance, fun j => ρ j ^ T.sup n, fun j => τ j, fun i => ?_, fun j => pow_ne_zero _ (h2 j),
    fun W' hq => ?_⟩
  · obtain ⟨j, hj, e⟩ := h1 i
    exact ⟨⟨j, hj⟩, e⟩
  obtain ⟨W, hW, c⟩ := hc W' (Set.range_subset_iff.2 hq)
  obtain ⟨j, a1, a2⟩ := (ht W (hT W hW)).2
  refine ⟨j, fun y hy => c (a1 hy), fun j' => ?_⟩
  have hx : ρ j' / ρ j ∈ W' := c (a2 j').1
  simp only [← div_pow]
  exact ⟨pow_mem hx _, fun a ha => w552865 hx (Finset.le_sup hW) (c ((a2 j').2 a ha))⟩

end w684730
open w684730

theorem w024090 (h : w798875) : w202405 := by
  intro K L ι _ _ _ _ _ s n e he hW
  choose c _ hc using fun i i' a => (hW ⊤ fun _ => trivial).2 i i' (fun _ _ => trivial) (fun _ _ => trivial) a
  let g : ι → ι → Finset K := fun i i' => Finset.univ.image fun p : Fin (n i') × Fin (n i) => c i i' p.1 p.2
  obtain ⟨κ, _, r, τ, h1, h2, h3⟩ := v259879 h.w952221 s g fun W hq => ⟨(hW W hq).1, fun i i' hi hi' y hy => by
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨c', m, hc'⟩ := (hW W hq).2 i i' hi hi' a
    rw [(Fintype.linearIndependent_iffₛ.1 (he i)) (c i i' a) c' ((hc i i' a).symm.trans hc') b]
    exact m b⟩
  let t : κ → Finset K := fun j => s (τ j) ∪ Finset.univ.biUnion fun j' => insert (r j' / r j)
    ((g (τ j) (τ j')).image fun a => r j' / r j * a)
  obtain ⟨N, ρ, J, σ, a1, a2, a3, w560602⟩ := v586606 t
  refine ⟨N, ρ, fun j => r (σ j), J, fun j => τ (σ j), fun i => ?_,
    fun j hj => ⟨a2 j, h2 _, fun y hy => a3 j hj (Finset.mem_union_left _ hy)⟩, fun W hq => ?_,
    fun j hj j' _ => ⟨a3 j hj ?_, fun a => ⟨fun b => r (σ j') / r (σ j) * c _ _ a b, fun b => a3 j hj ?_, ?_⟩⟩⟩
  · obtain ⟨k, rfl⟩ := h1 i
    obtain ⟨j, hj, rfl⟩ := a1 k
    exact ⟨j, hj, rfl⟩
  · obtain ⟨j, w747348, w583709⟩ := h3 W hq
    refine w560602 W j hq fun y hy => ?_
    rcases Finset.mem_union.1 hy with hy | hy
    · exact w747348 hy
    obtain ⟨j', -, hy⟩ := Finset.mem_biUnion.1 hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (w583709 j').1
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact (w583709 j').2 a ha
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨σ j', Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨σ j', Finset.mem_univ _, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩))⟩)
  · rw [hc (τ (σ j)) (τ (σ j')) a, Finset.smul_sum]
    simp only [mul_smul]

end w439130.v240138
