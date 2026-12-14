module
public import P.M64331

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061 Matrix

section Field

variable {K : Type*} [Field K] {m n r : Type*} [Fintype n] [Fintype r]

private lemma w595462 (B : Matrix m r K) (y : r → K) : B *ᵥ y = ∑ i, y i • B.col i := by
  ext k
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma w102048 {V : Type*} [AddCommGroup V] [Module K V] (v : n → V) :
    ∃ t : Finset n, LinearIndependent K (fun a : t => v a) ∧
      Submodule.span K (Set.range fun a : t => v a) = Submodule.span K (Set.range v) := by
  obtain ⟨b, -, -, w477261, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K v) (Set.subset_univ _)
  refine ⟨b.toFinite.toFinset, ?_, ?_⟩
  · show LinearIndepOn K v ↑b.toFinite.toFinset
    rwa [Set.Finite.coe_toFinset]
  · have hr : (Set.range fun a : b.toFinite.toFinset => v a) = v '' b := by
      ext x
      constructor
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨a, by simpa using ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, by simpa using ha⟩, rfl⟩
    rw [hr]
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    exact w477261 ⟨j, trivial, rfl⟩

private lemma w968790 (A : Matrix m n K) : ∃ t : Finset n,
    LinearIndependent K (A.submatrix id ((↑) : t → n)).col ∧
      ∀ j, ∃ c : t → K, A.submatrix id ((↑) : t → n) *ᵥ c = A.col j := by
  obtain ⟨t, hli, w477261⟩ := w102048 (K := K) A.col
  refine ⟨t, hli, fun j => ?_⟩
  have hj : A.col j ∈ Submodule.span K (Set.range fun a : t => A.col a) :=
    w477261 ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hj
  exact ⟨c, by rw [w595462]; exact hc⟩

private lemma w527635 {A : Matrix m n K} {B : Matrix m r K}
    (hB : ∀ j, ∃ c, B *ᵥ c = A.col j) {x : n → K} {b : m → K} (hx : A *ᵥ x = b) :
    ∃ y, B *ᵥ y = b := by
  choose c hc using hB
  refine ⟨∑ j, x j • c j, ?_⟩
  rw [Matrix.mulVec_sum, ← hx, w595462 A]
  simp [Matrix.mulVec_smul, hc]

private def w684516 [DecidableEq n] {R : Type*} [Zero R] (t : Finset n) (y : t → R) : n → R :=
  fun j => if h : j ∈ t then y ⟨j, h⟩ else 0

private lemma w129757 [DecidableEq n] (A : Matrix m n K) (t : Finset n) (y : t → K) :
    A *ᵥ w684516 t y = A.submatrix id ((↑) : t → n) *ᵥ y := by
  rw [w595462, w595462,
    ← Finset.sum_subset (Finset.subset_univ t) fun j _ hj => by simp [w684516, hj],
    ← Finset.sum_coe_sort t]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [w684516]
  rfl

end Field

namespace w314732

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype n] in
private lemma w341639 [DecidableEq n] (t : Finset n) (x : t → w314732 F H) (o : Ω) :
    (fun j => (w684516 t x j).1 o) = w684516 t fun k => (x k).1 o := by
  funext j
  by_cases h : j ∈ t <;> simp [w684516, h]

omit [Fintype n] in
theorem w598912 {r : Type*} [Fintype r] (M : Matrix m n (w314732 F H))
    (b : m → w314732 F H) (J : r → n) :
    ∃ x : r → w314732 F H, ∀ o, LinearIndependent (F o) ((M.map (v080867 o)).submatrix id J).col →
      ∀ y : r → F o, (((M.map (v080867 o)).submatrix id J).mulVec y = fun i => (b i).1 o) → y = fun j => (x j).1 o := by
  classical
  let B := M.submatrix id J
  let P : Ω → Prop := fun o => LinearIndependent (F o) (B.map (v080867 o)).col ∧
    ∃ y : r → F o, B.map (v080867 o) *ᵥ y = fun i => (b i).1 o
  let c : r → ∀ o, F o := fun j o => if h : P o then h.2.choose j else 0
  have hc : ∀ o, P o → B.map (v080867 o) *ᵥ (fun j => c j o) = fun i => (b i).1 o := fun o h => by
    simp only [c, h, ↓reduceDIte]
    exact h.2.choose_spec
  refine ⟨fun j => ⟨c j, w847748 B b c (fun o => ?_) j⟩, fun o hli y hy => ?_⟩
  · by_cases h : P o
    · exact Or.inr ⟨h.1, hc o h⟩
    · exact Or.inl fun j => by simp only [c, h, ↓reduceDIte]
  · exact mulVec_injective_iff.mpr hli (hy.trans (hc o ⟨hli, y, hy⟩).symm)

theorem w732009 (M : Matrix m n (w314732 F H)) (b : m → w314732 F H)
    (h : ∀ o, ∃ x : n → F o, (M.map (v080867 o)).mulVec x = fun i => (b i).1 o) :
    ∃ x : n → w314732 F H, M.mulVec x = b := by
  classical
  choose s hs using fun o => w968790 (M.map (v080867 o))
  choose X hX using fun t : Finset n => w598912 M b ((↑) : t → n)
  refine ⟨fun j => ⟨fun o => (w684516 (s o) (X (s o)) j).1 o,
    w754039 (fun t => w684516 t (X t) j) s⟩, ?_⟩
  funext i
  apply Subtype.ext
  funext o
  obtain ⟨x, hx⟩ := h o
  obtain ⟨y, hy⟩ := w527635 (hs o).2 hx
  change v080867 o ((M *ᵥ _) i) = _
  rw [RingHom.map_mulVec]
  have w573381 := w341639 (s o) (X (s o)) o
  change (M.map (v080867 o) *ᵥ fun j => (w684516 (s o) (X (s o)) j).1 o) i = _
  rw [w573381, w129757,
    ← hX (s o) o (hs o).1 y hy, hy]

theorem w436381 (M : Matrix m n (w314732 F H)) :
    ∃ z : n → n → w314732 F H, ∀ o,
      Submodule.span (F o) (Set.range fun a j => (z a j).1 o) = LinearMap.ker (M.map (v080867 o)).mulVecLin := by
  classical
  choose s hs using fun o => w968790 (M.map (v080867 o))
  choose X hX using fun (t : Finset n) (a : n) => w598912 M (fun i => M i a) ((↑) : t → n)
  let Z : Finset n → n → n → w314732 F H := fun t a => Pi.single a 1 - w684516 t (X t a)
  refine ⟨fun a k => ⟨fun o => (Z (s o) a k).1 o, w754039 (fun t => Z t a k) s⟩, fun o => ?_⟩
  let y : n → s o → F o := fun a k => (X (s o) a k).1 o
  have hy : ∀ a, (M.map (v080867 o)).submatrix id (↑) *ᵥ y a = (M.map (v080867 o)).col a := fun a => by
    obtain ⟨c, hc⟩ := (hs o).2 a
    rw [show y a = c from (hX (s o) a o (hs o).1 c hc).symm]
    exact hc
  have hz : (fun a k => (Z (s o) a k).1 o) = fun a => Pi.single a 1 - w684516 (s o) (y a) := by
    funext a k
    have w573381 := congr_fun (w341639 (s o) (X (s o) a) o) k
    simp only [Z, y, Pi.sub_apply, ← w573381]
    by_cases hak : k = a
    · subst hak
      simp
    · simp [hak]
  change Submodule.span (F o) (Set.range fun a k => (Z (s o) a k).1 o) = _
  rw [hz]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [Matrix.mulVec_sub, w129757, hy]
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have h0 : ∑ a, x a • y a = 0 := mulVec_injective_iff.mpr (hs o).1 (by
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero, ← hx, w595462 (M.map (v080867 o))]
      simp [Matrix.mulVec_smul, hy])
    have he : ∑ a, x a • w684516 (s o) (y a) = 0 := by
      funext k
      by_cases hk : k ∈ s o
      · simpa [w684516, hk, Finset.sum_apply] using congr_fun h0 ⟨k, hk⟩
      · simp [w684516, hk]
    have hx' : x = ∑ a, x a • (Pi.single a 1 - w684516 (s o) (y a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem w218659 [DecidableEq n] (M : Matrix m n (w314732 F H))
    (h : ∀ o, LinearIndependent (F o) (M.map (v080867 o)).col) :
    ∃ N : Matrix n m (w314732 F H), N * M = 1 := by
  have w908846 : ∀ k : n, ∃ x : m → w314732 F H, Mᵀ *ᵥ x = Pi.single k 1 := fun k =>
    w732009 Mᵀ _ fun o => by
      classical
      obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (M.map (v080867 o)).mulVecLin
        (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr (h o)))
      have h1 : LinearMap.toMatrix' g * M.map (v080867 o) = 1 := by
        rw [← LinearMap.toMatrix'_toLin' (M.map (v080867 o)), ← LinearMap.toMatrix'_comp,
          Matrix.toLin'_apply', hg, LinearMap.toMatrix'_id]
      refine ⟨LinearMap.toMatrix' g k, funext fun j => ?_⟩
      have := congr_fun (congr_fun h1 k) j
      by_cases hjk : j = k
      · subst hjk
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
      · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, hjk, Matrix.one_apply,
          Ne.symm hjk] using this
  choose N hN using w908846
  refine ⟨Matrix.of N, Matrix.ext fun k j => ?_⟩
  have := congr_fun (hN k) j
  rw [Matrix.mulVec_transpose] at this
  by_cases hjk : j = k
  · subst hjk
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
  · simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, hjk, Ne.symm hjk] using this

omit [Fintype n] in
theorem w488708 (u : m → n → w314732 F H) {r : ℕ}
    (hr : ∀ o, Module.finrank (F o) (Submodule.span (F o) (Set.range fun a j => (u a j).1 o)) = r) :
    ∃ z : Fin r → n → w314732 F H, ∀ o, LinearIndependent (F o) (fun a j => (z a j).1 o) ∧
      Submodule.span (F o) (Set.range fun a j => (z a j).1 o) =
        Submodule.span (F o) (Set.range fun a j => (u a j).1 o) := by
  classical
  choose t ht using fun o => w102048 (K := F o) fun a j => (u a j).1 o
  have hcard : ∀ o, Nat.card (t o) = r := fun o => by
    rw [← hr o, ← (ht o).2, finrank_span_eq_card (ht o).1, Nat.card_eq_fintype_card]
  let Z : Finset m → Fin r → n → w314732 F H := fun t' =>
    if h : Nat.card t' = r then fun a => u ((Finite.equivFinOfCardEq h).symm a) else 0
  refine ⟨fun a j => ⟨fun o => (Z (t o) a j).1 o, w754039 (fun t' => Z t' a j) t⟩, fun o => ?_⟩
  have hz : (fun a j => (Z (t o) a j).1 o) =
      (fun a : t o => fun j => (u a j).1 o) ∘ (Finite.equivFinOfCardEq (hcard o)).symm := by
    funext a j
    simp only [Z, Function.comp_apply]
    rw [dite_eq_left_of_eq_true (eq_true (hcard o))]
  change LinearIndependent (F o) (fun a j => (Z (t o) a j).1 o) ∧
    Submodule.span (F o) (Set.range fun a j => (Z (t o) a j).1 o) = _
  rw [hz, (Equiv.surjective _).range_comp]
  exact ⟨(ht o).1.comp _ (Equiv.injective _), (ht o).2⟩

end w314732

end w439130.w250134
