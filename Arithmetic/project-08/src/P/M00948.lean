module

public import P.M80787
public import P.M56010

@[expose] public section

open Matrix
noncomputable section
namespace w357961.w573529

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def w333840 (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (v089970 W k)).map (v089970 W p)

variable {U}

theorem w477601 {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ w333840 U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ v089970 W k y = 0 ∧ v089970 W p y = x := by
  simp only [w333840, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem w655335 {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    v089970 W (fromRows k k') y = 0 ↔ v089970 W k y = 0 ∧ v089970 W k' y = 0 := by
  simp only [w668979, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem w422092 {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    v089970 W (fromBlocks k 0 0 k') y = 0 ↔ v089970 W k (fun j => y (.inl j)) = 0 ∧ v089970 W k' (fun j => y (.inr j)) = 0 := by
  simp only [w458368, w237600, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem w089516 {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ w333840 U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      v089970 W k (Sum.elim y z) = 0 ∧ v089970 W p (Sum.elim y z) = x := by
  rw [w477601]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem w586267 (a : ν → T) (k : Matrix μ ν R) : w333840 U a k (0 : Matrix ι ν R) = ⊥ := by simp [w333840]

theorem w128290 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (w333840 U a k p).map (v089970 W t) = w333840 U a k (t * p) := by
  rw [w333840, w333840, w108821, Submodule.map_comp]

theorem w135696 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    w333840 U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (v089970 W t) = w333840 U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, w477601, w655335, w963817]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem w963921 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    w333840 U a k p ⊔ w333840 U a' k' p' = w333840 U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, w089516, w422092, w015096, Sum.elim_inl, Sum.elim_inr]
  simp only [w477601]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem w653475 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : w333840 U a k p ⊓ w333840 U a' k' p' =
      w333840 U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, w089516, w655335, w422092, w015096, Sum.elim_inl,
    Sum.elim_inr, w680580, w237600, add_zero, add_neg_eq_zero]
  simp only [w477601]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem w429850 [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (w333840 U a k p).comap (v089970 W t) =
      w333840 U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, w089516, w655335, w015096, Sum.elim_inl,
    Sum.elim_inr, w680580, w237600, v834731, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [w477601]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

structure w294455 (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [w427197 : Fintype ν]
  [w225647 : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] w294455.w427197 w294455.w225647

variable (U) in
def w294455.val (w : w294455 R T ι) : Submodule R (ι → W) := w333840 U w.a w.k w.p

theorem w043458 {t₀ : T} (h₀ : U t₀ = ⊤) : w520108 R W fun ι => Set.range (w294455.val U : w294455 R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, w586267 _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (w653475 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (w963921 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (w128290 w.a w.k w.p t).symm⟩
  w570603 := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (w429850 h₀ w.a w.k w.p t).symm⟩

theorem w627984 (a : ν → T) (t : Matrix κ ν R) : w333840 U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := w477601.1 hx
    have : v089970 W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [w830422]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine w477601.2 ⟨Pi.single i u, fun j => ?_, w237600 _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [w830422, Pi.single_apply]

end w357961.w573529
