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
  simp only [w333840, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ,
    true_implies, LinearMap.mem_ker, and_assoc]

private theorem w049889 {α β M : Type*} [Zero M] {f : α → M} {g : β → M} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => hf ▸ hg ▸ Sum.elim_zero_zero⟩

theorem w655335 {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    v089970 W (fromRows k k') y = 0 ↔ v089970 W k y = 0 ∧ v089970 W k' y = 0 := by
  rw [w668979]
  exact w049889

theorem w422092 {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    v089970 W (fromBlocks k 0 0 k') y = 0 ↔
      v089970 W k (fun j => y (.inl j)) = 0 ∧ v089970 W k' (fun j => y (.inr j)) = 0 := by
  rw [w458368]
  simp only [w237600, add_zero, zero_add]
  exact w049889

theorem w089516 {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R}
    {x : ι → W} :
    x ∈ w333840 U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      v089970 W k (Sum.elim y z) = 0 ∧ v089970 W p (Sum.elim y z) = x := by
  rw [w477601]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    have e : Sum.elim (fun j => y (.inl j)) (fun j => y (.inr j)) = y := Sum.elim_comp_inl_inr y
    exact ⟨_, _, fun j => hy (.inl j), fun j => hy (.inr j), e ▸ hk, e ▸ hp⟩
  · rintro ⟨y, z, hy, hz, hk, hp⟩
    exact ⟨Sum.elim y z, fun | .inl j => hy j | .inr j => hz j, hk, hp⟩

theorem w586267 (a : ν → T) (k : Matrix μ ν R) : w333840 U a k (0 : Matrix ι ν R) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, -, -, rfl⟩ := w477601.1 hx
  exact (Submodule.mem_bot R).2 (w237600 y)

theorem w128290 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    (w333840 U a k p).map (v089970 W t) = w333840 U a k (t * p) := by
  rw [w333840, w333840, w108821, Submodule.map_comp]

theorem w135696 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    w333840 U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (v089970 W t) = w333840 U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, w477601,
    w655335, w963817]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, ht⟩
    exact ⟨y, hy, ⟨hk, ht⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, ht⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, ht⟩

theorem w963921 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) :
    w333840 U a k p ⊔ w333840 U a' k' p' =
      w333840 U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  rw [Submodule.mem_sup, w089516]
  simp only [w422092, w015096, Sum.elim_inl, Sum.elim_inr, w477601]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩

theorem w653475 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) : w333840 U a k p ⊓ w333840 U a' k' p' =
      w333840 U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  rw [Submodule.mem_inf, w089516, w477601, w477601]
  simp only [w655335, w422092, w015096, w680580, w237600, add_zero,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', hz'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, hz'.symm⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, he⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', he.symm⟩

theorem w429850 [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T)
    (k : Matrix μ ν R) (p : Matrix κ ν R) (t : Matrix κ ι R) : (w333840 U a k p).comap (v089970 W t) =
      w333840 U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t)))
        (fromCols 0 1) := by
  ext x
  rw [Submodule.mem_comap, w477601, w089516]
  simp only [w655335, w015096, w680580, w237600, v834731, add_zero, zero_add,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr, h₀, Submodule.mem_top, implies_true, true_and]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    exact ⟨y, x, hy, ⟨hk, hp⟩, rfl⟩
  · rintro ⟨y, z, hy, ⟨hk, hp⟩, rfl⟩
    exact ⟨y, hy, hk, hp⟩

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

theorem w043458 {t₀ : T} (h₀ : U t₀ = ⊤) :
    w520108 R W fun ι => Set.range (w294455.val U : w294455 R T ι → _) := by
  classical
  refine ⟨fun ι _ => ⟨w294455.mk (Empty.elim : Empty → T) (0 : Matrix Empty Empty R) 0, w586267 _ _⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨w294455.mk (Sum.elim w.a v.a) (fromRows (fromBlocks w.k 0 0 v.k) (fromCols w.p (-v.p)))
      (fromCols w.p 0), (w653475 _ _ _ _ _ _).symm⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨w294455.mk (Sum.elim w.a v.a) (fromBlocks w.k 0 0 v.k) (fromCols w.p v.p),
      (w963921 _ _ _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨w294455.mk w.a w.k (t * w.p), (w128290 _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨w294455.mk (Sum.elim w.a fun _ : ι => t₀) (fromRows (fromCols w.k 0) (fromCols w.p (-t)))
      (fromCols 0 1), (w429850 h₀ _ _ _ _).symm⟩

theorem w627984 (a : ν → T) (t : Matrix κ ν R) : w333840 U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  have hk : LinearMap.ker (v089970 W (0 : Matrix Empty ν R)) = ⊤ := by
    rw [w603256, LinearMap.ker_zero]
  rw [w333840, hk, inf_top_eq, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun w => funext fun j => ?_
  simp [w830422, Pi.single_apply]

end w357961.w573529
