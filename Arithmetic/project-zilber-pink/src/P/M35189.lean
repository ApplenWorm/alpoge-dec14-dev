module
public import P.M41568

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace w883580.Field
open w357961

namespace w452763

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable {W : Type} [AddCommGroup W] [Module ℚ W]

variable (A : v746865)

def v500975 (κ : Type) : Set (Submodule L (κ → w480386 b A.M.W)) := {S | w451605 b S ∈ A.M.D (κ × D)}

theorem w753227 : w520108 L (w480386 b A.M.W) (v500975 b A) where
  bot_mem κ _ := by
    show w451605 b ⊥ ∈ A.M.D (κ × D)
    rw [w656799]; exact A.M.bot_mem _
  inf_mem := by
    intro κ _ S T hS hT
    show w451605 b (S ⊓ T) ∈ A.M.D (κ × D)
    rw [w359430]; exact A.M.inf_mem hS hT
  sup_mem := by
    intro κ _ S T hS hT
    show w451605 b (S ⊔ T) ∈ A.M.D (κ × D)
    rw [w699898]; exact A.M.sup_mem hS hT
  map_mem := by
    intro κ κ' _ _ t S hS
    show w451605 b (S.map (v089970 (w480386 b A.M.W) t)) ∈ A.M.D (κ' × D)
    rw [w889488]; exact A.M.map_mem _ hS
  w570603 := by
    intro κ κ' _ _ t S hS
    show w451605 b (S.comap (v089970 (w480386 b A.M.W) t)) ∈ A.M.D (κ × D)
    rw [w645800]; exact A.M.w570603 _ hS

def w156804 : v747052.{0} L := v747052.v376620 (w480386 b A.M.W) (v500975 b A) (w753227 b A)

def v061598 {κ : Type} (S : (w156804 b A).Sub κ) : A.M.Sub (κ × D) := ⟨w451605 b S.1, S.2⟩

variable {b A}

theorem w025139 {κ : Type} [Fintype κ] {S T : (w156804 b A).Sub κ} : v061598 b A S ≤ v061598 b A T ↔ S ≤ T :=
  w393891 b

theorem w833173 {κ : Type} [Fintype κ] : Function.Injective (v061598 b A (κ := κ)) := fun _ _ h =>
  le_antisymm (w025139.1 h.le) (w025139.1 h.ge)

theorem w139095 {κ : Type} [Fintype κ] (S T : (w156804 b A).Sub κ) :
    v061598 b A (S ⊓ T) = v061598 b A S ⊓ v061598 b A T := Subtype.ext (w359430 b S.1 T.1)

theorem w250100 {κ : Type} [Fintype κ] (S T : (w156804 b A).Sub κ) :
    v061598 b A (S ⊔ T) = v061598 b A S ⊔ v061598 b A T := Subtype.ext (w699898 b S.1 T.1)

theorem w922260 {κ : Type} [Fintype κ] : v061598 b A (⊥ : (w156804 b A).Sub κ) = ⊥ :=
  Subtype.ext (w656799 b)

theorem w247498 {κ : Type} [Fintype κ] : v061598 b A (⊤ : (w156804 b A).Sub κ) = ⊤ :=
  Subtype.ext (w699363 b)

theorem w127270 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (w156804 b A).Sub κ) :
    v061598 b A (S.map t) = (v061598 b A S).map (v675756 b t) := Subtype.ext (w889488 b t S.1)

theorem w846169 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : (w156804 b A).Sub κ') :
    v061598 b A (S.v663963 t) = (v061598 b A S).v663963 (v675756 b t) := Subtype.ext (w645800 b t S.1)

theorem w482916 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : Submodule L (κ → w480386 b W)) :
    S.map (v089970 (w480386 b W) (a • (1 : Matrix κ κ L))) ≤ S := by
  rintro y ⟨x, hx, rfl⟩
  rw [w299339]
  exact S.smul_mem a hx

theorem w881688 {κ : Type} [Fintype κ] [DecidableEq κ] (a : L) (S : (w156804 b A).Sub κ) :
    S.map (a • (1 : Matrix κ κ L)) ≤ S :=
  w482916 a S.1

theorem w264623 {κ : Type} [Fintype κ] [DecidableEq κ] (S : (w156804 b A).Sub κ) :
    v240138 b A (v061598 b A S) := fun a => by
  rw [← w127270]
  exact w025139.2 (w881688 a S)

theorem w603312 {κ : Type} [Fintype κ] [DecidableEq κ] {S : A.M.Sub (κ × D)} (h : v240138 b A S) (a : L) :
    (S.1 : Submodule ℚ (κ × D → A.M.W)).map (v089970 A.M.W (v675756 b (a • (1 : Matrix κ κ L)))) ≤ S.1 :=
  h a

def w723553 {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : v240138 b A S) :
    (w156804 b A).Sub κ :=
  ⟨w530398 b (S.1 : Submodule ℚ (κ × D → A.M.W)) (w603312 h),
    (congrArg (· ∈ A.M.D (κ × D)) (w047506 b (S.1 : Submodule ℚ (κ × D → A.M.W)) (w603312 h))).mpr
      S.2⟩

theorem w962786 {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) (h : v240138 b A S) :
    v061598 b A (w723553 S h) = S :=
  Subtype.ext (w047506 b (S.1 : Submodule ℚ (κ × D → A.M.W)) (w603312 h))

variable (b A)

end w452763

end w883580.Field
