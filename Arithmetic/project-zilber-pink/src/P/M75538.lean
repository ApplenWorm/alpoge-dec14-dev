module
public import P.M54340

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace w883580.Field
open w357961

structure w861949 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : v746865) where
  M : w322504.{0} L
  mass : M.v296260 = 1
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  w878645 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), w322504.w553964 (e κ S) = Fintype.card D * w322504.w553964 S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ),
    e κ' (S.map t) = (e κ S).map (v675756 b t)
  w578560 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ'),
    e κ (S.v663963 t) = (e κ' S).v663963 (v675756 b t)
  w975706 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : M.Sub κ), v240138 b A (e κ S)
  w100757 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), v240138 b A S → ∃ S', e κ S' = S

theorem w861949.v221347 (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : v746865) : Nonempty (w861949 L b A) := by
  exact ⟨⟨w452763.w223743 b A, w452763.w125948,
    fun κ _ => w452763.w304594 κ, fun _ _ => w452763.w833173,
    fun S => w452763.w074191 S, fun t S => w452763.w127270 t S,
    fun t S => w452763.w846169 t S, fun S => w452763.w264623 S,
    fun S h => ⟨w452763.w723553 S h, w452763.w962786 S h⟩⟩⟩

end w883580.Field
