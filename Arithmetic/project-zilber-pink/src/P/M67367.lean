module

public import P.M24813
public import P.M31633

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961.v174784.w229177
open v747052 v747052.Sub w179441
variable {M : w961244.{0} ℚ} {A B : M.tov747052.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def v834982 (T : (M.v728589 A B h hfin).Sub ι) : M.tov747052.Sub ι := (up ι).symm (w961244.lift T)

def v377247 (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] :
    M.tov747052.Sub ι →o (M.v728589 A B h hfin).Sub ι where
  toFun S := w961244.v163401 h hfin (up ι S)
  monotone' _ _ l := w961244.w921348 ((up ι).monotone l)

theorem w104503 (T : (M.v728589 A B h hfin).Sub ι) : up ι (v834982 T) = w961244.lift T :=
  (up ι).apply_symm_apply _

theorem w000457 :
    Function.Injective (v834982 : (M.v728589 A B h hfin).Sub ι → M.tov747052.Sub ι) :=
  (up ι).symm.injective.comp w961244.v503235

theorem w754683 (S T : (M.v728589 A B h hfin).Sub ι) : v834982 (S ⊓ T) = v834982 S ⊓ v834982 T := by
  rw [v834982, w961244.v451103, OrderIso.map_inf]; rfl

theorem w819697 (S T : (M.v728589 A B h hfin).Sub ι) : v834982 (S ⊔ T) = v834982 S ⊔ v834982 T := by
  rw [v834982, w961244.v496914, OrderIso.map_sup]; rfl

theorem w433408 : v834982 (⊤ : (M.v728589 A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [w961244.v377980, w699019])

theorem w535105 : v834982 (⊥ : (M.v728589 A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [w961244.v693254, w699019])

theorem w277115 (t : Matrix κ ι ℚ) (S : (M.v728589 A B h hfin).Sub ι) :
    v834982 (S.map t : (M.v728589 A B h hfin).Sub κ) = (v834982 S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 (by rw [w961244.v205547, OrderIso.map_sup, w383175, w104503, w699019])

theorem w278433 (t : Matrix κ ι ℚ) (S : (M.v728589 A B h hfin).Sub κ) :
    v834982 (S.v663963 t : (M.v728589 A B h hfin).Sub ι) = (v834982 S).v663963 t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [w961244.w659900, OrderIso.map_inf, w642228, w104503, w699019])

theorem w543169 (T : (M.v728589 A B h hfin).Sub ι) : B.pow ι ≤ v834982 T :=
  w535105 (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (w961244.v391976.2 bot_le)

theorem w462574 (T : (M.v728589 A B h hfin).Sub ι) : v834982 T ≤ A.pow ι :=
  w433408 (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (w961244.v391976.2 le_top)

theorem w349089 (S T : (M.v728589 A B h hfin).Sub ι) :
    (M.v728589 A B h hfin).rel S T = M.rel (v834982 S) (v834982 T) := by
  rw [w961244.w425326, ← w104503 S, ← w104503 T, w222933]

theorem w234920 {S : M.tov747052.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) :
    v834982 (v377247 h hfin ι S) = S := by
  refine (up ι).symm_apply_eq.2 ?_
  change w961244.lift (w961244.v163401 h hfin (up ι S)) = _
  rw [w961244.w245937, ← w699019, ← w699019, inf_eq_left.2 ((up ι).monotone h₂),
    sup_eq_left.2 ((up ι).monotone h₁)]

theorem w912677 (T : (M.v728589 A B h hfin).Sub ι) : v377247 h hfin ι (v834982 T) = T :=
  w000457 (w234920 (w543169 T) (w462574 T))

theorem w093183 {S : M.tov747052.Sub ι} {T : (M.v728589 A B h hfin).Sub ι} (e : v834982 T = S) :
    v377247 h hfin ι S = T :=
  e ▸ w912677 T

end w357961.v174784.w229177
