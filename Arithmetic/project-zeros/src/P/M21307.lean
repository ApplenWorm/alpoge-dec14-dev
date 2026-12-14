module

public import P.M24813
public import P.M29268
public import P.M17602

@[expose] public section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w179441
universe u
open v747052 v747052.Sub w322504
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section w077949
variable {b a : M.Sub Unit} {h : b ≤ a}

def v834982 (T : (M.w023390 b a h).Sub ι) : M.Sub ι := (up ι).symm (w961244.lift T)

theorem w104503 (T : (M.w023390 b a h).Sub ι) : up ι (v834982 T) = w961244.lift T :=
  (up ι).apply_symm_apply _

theorem w015933 {S T : (M.w023390 b a h).Sub ι} : v834982 S ≤ v834982 T ↔ S ≤ T :=
  (up ι).symm.le_iff_le.trans w961244.v391976

theorem w000457 : Function.Injective (v834982 : (M.w023390 b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (w015933.1 e.le) (w015933.1 e.ge)

theorem w645085 (S : M.Sub ι) : v834982 (w991543 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show (up ι).symm (w062822 (w629082 h (up ι S))) = _
  rw [w139986, OrderIso.symm_apply_apply]

theorem w754683 (S T : (M.w023390 b a h).Sub ι) : v834982 (S ⊓ T) = v834982 S ⊓ v834982 T := by
  show (up ι).symm (w961244.lift (S ⊓ T)) = _
  exact (congrArg _ (w961244.v451103 S T)).trans (OrderIso.map_inf _ _ _)

theorem w819697 (S T : (M.w023390 b a h).Sub ι) : v834982 (S ⊔ T) = v834982 S ⊔ v834982 T := by
  show (up ι).symm (w961244.lift (S ⊔ T)) = _
  exact (congrArg _ (w961244.v496914 S T)).trans (OrderIso.map_sup _ _ _)

theorem w277115 (t : Matrix κ ι R) (S : (M.w023390 b a h).Sub ι) :
    v834982 (S.map t : (M.w023390 b a h).Sub κ) = (v834982 S).map t ⊔ b.pow κ := by
  rw [v834982, OrderIso.symm_apply_eq, OrderIso.map_sup, w383175, w104503, w699019]
  exact w961244.v205547 t S

theorem w605476 {T : (M.w023390 b a h).Sub ι} {x} :
    x ∈ (v834982 T).1 ↔ (fun p => x p.1) ∈ (w961244.lift T).1 :=
  w618945

theorem w543169 (T : (M.w023390 b a h).Sub ι) : b.pow ι ≤ v834982 T := by
  rw [v834982, OrderIso.le_symm_apply, w699019]; exact w011427 T

theorem w462574 (T : (M.w023390 b a h).Sub ι) : v834982 T ≤ a.pow ι := by
  rw [v834982, OrderIso.symm_apply_le, w699019]; exact w146506 T

theorem w093615 {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) :
    v834982 (w991543 h ι S) = S := by
  rw [w645085, inf_eq_left.2 h₂, sup_eq_left.2 h₁]

theorem w569754 (T : (M.w023390 b a h).Sub ι) : w991543 h ι (v834982 T) = T :=
  w000457 (w093615 (w543169 T) (w462574 T))

theorem w103640 (c : Set.Icc b a) : v834982 (w991543 h Unit c.1) = c.1 :=
  w093615 ((w972527 b).le.trans c.2.1) (c.2.2.trans (w972527 a).ge)

theorem w039323 {c d : Set.Icc b a} : w991543 h Unit c.1 ≤ w991543 h Unit d.1 ↔ c ≤ d := by
  rw [← w015933, w103640, w103640]; rfl

def w615899 (h : b ≤ a) : Set.Icc b a ≃o (M.w023390 b a h).Sub Unit where
  toFun c := w991543 h Unit c.1
  invFun T := ⟨v834982 T, (w972527 b).ge.trans (w543169 T),
    (w462574 T).trans (w972527 a).le⟩
  left_inv c := Subtype.ext (w103640 c)
  right_inv := w569754
  map_rel_iff' := w039323

theorem w494800 [Fact (b ≤ a)] (c : Set.Icc b a) : val (w615899 h c) = val c := by
  show val (w991543 h Unit c.1) = _
  rw [w230914, w188840, w972527, w972527, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1,
    w694147.w044361, w230914, w230914]

theorem w884827 [Fact (b ≤ a)] (S : M.Sub Unit) :
    w615899 h (w560912.w255355 b a S) = w991543 h Unit S := by
  apply w000457
  show v834982 (w991543 h Unit (S ⊓ a ⊔ b)) = _
  rw [w645085, w645085, w972527, w972527, 
    inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem w943163 [Fact (b ≤ a)] (x : M.F) : w482082 h x =
    w560912.v470658 ⟨w615899 h, (w615899 h).monotone⟩ w494800 (w615899 h).map_top (w560912.v163401 b a x) :=
  w560912.w014939 dense_univ fun c _ => by
    simp only [w482082, w560912.v163401, w560912.w040377, w560912.w375665]
    exact (w884827 _).symm
end w077949

end w357961.w179441
