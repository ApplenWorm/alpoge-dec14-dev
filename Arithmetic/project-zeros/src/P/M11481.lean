module

public import P.M01722
public import P.M32900

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.v724198

variable {q q' : ℕ}

theorem w542097 (q l : ℕ) :
    DependsOn (v724479 q l) (({v558972 q l} : Finset v642603) : Set v642603) := fun ω ω' e =>
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q)) (e _ (by simp))

def w185648 [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (w855532.size (v558972 q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (w532904 q)
theorem w201723 [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : w131897) :
    v724479 q l ω = w185648 h l (ω (v558972 q l)) := rfl

theorem w333730 [NeZero q] (h : 2 ≤ q) (l : ℕ) : w369767 (v724479 q l) :=
  w063112.w692800 (w583069 h l)
    ((w063112.w393041 h l).trans (ZMod.card q).symm)

theorem w545128 {l l' : ℕ} (ne : v558972 q l ≠ v558972 q' l') : Indep (v724479 q l) (v724479 q' l') :=
  w188743 (w542097 q l) (w542097 q' l') (Finset.disjoint_singleton.2 ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (w688841 : ℕ) (q' w369714 : ℕ)

def v266053 (v : ℤ) (ω : w131897) : w131897 :=
  Function.update ω (v558972 q w688841) ((w185648 h w688841).symm (v724479 q w688841 ω - (v * (v724479 q' w369714 ω).val : ℤ)))

theorem w817491 (v : ℤ) (ω : w131897) :
    v724479 q w688841 (v266053 h w688841 q' w369714 v ω) = v724479 q w688841 ω - (v * (v724479 q' w369714 ω).val : ℤ) := by
  simp [v266053, w201723 h]

theorem w650106 (v : ℤ) (ω : w131897) {n : v642603} (hn : n ≠ v558972 q w688841) :
    v266053 h w688841 q' w369714 v ω n = ω n := Function.update_of_ne hn _ _

theorem w689665 (ω : w131897) : v266053 h w688841 q' w369714 0 ω = ω := by simp [v266053, w201723 h]

variable {w688841 q' w369714} (ne : v558972 q w688841 ≠ v558972 q' w369714)
include ne
theorem w788339 (v : ℤ) (ω : w131897) : v724479 q' w369714 (v266053 h w688841 q' w369714 v ω) = v724479 q' w369714 ω :=
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q')) (w650106 h w688841 q' w369714 v ω (Ne.symm ne))

theorem w440646 (v v' : ℤ) (ω : w131897) :
    v266053 h w688841 q' w369714 v (v266053 h w688841 q' w369714 v' ω) = v266053 h w688841 q' w369714 (v + v') ω := by
  have hX := w817491 h w688841 q' w369714 v' ω
  have hY := w788339 h ne v' ω
  unfold v266053 at *
  rw [Function.update_idem, hX, hY]
  exact congrArg (fun x => Function.update ω (v558972 q w688841) ((w185648 h w688841).symm x)) (by push_cast; ring)

def w918531 (v : ℤ) : Equiv.Perm w131897 where
  toFun := v266053 h w688841 q' w369714 v
  invFun := v266053 h w688841 q' w369714 (-v)
  left_inv ω := by rw [w440646 h ne, neg_add_cancel, w689665]
  right_inv ω := by rw [w440646 h ne, add_neg_cancel, w689665]

theorem w443384 (v : ℤ) : Renaming (w918531 h ne v) {v558972 q w688841, v558972 q' w369714} := by
  refine ⟨fun ω => funext fun n => w650106 h w688841 q' w369714 v ω fun e => n.2 (by simp [e]),
    fun ω ω' e => ?_⟩
  have w766565 := w542097 q w688841 fun n hn => congrFun e ⟨n, by simp_all⟩
  have w234395 := w542097 q' w369714 fun n hn => congrFun e ⟨n, by simp_all⟩
  refine funext fun ⟨n, hn⟩ => show v266053 h w688841 q' w369714 v ω n = v266053 h w688841 q' w369714 v ω' n from ?_
  by_cases hx : n = v558972 q w688841
  · subst hx; simp [v266053, w766565, w234395]
  · simp only [w650106 h w688841 q' w369714 v _ hx, congrFun e ⟨n, hn⟩]

def w347050 (v : ℤ) : w328301 := ⟨w918531 h ne v, _, w443384 h ne v⟩
theorem w754563 (v v' : ℤ) : w347050 h ne (v + v') = w347050 h ne v * w347050 h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (w440646 h ne v v' ω).symm)

theorem w937109 (v : ℤ) :
    w205776 (w347050 h ne v) (v724479 q w688841) = fun ω => v724479 q w688841 ω + (v * (v724479 q' w369714 ω).val : ℤ) :=
  funext fun ω => (w817491 h w688841 q' w369714 (-v) ω).trans (by push_cast; ring)

theorem w375178 (v : ℤ) : w205776 (w347050 h ne v) (v724479 q' w369714) = v724479 q' w369714 :=
  funext fun ω => w788339 h ne (-v) ω

end Shift

end w357961.w080701.v724198
