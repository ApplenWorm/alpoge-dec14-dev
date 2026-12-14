module

public import P.M01722
public import P.M32900

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.v724198

variable {q q' : ℕ}

theorem w542097 (q l : ℕ) : DependsOn (v724479 q l) (({v558972 q l} : Finset v642603) : Set v642603) :=
  fun ω ω' h => by simp only [v724479, h (v558972 q l) (by simp)]

def w185648 [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (w855532.size (v558972 q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (w532904 q)
theorem w201723 [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : w131897) : v724479 q l ω = w185648 h l (ω (v558972 q l)) := rfl

theorem w333730 [NeZero q] (h : 2 ≤ q) (l : ℕ) : w369767 (v724479 q l) :=
  (w750216 h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (w546029 (Equiv.funUnique Unit _))

theorem w545128 {l l' : ℕ} (ne : v558972 q l ≠ v558972 q' l') : Indep (v724479 q l) (v724479 q' l') :=
  w188743 (w542097 q l) (w542097 q' l') (by simpa using ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (w688841 : ℕ) (q' w369714 : ℕ)

def v266053 (v : ℤ) (ω : w131897) : w131897 :=
  Function.update ω (v558972 q w688841) ((w185648 h w688841).symm (v724479 q w688841 ω - (v * (v724479 q' w369714 ω).val : ℤ)))

theorem w817491 (v : ℤ) (ω : w131897) :
    v724479 q w688841 (v266053 h w688841 q' w369714 v ω) = v724479 q w688841 ω - (v * (v724479 q' w369714 ω).val : ℤ) := by
  rw [w201723 h, v266053, Function.update_self, Equiv.apply_symm_apply]
theorem w650106 (v : ℤ) (ω : w131897) {n : v642603} (hn : n ≠ v558972 q w688841) : v266053 h w688841 q' w369714 v ω n = ω n :=
  Function.update_of_ne hn _ _
theorem w689665 (ω : w131897) : v266053 h w688841 q' w369714 0 ω = ω := by
  simp [v266053, w201723 h]

variable {w688841 q' w369714} (ne : v558972 q w688841 ≠ v558972 q' w369714)
include ne
theorem w788339 (v : ℤ) (ω : w131897) : v724479 q' w369714 (v266053 h w688841 q' w369714 v ω) = v724479 q' w369714 ω := by
  rw [v724479, w650106 _ _ _ _ _ _ ne.symm, v724479]
theorem w440646 (v v' : ℤ) (ω : w131897) :
    v266053 h w688841 q' w369714 v (v266053 h w688841 q' w369714 v' ω) = v266053 h w688841 q' w369714 (v + v') ω := by
  rw [v266053, w817491, w788339 h ne, v266053, Function.update_idem, v266053]
  congr 2
  push_cast
  ring

def w918531 (v : ℤ) : Equiv.Perm w131897 where
  toFun := v266053 h w688841 q' w369714 v
  invFun := v266053 h w688841 q' w369714 (-v)
  left_inv ω := by rw [w440646 h ne, neg_add_cancel, w689665]
  right_inv ω := by rw [w440646 h ne, add_neg_cancel, w689665]

theorem w443384 (v : ℤ) : Renaming (w918531 h ne v) {v558972 q w688841, v558972 q' w369714} := by
  refine ⟨fun ω => funext fun n => w650106 _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have w417174 : ω (v558972 q w688841) = ω' (v558972 q w688841) := congrFun e ⟨v558972 q w688841, by simp⟩
  have w679729 : ω (v558972 q' w369714) = ω' (v558972 q' w369714) := congrFun e ⟨v558972 q' w369714, by simp⟩
  change v266053 h w688841 q' w369714 v ω n = v266053 h w688841 q' w369714 v ω' n
  by_cases hn : n.1 = v558972 q w688841
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [v266053, Function.update_self, v724479, w417174, w679729]
  · rw [w650106 _ _ _ _ _ _ hn, w650106 _ _ _ _ _ _ hn]
    exact congrFun e n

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
