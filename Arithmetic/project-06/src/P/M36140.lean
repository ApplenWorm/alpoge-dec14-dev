import P.M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

private theorem w120953 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    w369767 (fun ω b => w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0 b ω) := by
  have h := w080701.w369767.comp (w536483 (ι := ι) (1 : w234091 p o) 2)
    (w080701.w546029 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [w523928, Equiv.arrowCongr, w080701.v099498] <;> rfl

theorem w684080 : w061620 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have w974735 : ((X.w284285 0).map hφ).up = S.G (w868153 U) (o + 1) (o + 1) (w357546 ι (v663444 0 : w617383 p o)) := by
    show w169362 hφ (X.w284285 0).up = _
    rw [X.w744189, zero_smul, add_zero]
    refine (hX _ (.inl (w616680 _ _))).trans ?_
    rw [S.w530185 (w616680 _ _), S.w930692 ok.pf w884232 le_rfl]
  rw [w974735]
  have hE : w369767 fun ω (_ : Unit) => w357546 ι (v663444 0 : w617383 p o) ω :=
    w080701.w369767.comp (w308142 w884232) (w080701.w546029 (Equiv.funUnique Unit _).symm)
  have w329077 : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0 β ω) =
      fun _ => w357546 ι (v663444 0 : w617383 p o) := by
    funext α ω
    simp [w523928]
  have hframe : w012146 (1 : Matrix Unit Unit (v608917 p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have w275348 := hξ.2.pull (A := Unit) (σ := Unit)
    (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (w120953 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun w329077 α) ω]; exact hE) hframe
  have w908846 : (1 : Matrix Unit Unit (v608917 p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → v608917 p) = w306335 0 := by
    ext _ b
    cases b <;> simp [w306335]
  have hbase : ξ (fun _ : Unit => w357546 ι (v663444 0 : w617383 p o)) (1 : Matrix Unit Unit (v608917 p)) (Pi.single ((), Fin.last o) 1) =
      S.G (w868153 U) (o + 1) (o + 1) (w357546 ι (v663444 0 : w617383 p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.w092956 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → w131897 → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (v608917 p)) (Pi.single ((), Fin.last o) 1)) w329077.symm).trans (w275348.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (v608917 p) =>
    ξ (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0) w (Pi.single ((), Fin.last o) 1)) w908846

end w439130.w906888.w565755
