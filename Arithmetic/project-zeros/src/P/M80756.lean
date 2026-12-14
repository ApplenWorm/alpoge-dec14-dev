module
public import P.M31020
public import P.M57454
public import P.M05742
public import P.M95453
public import P.M82133
public import P.M81169
public import P.M90102
public import P.M29024
public import P.M06871

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877.w634540
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem w978214 (t : ℝ≥0) :
    w025060 p (t • w868153 U) (w868153 U) = (t : ℝ) * w025060 p (w868153 U) (w868153 U) := by
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w945119 (hUI : U ⊆ v383305 p) (E : w131897 → ZMod (p ^ 1)) :
    w883580.w255659 S 1 (w883580.Cone.w398937 1 (w868153 U)) E = S.G (w868153 U) 1 1 E := by
  have hd := w883580.Cone.w917591 (p := p) (w868153 U) 0 0
  have hc : w883580.v036057 p (w868153 U) = w868153 U := by
    simpa using w883580.Cone.w954366.w994027 hUI (1 : ℝ≥0)
  simp only [if_pos rfl, hc] at hd
  rw [w883580.Cone.w364825, Finset.range_one, w703576.w068635, hd]
  simp

theorem w406259 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    (v : v617641) :
    S.w975828 (w868153 U) ι (low p 0 (r + 1)) = w497057 S 1 (fun _ => w883580.Cone.w398937 1 (w868153 U)) (v558972 ι r) v := by
  classical
  have hst : w883580.w849085 1 (w883580.Cone.w398937 1 (w868153 U)) :=
    w883580.Cone.w954366.w145082 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [w974247 S (fun _ => hst) (fun _ => rfl) (w885789 (ι := ι)) v, w816222.w267166 S w112801.pf (r + 1)]
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (n := 1) (E := fun α ω => v558972 ι r ω α) (w885789 (ι := ι))
  have hu : ∀ i < r + 1, (fun l : ℕ => S.G (w868153 U) (0 + 1) (0 + 1) (w357546 ι (v663444 l : w617383 p 0))) i ∈ ℒ := by
    intro i hi
    have h := hmem ⟨i, hi⟩ _ (w883580.Cone.w673802 S hst (E := fun ω => v558972 ι r ω ⟨i, hi⟩))
    rw [w945119 S hUI] at h
    exact h
  refine (w368836.w593050 w900957 hu).trans ?_
  unfold w883580.Cone.v896483
  refine w368836.w660159 fun α _ => ?_
  rw [w945119 S hUI]
  rfl

theorem w920171 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) (v : v617641) :
    w530770 (w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v) (S.w975828 (w868153 U) ι (low p 0 (r + 1))) =
      (∑ i : Fin (r + 1), ((r : ℝ) - i)) * w025060 p (w868153 U) (w868153 U) := by
  have hst : w883580.w849085 1 (w883580.Cone.w398937 1 (w868153 U)) :=
    w883580.Cone.w954366.w145082 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hb := w100935 (p := p) (r := r) hW hUo hUI
  have hc : w883580.v036057 p (w868153 U) = w868153 U := by
    simpa using w883580.Cone.w954366.w994027 hUI (1 : ℝ≥0)
  rw [w406259 S hW hUo hUI w112801 v, w157749 S hb (fun _ => hst) (w885789 (ι := ι)) v, w183652,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : v993865 r 1 (w868153 U) i 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • w868153 U := by
    funext μ
    simp [v993865, w883580.Cone.w398937, nsmul_eq_mul]
  have e1 : w883580.Cone.w398937 1 (w868153 U) 0 = w868153 U := by
    simp [w883580.Cone.w398937]
  rw [w883580.Cone.v376252, Finset.sum_range_one, e0, e1, w883580.Cone.w954366.w994027 hUI, hc,
    w978214]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

end w920300.w047857.w204877.w634540
