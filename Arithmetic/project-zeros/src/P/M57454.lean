module
public import P.M31020
public import P.M06871
public import P.M12329
public import P.M19925

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem w885789 : w369767 (v558972 (p := p) ι r) := by
  have h := w536483 (ι := ι) (1 : w234091 p 0) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (1 : w234091 p 0) l) ω) = v558972 (p := p) ι r := by
    funext ω l
    simp only [v558972]
    rw [w151609.w981806]
  rwa [e] at h

omit [W.IsDense] in
theorem w100935 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) : w192414 1 (v993865 r 1 (w868153 U)) := by
  intro i
  have h := w883580.Cone.w954366.w145082 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have e : v993865 r 1 (w868153 U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • w883580.Cone.w398937 1 (w868153 U) := by
    funext k μ
    simp only [v993865, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [e]
  exact w883580.w264836.w703127 _ h

theorem w924767 : ∀ i j, ∀ μ ∉ U, v993865 r 1 (w868153 U) i j μ = 0 := by
  intro i j μ hμ
  simp only [v993865, Pi.smul_apply]
  unfold w883580.Cone.w398937
  split_ifs
  · simp [w868153, Set.indicator_of_notMem hμ]
  · simp

theorem w773092 : w948984 p (v993865 r 1 (w868153 U)) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [v993865, Pi.smul_apply]
    exact nsmul_le_nsmul_left zero_le (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega)
  · simp only [v993865, Pi.smul_apply]
    unfold w883580.Cone.w398937
    rw [if_neg (by omega)]
    simp

theorem w715242 : w118923 p (fun μ => μ.toNNReal) (v993865 r 1 (w868153 U)) := by
  intro i j μ _
  have hir := i.isLt
  have hi : r - (i.castSucc : ℕ) = (r - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_succ, Fin.coe_castSucc]; omega
  have hb : w883580.Cone.w398937 1 (w868153 U) j μ ≤ μ.toNNReal := by
    unfold w883580.Cone.w398937
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [w868153, Set.indicator_of_mem hμ]
      · simp [w868153, Set.indicator_of_notMem hμ]
    · exact zero_le
  simp only [v993865, Pi.smul_apply, hi, succ_nsmul]
  exact add_le_add le_rfl hb

end w920300.w047857.w204877
