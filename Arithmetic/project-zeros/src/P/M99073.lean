module
public import P.M31020
public import P.M57454
public import P.M33499
public import P.M80756
public import P.M05742
public import P.M95453
public import P.M12741
public import P.M19375
public import P.M17602

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem w982978 (t : ℝ≥0) :
    w025060 p (t • w868153 U) (t • w868153 U) = (t : ℝ) ^ 2 * w025060 p (w868153 U) (w868153 U) := by
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w828068 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (v : v617641) :
    w225675 (w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v) ^ 2 =
      (∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2) * w025060 p (w868153 U) (w868153 U) := by
  have hb := w100935 (p := p) (r := r) hW hUo hUI
  rw [← w206583, w157749 S hb hb (w885789 (ι := ι)) v, w183652, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : v993865 r 1 (w868153 U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • w883580.Cone.w398937 1 (w868153 U) := by
    funext k μ
    simp only [v993865, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have e0 : (((r - (i : ℕ) : ℕ) : ℝ≥0) • w883580.Cone.w398937 1 (w868153 U)) 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • w868153 U := by
    funext μ
    simp [w883580.Cone.w398937]
  rw [e, w883580.Cone.v376252, Finset.sum_range_one, e0, w883580.Cone.w954366.w994027 hUI, w982978]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

theorem w077418 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) (v : v617641) :
    w225675 (v749107 S U lam ι r v) ^ 2 = (∑ i, w687699 r i ^ 2) * w025060 p (w868153 U) (w868153 U) := by
  have w339905 := (S.w358224 (ι := ι) w112801 0 (r + 1)).1
  have w028350 := w415094 S (r := r) (ι := ι) hW hUo hUI w112801 v
  have w484628 := (w339905.symm.w584887 _).1 w028350
  have hT := w828068 S (ι := ι) (r := r) hW hUo hUI v
  have w658307 := w634540.w920171 S (r := r) (ι := ι) hW hUo hUI w112801 v
  have w449987 := (w098175 (show S.w975828 (w868153 U) ι (low p 0 (r + 1)) ⊞₂ S.w379132 (w868153 U) lam ι 0 (r + 1) = 0 from w339905)).1
  have w512847 := (S.w370950 (ι := ι) (m := 0) w112801).w802354 (w458535 (r + 1))
  rw [S.w530185 (lam := lam) (w458535 (r + 1)), w816222.w707779, w832138 (fun _ => le_rfl),
    ← w816222.w707779] at w512847
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w512847
  unfold v749107
  rw [w909958, ← w206583 (((r : ℝ≥0) / 2) • _), w335579, w206583, w659468, hT, w449987, w512847]
  have w665134 : w530770 (w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v) (S.w379132 (w868153 U) lam ι 0 (r + 1)) =
      -((∑ i : Fin (r + 1), ((r : ℝ) - i)) * w025060 p (w868153 U) (w868153 U)) := by
    linarith
  rw [w665134]
  have hρ : ∑ i, w687699 r i ^ 2 =
      ∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2 - r * ∑ i : Fin (r + 1), ((r : ℝ) - i) + (r + 1) * ((r : ℝ) / 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hc : (r + 1 : ℝ) * ((r : ℝ) / 2) ^ 2 = ∑ _i : Fin (r + 1), ((r : ℝ) / 2) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w687699]
    ring
  rw [hρ]
  push_cast
  ring

end w920300.w047857.w204877
