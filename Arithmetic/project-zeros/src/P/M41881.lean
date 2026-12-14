module
public import P.M31020
public import P.M57454
public import P.M33499
public import P.M05742
public import P.M90789
public import P.M01645
public import P.M06871
public import P.M36513
public import P.M19925
public import P.M95453
public import P.M33825
public import P.M50030
public import P.M12329
public import P.M19375

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem w554966 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) :
    w085783 S 1 (w978905 r 1 (w868153 U)) (v558972 ι r) 0 = (r : ℝ≥0) • S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
  have hst : w883580.w849085 1 (w883580.Cone.w398937 1 (w868153 U)) :=
    w883580.Cone.w954366.w145082 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have w778637 : w978905 r 1 (w868153 U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (w868153 U) := by
    funext i k μ
    simp only [w978905, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hT : w192414 1 (w978905 r 1 (w868153 U)) := by
    rw [w778637]
    intro i
    exact w883580.w264836.w703127 _ hst
  have hcg : w883580.v036057 p (w868153 U) = w868153 U := by
    simpa using w883580.Cone.w954366.w994027 (p := p) hUI (1 : ℝ≥0)
  have e1 : w085783 S 1 (w978905 r 1 (w868153 U)) (v558972 ι r) 0 = w883580.Cone.v896483 S 1 (w978905 r 1 (w868153 U)) (v558972 ι r) :=
    w974247 S hT (fun _ => rfl) w885789 (some 0)
  rw [e1, w778637, w883580.Cone.w273869 S (fun _ => hst) _ w885789]
  congr 1
  rw [w816222.w707779, S.w561859 w112801.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold w883580.Cone.v896483 w357961.w560388.w911996.w595411
  refine congrArg (w381257 Finset.univ) (funext fun l => ?_)
  rw [w151609.w981806]
  exact (w883580.Cone.w147298 S (w883580.w552995.w462104 hUo.measurableSet)
    ⟨p, w883580.Cone.w954366.w159508 hW hUI⟩ le_rfl
    (w816222.w575947 (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (w357546 ι (v663444 (l : ℕ) : w617383 p 0))) hcg)

theorem w488223 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) (v : v617641) :
    (w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v ⊞₂ w085783 S 1 (w978905 r 1 (w868153 U)) (v558972 ι r) 0) ⊞₂
        (3 * ((r : ℝ≥0) / 2)) • S.w379132 (w868153 U) lam ι 0 (r + 1) = v749107 S U lam ι r v := by
  have w339905 : w560912.w880964 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) (S.w379132 (w868153 U) lam ι 0 (r + 1)) :=
    (S.w358224 w112801 0 (r + 1)).1
  have w840784 := w352282.w047611 w339905.symm (w415094 S hW hUo hUI w112801 (r := r) (ι := ι) v)
  rw [w554966 S hW hUo hUI w112801]
  unfold v749107
  set Z := S.w975828 (w868153 U) ι (low p 0 (r + 1)) with w512847
  set N := S.w379132 (w868153 U) lam ι 0 (r + 1) with hN
  set A := w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v with hA
  set c : ℝ≥0 := 3 * ((r : ℝ≥0) / 2) with w839225
  have w799734 : Z ⊞₂ N = 0 := w339905
  have w449987 : N ⊞₂ Z = 0 := w339905.symm
  have w903077 : w478944 N Z Z := (w216329 w799734).symm
  have e1 : A ⊞₂ (r : ℝ≥0) • Z ⊞₂ c • N = A ⊞₂ ((r : ℝ≥0) • Z ⊞₂ c • N) :=
    w478944.v084743 (w586972 w449987 c) (w840784.v391426 c) ((w903077.smul _).v391426 c)
  have hc : (r : ℝ≥0) / 2 + r = c := by
    rw [w839225]
    exact NNReal.eq (by push_cast; ring)
  have e2 : (r : ℝ≥0) • Z ⊞₂ c • N = ((r : ℝ≥0) / 2) • N := by
    have h := (w478944.w920465 w449987 (w858241 N Z) ((r : ℝ≥0) / 2) (r : ℝ≥0)).2
    simp only [w305512] at h
    rw [hc] at h
    rw [w661912]
    exact h
  rw [e1, e2]

end w920300.w047857.w204877
