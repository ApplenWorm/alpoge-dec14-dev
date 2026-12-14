module

public import P.M97536
import P.M39212

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace w357961
namespace w748890
open v746865 v747052.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : v746865} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem w643202 (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ v663963 (w837720 ℚ t - w837720 ℚ t') ⊥) :
    A.w546686 ℓ t S = A.w546686 ℓ t' S := by
  have w640775 : A.w199037 ℓ S ≤ v663963 (t - t') ⊥ := by
    rw [← inf_eq_left.2 h, ← v367423, w178566]
    exact inf_le_right
  rw [w546686, w546686, v094646 h, v094646 w640775]

theorem w995423 [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : w373349 t' S' ≤ w373349 t S) :
    A.w546686 ℓ t S = A.w546686 ℓ (fromCols t t') (w550236 S S') +
      A.w546686 ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (v569334 (fromCols t t') (w550236 S S')) := by
  have hle : (A.w199037 ℓ S).map t ⊔ (A.w199037 ℓ S').map t' ≤ A.w199037 ℓ (w373349 t S) :=
    sup_le (A.w536965 ℓ t S) ((A.w536965 ℓ t' S').trans ((A.w199037 ℓ).monotone h))
  have w424751 := w495410 S S' (w837720 ℚ t) (w837720 ℚ t')
  rw [inf_eq_left.2 (v750146.1 h)] at w424751
  rw [w546686, w546686, w546686, w178566, A.w789482, w495410, v569334, w443614, w443614, v450865,
    v719688, w424751, (A.pl ℓ).T.w961613, ← w924590.v817723, w182493, w182493, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, w924590.w190774]

theorem w048591 {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.w546686 ℓ t S = A.w546686 ℓ t' S') :
    A.v918804 t S = A.v918804 t' S' := by simp only [v918804, w868590, h]

theorem w037773 {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.w546686 ℓ t S = 0) : A.v918804 t S = 0 := by
  simp [v918804, w868590, h]

theorem w536047 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.v918804 t S = 0 :=
  w037773 fun ℓ => w299091 ℓ h S

def w990363 (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem w192152 (f g : Nat.Primes → ℝ≥0∞) : w990363 (fun ℓ => f ℓ + g ℓ) = w990363 f + w990363 g := by
  simp only [w990363, mul_add, ENNReal.tsum_add]

theorem w515138 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.w752167 t S = w990363 fun ℓ => A.w546686 ℓ t S := rfl

theorem w736496 (q : ℤ) : w990363 (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := w000981 q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem w005015 (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q

variable (d : v622112 A)
include d

theorem w434081 (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.v918804 t S + A.v918804 t' S' = (w990363 fun ℓ => A.w546686 ℓ t S + A.w546686 ℓ t' S').toReal := by
  rw [w192152, w604224 (d.summable t S hS), w604224 (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), w515138, w515138]

theorem w042175 {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.v968609 X) (hS : A.v968609 S) (hS' : A.v968609 S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.w546686 ℓ u X = A.w546686 ℓ t S + A.w546686 ℓ t' S') : A.v918804 u X = A.v918804 t S + A.v918804 t' S' := by
  rw [w434081 d hS hS', w604224 (d.summable u X hX), w515138, funext h]

theorem w146162 (hS : A.v968609 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.v918804 (q • t) S = A.v918804 t S + w322504.w553964 (w373349 t S) * Real.log |(q : ℝ)| := by
  rw [w604224 (d.summable _ S hS), w604224 (d.summable t S hS), w525198 hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (w322504.w847496 _) (w005015 q))]

theorem w178507 [DecidableEq κ] (hS : A.v968609 S) {t : Matrix κ ι ℤ} (ht : w373349 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.v918804 (p * t) S = A.v918804 t S + Real.log |(p.det : ℝ)| := by
  rw [w604224 (d.summable _ S hS), w604224 (d.summable t S hS), w515138, funext fun ℓ => w128237 ℓ hp ht,
    w192152, w736496, ← w515138, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (w005015 _)]

theorem w553196 (hS : A.v968609 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.v918804 (s * t) S + A.v918804 t (v569334 (s * t) S) = A.v918804 s (w373349 t S) + A.v918804 t S := by
  rw [w434081 d hS (w943417 _ hS), w434081 d (w807091 _ hS) hS]
  refine congrArg (fun f => (w990363 f).toReal) (funext fun ℓ => ?_)
  rw [← w084943, ← w228437]
  rfl

theorem w713460 (hS : A.v968609 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.w907786 S (q • t) = d.w907786 S t + w322504.w553964 (w373349 t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [v622112.w907786, v622112.w907786, w146162 d hS hq, w715016 hq' (w295454 q t), v933488 hq' (w295454 q t), add_assoc]

theorem w819844 {t t' : Matrix κ ι ℤ} (h : S ≤ v663963 (w837720 ℚ t - w837720 ℚ t') ⊥) : d.w907786 S t = d.w907786 S t' := by
  rw [v622112.w907786, v622112.w907786, w048591 fun ℓ => w643202 ℓ h, v569334, w349900 h, w373349, v094646 h]

theorem w064616 {t : Matrix κ ι ℤ} (h : w373349 t S = ⊥) : d.w907786 S t = 0 := by
  have w441061 : v569334 t S = S := inf_eq_left.2 (v750146.1 h.le)
  have w240723 : A.v918804 t S = 0 := w037773 fun ℓ => (A.pl ℓ).T.w644840 (by
    rw [show S.map (w837720 ℚ t) = ⊥ from h, w422231]
    exact bot_le)
  rw [v622112.w907786, w441061, h, w240723, w978364]
  ring

theorem w852024 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.w907786 S t = d.deg S - d.deg (w373349 t S) := by
  have h' : w837720 ℚ s * w837720 ℚ t = 1 := by rw [← v146168, h, v719688]
  rw [v622112.w907786, w536047 h, v569334, v751309 h', inf_bot_eq, w978364, sub_zero, add_zero]

theorem w006076 (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.w907786 (w550236 S S') (fromBlocks t 0 0 t') = d.w907786 S t + d.w907786 S' t' := by
  rw [v622112.w907786, w042175 d (w999643 hS hS') hS hS' fun ℓ => w370578 ℓ t t' S S', v569334, w373349,
    w969091, w578509, w264154, d.w530411 _ _ hS hS', d.w530411 _ _ (w943417 t hS) (w943417 t' hS'),
    d.w530411 _ _ (w807091 _ hS) (w807091 _ hS'), v622112.w907786, v622112.w907786]
  ring

theorem w885203 (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.v968609 S) (t : Matrix κ ι ℤ) :
    d.w907786 (v639631 e S) (t.submatrix f.symm e.symm) = d.w907786 S t := by
  have cast : w837720 ℚ (t.submatrix f.symm e.symm) = (w837720 ℚ t).submatrix f.symm e.symm := rfl
  rw [v622112.w907786, w048591 fun ℓ => w018713 ℓ e f t S, v569334, w373349, cast, w248944, w402409, d.reindex e _ hS,
    d.reindex e _ (w943417 t hS), d.reindex f _ (w807091 _ hS), v622112.w907786]

theorem w647656 (g : w354531 v642603) (hS : A.v968609 S) (t : Matrix κ ι ℤ) :
    d.w907786 ((A.act.hom g).app ι S) t = d.w907786 S t := by
  have w441061 : v569334 t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (v569334 t S) := by
    rw [v747052.Hom.w102243, (A.act.hom g).w884161, v747052.Hom.w696044]
  rw [v622112.w907786, w048591 fun ℓ => w655422 ℓ g t S, w441061, w373349, ← (A.act.hom g).w169061, d.act g _ hS,
    d.act g _ (w943417 t hS), d.act g _ (w807091 _ hS), v622112.w907786]

theorem w530591 [DecidableEq κ] (hS : A.v968609 S) {t : Matrix κ ι ℤ} (ht : w373349 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.w907786 S (p * t) = d.w907786 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (w837720 ℚ p).det := by
    rw [w837720, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have w102701 : w373349 (p * t) S = w373349 t S := by
    rw [w325085, ht]
    exact v747052.Sub.v554012 (Matrix.mul_nonsing_inv _ hu)
  have w441061 : v569334 (p * t) S = v569334 t S := by
    rw [v569334, v146168, ← v915491, v751309 (Matrix.nonsing_inv_mul _ hu)]
  rw [v622112.w907786, w102701, w441061, w178507 d hS ht hp, v622112.w907786, add_assoc]

theorem w808305 (hS : A.v968609 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.w907786 S (s * t) + d.w907786 (v569334 (s * t) S) t = d.w907786 S t + d.w907786 (w373349 t S) s := by
  have := w553196 d hS s t
  simp only [v622112.w907786, w650706, w228437, w325085]
  linarith

theorem w676713 [DecidableEq ι'] (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : w373349 t' S' ≤ w373349 t S) :
    d.w907786 (w550236 S S') (fromCols t t') = d.w907786 S t -
      d.w907786 (v569334 (fromCols t t') (w550236 S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hX := w999643 hS hS'
  have w240723 := w042175 d hS hX (w943417 _ hX) fun ℓ => w995423 ℓ h
  have w102701 : w373349 (fromCols t t') (w550236 S S') = w373349 t S := by
    rw [w373349, w443614, w182493, sup_eq_left.2 h]
  have w424751 : w373349 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (v569334 (fromCols t t') (w550236 S S')) = S' := by
    rw [w373349, v569334, w443614, w443614, v450865, v719688, w495410]
    exact inf_eq_left.2 (v750146.1 h)
  have w441061 : v569334 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (v569334 (fromCols t t') (w550236 S S')) =
      w550236 (v569334 t S) ⊥ := by
    rw [v569334, v569334, w443614, w443614, v450865, v719688, w191426]
  simp only [v622112.w907786, w102701, w424751, w441061]
  rw [d.w530411 _ _ hS hS', d.w530411 _ _ (w943417 t hS) w870049, w978364]
  linarith

end w748890
end w357961
