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
  have e := A.w178566 ℓ (t - t') S
  rw [show v569334 (t - t') S = S from inf_eq_left.2 (by rwa [v367423])] at e
  simp only [v746865.w546686]
  rw [v094646 h, v094646 (inf_eq_left.1 e.symm)]

private theorem w254898 {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : w373349 t' S' ≤ w373349 t S) :
    w373349 (fromCols t t') (w550236 S S') = w373349 t S := by
  simp only [v746865.w373349, w443614, v747052.Sub.w182493]
  exact sup_eq_left.2 h

private theorem w212924 [DecidableEq ι'] {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : w373349 t' S' ≤ w373349 t S) :
    w373349 (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (v569334 (fromCols t t') (w550236 S S')) = S' := by
  simp only [v746865.w373349, v746865.v569334, w443614, v450865, v719688, w495410]
  exact inf_eq_left.2 (v747052.Sub.v750146.1 h)

theorem w995423 [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : w373349 t' S' ≤ w373349 t S) :
    A.w546686 ℓ t S = A.w546686 ℓ (fromCols t t') (w550236 S S') +
      A.w546686 ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (v569334 (fromCols t t') (w550236 S S')) := by
  simp only [v746865.w546686, w254898 h, w212924 h]
  rw [A.w178566, A.w789482, w495410, v747052.Sub.w182493, (A.pl ℓ).T.w961613]
  have hle : v747052.Sub.map t (A.w199037 ℓ S) ⊔ v747052.Sub.map t' (A.w199037 ℓ S') ≤ A.w199037 ℓ (w373349 t S) :=
    sup_le (A.w536965 ℓ t S) ((A.w536965 ℓ t' S').trans ((A.w199037 ℓ).monotone h))
  rw [(A.pl ℓ).T.rel_add le_sup_left hle, sup_comm, (A.pl ℓ).T.rel_map]

theorem w048591 {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.w546686 ℓ t S = A.w546686 ℓ t' S') :
    A.v918804 t S = A.v918804 t' S' := by simp only [v746865.v918804, w868590, h]

theorem w037773 {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.w546686 ℓ t S = 0) : A.v918804 t S = 0 := by
  simp [v746865.v918804, w868590, h]

theorem w536047 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.v918804 t S = 0 :=
  w037773 fun ℓ => w299091 ℓ h S

def w990363 (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem w192152 (f g : Nat.Primes → ℝ≥0∞) : w990363 (fun ℓ => f ℓ + g ℓ) = w990363 f + w990363 g := by
  simp only [w990363, mul_add, ENNReal.tsum_add]

theorem w515138 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.w752167 t S = w990363 fun ℓ => A.w546686 ℓ t S := rfl

theorem w736496 (q : ℤ) : w990363 (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hs := w000981 q
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    hs.summable]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem w005015 (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| :=
  Real.log_abs (q : ℝ) ▸ Real.log_intCast_nonneg q

variable (d : v622112 A)
include d

theorem w434081 (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.v918804 t S + A.v918804 t' S' = (w990363 fun ℓ => A.w546686 ℓ t S + A.w546686 ℓ t' S').toReal := by
  have e : (w990363 fun ℓ => A.w546686 ℓ t S + A.w546686 ℓ t' S') = A.w752167 t S + A.w752167 t' S' :=
    w192152 _ _
  rw [e, ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), w604224 (d.summable t S hS),
    w604224 (d.summable t' S' hS')]

theorem w042175 {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.v968609 X) (hS : A.v968609 S) (hS' : A.v968609 S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.w546686 ℓ u X = A.w546686 ℓ t S + A.w546686 ℓ t' S') : A.v918804 u X = A.v918804 t S + A.v918804 t' S' := by
  rw [w434081 d hS hS', w604224 (d.summable u X hX), w515138]
  simp only [h]

theorem w146162 (hS : A.v968609 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.v918804 (q • t) S = A.v918804 t S + w322504.w553964 (w373349 t S) * Real.log |(q : ℝ)| := by
  have hlg : 0 ≤ w322504.w553964 (w373349 t S) * Real.log |(q : ℝ)| := mul_nonneg ENNReal.toReal_nonneg (w005015 q)
  rw [w604224 (d.summable (q • t) S hS), w525198 hq, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlg, w604224 (d.summable t S hS)]

theorem w178507 [DecidableEq κ] (hS : A.v968609 S) {t : Matrix κ ι ℤ} (ht : w373349 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.v918804 (p * t) S = A.v918804 t S + Real.log |(p.det : ℝ)| := by
  have e : (w990363 fun ℓ => A.w546686 ℓ (p * t) S) = A.w752167 t S + ENNReal.ofReal (Real.log |(p.det : ℝ)|) := by
    rw [w515138, ← w736496, ← w192152]
    exact congrArg w990363 (funext fun ℓ => w128237 ℓ hp ht)
  rw [w604224 (d.summable (p * t) S hS), w515138, e, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (w005015 _), w604224 (d.summable t S hS)]

theorem w553196 (hS : A.v968609 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.v918804 (s * t) S + A.v918804 t (v569334 (s * t) S) = A.v918804 s (w373349 t S) + A.v918804 t S := by
  have loc : ∀ ℓ, A.w546686 ℓ (s * t) S + A.w546686 ℓ t (v569334 (s * t) S) =
      A.w546686 ℓ s (w373349 t S) + A.w546686 ℓ t S := fun ℓ => by
    rw [← w084943 ℓ s t S, ← w228437]
    rfl
  rw [w434081 d hS (w943417 _ hS), w434081 d (w807091 _ hS) hS]
  simp only [loc]

theorem w713460 (hS : A.v968609 S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.w907786 S (q • t) = d.w907786 S t + w322504.w553964 (w373349 t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  unfold v622112.w907786
  rw [w715016 hq' (w295454 q t) S, v933488 hq' (w295454 q t) S, w146162 d hS hq t]
  ring

theorem w819844 {t t' : Matrix κ ι ℤ} (h : S ≤ v663963 (w837720 ℚ t - w837720 ℚ t') ⊥) : d.w907786 S t = d.w907786 S t' := by
  unfold v622112.w907786
  rw [show v569334 t S = v569334 t' S from w349900 h, show w373349 t S = w373349 t' S from v094646 h,
    w048591 fun ℓ => w643202 ℓ h]

theorem w064616 {t : Matrix κ ι ℤ} (h : w373349 t S = ⊥) : d.w907786 S t = 0 := by
  have hk : v569334 t S = S := inf_eq_left.2 (v747052.Sub.v750146.1 h.le)
  have ht : A.v918804 t S = 0 := w037773 fun ℓ =>
    (A.pl ℓ).T.w644840 (((congrArg (A.w199037 ℓ) h).trans (w422231 ℓ)).le.trans bot_le)
  unfold v622112.w907786
  rw [hk, h, ht, w978364 d]
  ring

theorem w852024 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.w907786 S t = d.deg S - d.deg (w373349 t S) := by
  have hk : v569334 t S = ⊥ := by
    simp only [v746865.v569334, v747052.Sub.v751309 (s := w837720 ℚ s) (by rw [← v146168, h, v719688]), inf_bot_eq]
  unfold v622112.w907786
  rw [hk, w978364 d, w536047 h]
  ring

theorem w006076 (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.w907786 (w550236 S S') (fromBlocks t 0 0 t') = d.w907786 S t + d.w907786 S' t' := by
  unfold v622112.w907786
  simp only [v746865.v569334, v746865.w373349, w969091, w578509, v747052.Sub.w264154]
  rw [d.w530411 _ _ hS hS', d.w530411 _ _ (w943417 _ hS) (w943417 _ hS'),
    d.w530411 _ _ (w807091 _ hS) (w807091 _ hS'),
    w042175 d (w999643 hS hS') hS hS' fun ℓ => w370578 ℓ t t' S S']
  ring

theorem w885203 (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.v968609 S) (t : Matrix κ ι ℤ) :
    d.w907786 (v639631 e S) (t.submatrix f.symm e.symm) = d.w907786 S t := by
  unfold v622112.w907786
  rw [show v569334 (t.submatrix f.symm e.symm) (v639631 e S) = v639631 e (v569334 t S) from w248944 e f (w837720 ℚ t) S,
    show w373349 (t.submatrix f.symm e.symm) (v639631 e S) = v639631 f (w373349 t S) from w402409 e f (w837720 ℚ t) S,
    d.reindex e S hS, d.reindex e _ (w943417 t hS), d.reindex f _ (w807091 _ hS),
    w048591 fun ℓ => w018713 ℓ e f t S]

theorem w647656 (g : w354531 v642603) (hS : A.v968609 S) (t : Matrix κ ι ℤ) :
    d.w907786 ((A.act.hom g).app ι S) t = d.w907786 S t := by
  have hk : v569334 t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (v569334 t S) := by
    simp only [v746865.v569334, v747052.Hom.w102243, v747052.Hom.w884161, v747052.Hom.w696044]
  have hi : w373349 t ((A.act.hom g).app ι S) = (A.act.hom g).app κ (w373349 t S) :=
    ((A.act.hom g).w169061 _ S).symm
  unfold v622112.w907786
  rw [hk, hi, d.act g S hS, d.act g _ (w943417 t hS), d.act g _ (w807091 _ hS),
    w048591 fun ℓ => w655422 ℓ g t S]

theorem w530591 [DecidableEq κ] (hS : A.v968609 S) {t : Matrix κ ι ℤ} (ht : w373349 t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.w907786 S (p * t) = d.w907786 S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (w837720 ℚ p).det := by
    rw [show (w837720 ℚ p).det = (p.det : ℚ) from ((Int.castRingHom ℚ).map_det p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have hk : v569334 (p * t) S = v569334 t S := by
    simp only [v746865.v569334, v146168, ← v747052.Sub.v915491, v747052.Sub.v751309 (Matrix.nonsing_inv_mul _ hu)]
  have hi : w373349 (p * t) S = w373349 t S := by
    rw [w325085, ht]
    exact v747052.Sub.v554012 (Matrix.mul_nonsing_inv _ hu)
  unfold v622112.w907786
  rw [hk, hi, w178507 d hS ht hp]
  ring

theorem w808305 (hS : A.v968609 S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.w907786 S (s * t) + d.w907786 (v569334 (s * t) S) t = d.w907786 S t + d.w907786 (w373349 t S) s := by
  unfold v622112.w907786
  rw [w650706, w228437, w325085]
  linarith [w553196 d hS s t]

theorem w676713 [DecidableEq ι'] (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : w373349 t' S' ≤ w373349 t S) :
    d.w907786 (w550236 S S') (fromCols t t') = d.w907786 S t -
      d.w907786 (v569334 (fromCols t t') (w550236 S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have w058584 : v569334 (fromCols (0 : Matrix ι' ι ℤ) 1) (v569334 (fromCols t t') (w550236 S S')) = w550236 (v569334 t S) ⊥ := by
    simp only [v746865.v569334, w443614, v450865, v719688, w191426]
  have e := w042175 d hS (w999643 hS hS') (w943417 _ (w999643 hS hS')) fun ℓ => w995423 ℓ h
  unfold v622112.w907786
  rw [w058584, w254898 h, w212924 h, d.w530411 _ _ hS hS', d.w530411 _ _ (w943417 t hS) (w870049), w978364 d]
  linarith

end w748890
end w357961
