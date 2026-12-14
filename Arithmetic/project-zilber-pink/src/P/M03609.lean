import P.M94571
import P.M33808
import P.M96533

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w632733.w779333
open Matrix MvPolynomial w581521.w632733.K
open W (w134706 v200799 w241030 v426578 v592540 v778588)
open w581521.w209888.w417231 (w615984)
variable {D : w063846} {M w d d' : ℕ} {S : Set (w295602 D.n ℝ)} {t f g : w295602 D.n ℝ → ℂ} {B B' V : ℝ}

variable (M w d S t f B) in
def v785579 : Prop := D.w387038 M (w * d) f ∧ ∀ y ∈ S, w134706 B (t y ^ d * f y)
theorem v785579.mono (h : v785579 M w d S t f B) (l : B ≤ B') : v785579 M w d S t f B' := ⟨h.1, fun y m => W.w249835.mono (h.2 y m) l⟩
theorem v785579.v480196 (h : v785579 M w d S t f B) : v785579 M w d S t (fun y => (-1) ^ 1 * f y) B :=
  ⟨w793679 _ h.1, fun y m => by rw [mul_left_comm]; exact W.w249835.w524161 (h.2 y m) 1⟩
theorem v785579.v227210 {ι : Type} [Fintype ι] {F : ι → w295602 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i, v785579 M w (a i) S t (F i) B) :
    v785579 M w (∑ i, a i) S t (fun y => ∏ i, F i y) (Fintype.card ι * B) :=
  ⟨by rw [Finset.mul_sum]; exact w951748 _ fun i _ => (h i).1, fun y m => by
    have := W.w249835.v227210 Finset.univ _ (fun _ => B) fun i _ => (h i).2 y m
    rwa [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this⟩
theorem v785579.pow (h : v785579 M w d S t f B) (n : ℕ) : v785579 M w (n * d) S t (fun y => f y ^ n) (n * B) :=
  ⟨by rw [mul_left_comm]; exact w638585 h.1 n, fun y m => by rw [pow_mul', ← mul_pow]; exact W.w249835.pow (h.2 y m) n⟩
theorem v785579.det {n : ℕ} {F : Fin n → Fin n → w295602 D.n ℝ → ℂ} (h : ∀ i j, v785579 M w d S t (F i j) B) :
    v785579 M w (n * d) S t (fun y => (of fun i j => F i j y).det) (n * (B + n)) := by
  refine ⟨?_, fun y m => ?_⟩
  · simp only [det_apply', of_apply]
    refine w249380 _ fun σ _ => w793679 _ ?_
    have := w951748 Finset.univ fun i _ => (h (σ i) i).1
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm] at this
  · have := W.w249835.det (t y ^ d • of fun i j => F i j y) fun i j => (h i j).2 y m
    rwa [det_smul, Fintype.card_fin, ← pow_mul'] at this
variable {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ}
variable (β f) in
def w324956 (y : w295602 D.n ℝ) : Fin (v426578 D + 1) → ℂ := Fin.cons (f y) fun i => v592540 D (β i) f y
variable (c : w688233 D β cd) {r Δ Q Z n : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (E : v200799 D M w z Δ) (w302158 : w241030 D M Q S)
  (ht : ∀ y ∈ S, t y ≠ 0 ∧ ∀ i, w134706 V (t y * z y i)) {Δ' : ℕ} (hΔ : Δ * M ^ D.n ^ 2 * w ^ v426578 D ≤ Δ')
  (w512847 : (v426578 D + 1) * (Δ' * (v426578 D + 1) ^ v426578 D * 1) ≤ Z) (hQ : w * Z ≤ Q) (w098575 : Z ≤ V) (en : v426578 D ≤ n)
  {I : Fin (v426578 D + 1) → Fin r} (hI : v778588 D β (fun x => z x ∘ I) D.y₀ ≠ 0)
include c E w302158 ht hΔ w512847 hQ w098575 en hI
omit hI in
theorem w263722 {v : w295602 D.n ℝ → Option (Fin (v426578 D + 1)) → ℂ} (w600593 : ∀ o, D.w387038 M (w * 1) (v · o)) (w573381 : ∀ y ∈ S, ∀ o, w134706 V (t y * v y o))
    (hI : v778588 D β (fun x i => v x (some i)) D.y₀ ≠ 0) (hw : D.w750543 (v778588 D β fun x i => v x (some i))) : ∃ d ≤ Z,
    ∃ p : Option (Fin (v426578 D + 1)) → w295602 D.n ℝ → ℂ, (∀ o, v785579 M w d S t (p o) (w747348 (n + 2) V)) ∧ (∃ y ∈ D.X, p none y ≠ 0) ∧
      ∀ y ∈ D.X, p none y • w324956 (v · none) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • w324956 (v · (some i)) β y := by
  classical
  obtain ⟨-, M0, -, w579066, -⟩ := E.pos
  have m0 := w964983.P.w350410 (D := D)
  have w942729 := c.w942729 E M0 w579066 (wt := 1) (u := v) w600593 w302158 hQ (B := V) (fun y m => ⟨t y, (ht y m).1, fun o => by
    rw [Pi.one_apply, pow_one]; exact w573381 y m o⟩) hΔ
  have e1 : (fun o : Option (Fin (v426578 D + 1)) => o.elim 1 fun _ => 1) = (1 : Option (Fin (v426578 D + 1)) → ℕ) := _root_.funext fun o => by cases o <;> rfl
  obtain ⟨F₀, a1, a2, -, a3⟩ := W.w438850.v655071 w942729.deg 1 X fun o => by rw [congrFun e1 o]; exact isWeightedHomogeneous_X ℂ 1 o
  rw [e1] at a2
  rw [aeval_X_left_apply] at a3
  have ex : ∃ δ, δ ≤ Z ∧ ∃ F : MvPolynomial (Option (Fin (v426578 D + 1))) ℂ, F ≠ 0 ∧ F.IsHomogeneous δ ∧
      ∀ y ∈ D.X, eval (v y) F = 0 := ⟨_, w512847, F₀, a1, a2, fun y hy => Polynomial.C_eq_zero.1
        ((mul_eq_zero.1 ((W.w438850.w356566 D.X 1 v a2 ⟨y, hy⟩).symm.trans (congrFun a3 ⟨y, hy⟩))).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))⟩
  obtain ⟨w517678, F, w887293, w583709, w658652⟩ := Nat.find_spec ex
  have w544947 := fun δ => Nat.find_min ex (m := δ)
  generalize Nat.find ex = δ at w517678 w583709 w544947
  obtain ⟨G, w586492, g1, g2⟩ := w618616 (S := S) (x := fun y => t y • v y) (s := n + 2)
    w573381 w887293 w583709 (fun y m => by rw [w615984 w583709, w658652 y (w302158.1 m), mul_zero]) ((Nat.cast_le.2 w517678).trans w098575)
    (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have w731638 := w302158.2 _ ((Nat.mul_le_mul_left w w517678).trans hQ) _ (w001615 (wt := 1) (u := v) w600593 g1) fun y m =>
    (mul_eq_zero.1 ((w615984 g1 (t y) (v y)).symm.trans (g2 y m).1)).resolve_left (pow_ne_zero _ (ht y m).1)
  have w548667 := fun o => w001615 (wt := 1) (u := v) w600593 (g1.pderiv (i := o))
  have w012213 := g1.sum_X_mul_pderiv
  have k : ∀ y ∈ D.X, eval (v y) (pderiv none G) • w324956 (v · none) β y =
      ∑ i, ((-1) ^ 1 * eval (v y) (pderiv (some i) G)) • w324956 (v · (some i)) β y := fun y hy => by
    simp only [pow_one, neg_one_mul, neg_smul, Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero]
    refine (Fintype.sum_option fun o => eval (v y) (pderiv o G) • w324956 (v · o) β y).symm.trans
      (_root_.funext fun a => (Finset.sum_apply _ _ _).trans (Fin.cases ?_ (fun a => ?_) a))
    · have := congrArg (eval (v y)) w012213
      rw [map_nsmul, w731638 y hy, smul_zero, map_sum] at this
      exact (Finset.sum_congr rfl fun o _ => by rw [map_mul, eval_X]; exact mul_comm _ _).trans this
    · exact (c.w650717 (u := v) (fun o => (w600593 o).1.1) G hy a).symm.trans ((c.w215410 (f := fun x => eval (v x) G) (g := fun _ => 0) w731638 hy a).trans
        (deriv_const (0 : ℂ) (0 : ℂ)))
  refine ⟨δ - 1, tsub_le_self.trans w517678, fun o y => eval (v y) (pderiv o G), fun o => ⟨w548667 o, fun y m => by
    rw [← w615984 g1.pderiv]; exact (g2 y m).2 o⟩, by_contra fun z0 => ?_, k⟩
  have d0 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨a, rfl⟩ : ∃ a, G = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 g1)⟩
    exact w586492 (by rw [(eval_C a).symm.trans (w731638 _ m0), map_zero])
  have w617143 : ∀ y ∈ D.X, eval (v y) (pderiv none G) = 0 := fun y hy => by_contra fun n => z0 ⟨y, hy, n⟩
  refine w586492 ((smul_eq_zero.1 (w012213.symm.trans (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (by_contra fun n =>
    w544947 (δ - 1) (by omega) ⟨tsub_le_self.trans w517678, _, n, g1.pderiv, ?_⟩)))).resolve_left d0)
  obtain _ | i := o
  · exact w617143
  refine (c.w979629 (w548667 _).1.1 hw fun y hy => mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => ?_)).resolve_right fun q => hI (q _ m0)
  have := k y hy
  rw [w617143 y hy, zero_smul] at this
  exact (mul_eq_zero.1 (congrFun (eq_zero_of_vecMul_eq_zero (M := of fun i => w324956 (v · (some i)) β y)
    (v := fun i => (-1) ^ 1 * eval (v y) (pderiv (some i) G)) n ((vecMul_eq_sum _ _).trans this.symm)) i)).resolve_left (by simp)

theorem row (hw : D.w750543 (v778588 D β fun x => z x ∘ I)) (j : Fin r) : ∃ d ≤ Z, ∃ p : Option (Fin (v426578 D + 1)) → w295602 D.n ℝ → ℂ, (∀ o, v785579 M w d S t (p o) (w747348 (n + 2) V)) ∧
    (∃ y ∈ D.X, p none y ≠ 0) ∧ ∀ y ∈ D.X, p none y • w324956 (z · j) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • w324956 (z · (I i)) β y :=
  w263722 c E w302158 ht hΔ w512847 hQ w098575 en (v := fun y o => z y (o.elim j I)) (fun o => by rw [mul_one]; exact E.w357546 _) (fun y m _ => (ht y m).2 _) hI hw

theorem v477196 (rZ : r ≤ Z) (eZ : v426578 D + 1 ≤ Z) (hw : ∀ J, D.w750543 (v778588 D β fun x => z x ∘ J)) : ∃ d ≤ Z * (Z * Z),
    ∃ G : (Fin (v426578 D + 1) → Fin r) → w295602 D.n ℝ → ℂ, (∀ J, v785579 M w d S t (G J) (V * (V * w747348 (n + 2) V + V))) ∧ (∃ y ∈ D.X, G I y ≠ 0) ∧
      ∀ J J', ∀ y ∈ D.X, G J y * v778588 D β (fun x => z x ∘ J') y = G J' y * v778588 D β (fun x => z x ∘ J) y := by
  classical
  choose d w517678 p p1 p2 w042049 using row c E w302158 ht hΔ w512847 hQ w098575 en hI (hw I)
  have w105420 : 0 ≤ V := Z.cast_nonneg.trans w098575
  have w277002 : 0 ≤ w747348 (n + 2) V := by unfold w747348; positivity
  have w951878 : ((v426578 D + 1 : ℕ) : ℝ) ≤ V := (Nat.cast_le.2 eZ).trans w098575
  obtain ⟨A, a1, a2⟩ : ∃ A : Fin r → Fin (v426578 D + 1) → w295602 D.n ℝ → ℂ, (∀ j i, v785579 M w (∑ j, d j) S t (A j i) (V * w747348 (n + 2) V)) ∧
      ∀ y ∈ D.X, ∀ j, (∏ j, p j none y) • w324956 (z · j) β y = ∑ i, A j i y • w324956 (z · (I i)) β y := by
    refine ⟨fun j i y => ∏ l, (if l = j then fun y => (-1) ^ 1 * p l (some i) y else p l none) y, fun j i => (v785579.v227210 fun l => by
      split_ifs; exacts [(p1 l _).v480196, p1 l _]).mono (mul_le_mul_of_nonneg_right (by
        rw [Fintype.card_fin]; exact (Nat.cast_le.2 rZ).trans w098575) w277002), fun y hy j => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, w042049 j y hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), if_pos rfl, smul_smul]
    exact congrArg (fun u => (u * _) • _) (Finset.prod_congr rfl fun l h => by rw [if_neg (Finset.ne_of_mem_erase h)])
  have w601798 := fun J : Fin (v426578 D + 1) → Fin r => v785579.det fun a i => a1 (J a) i
  have k : ∀ J : Fin (v426578 D + 1) → Fin r, ∀ y ∈ D.X, (∏ j, p j none y) ^ (v426578 D + 1) * v778588 D β (fun x => z x ∘ J) y =
      (of fun a i => A (J a) i y).det * v778588 D β (fun x => z x ∘ I) y := fun J y hy => by
    have : (∏ j, p j none y) • (of fun a => w324956 (z · (J a)) β y) = (of fun a i => A (J a) i y) * of fun i => w324956 (z · (I i)) β y :=
      Matrix.ext fun a b => (congrFun (a2 y hy (J a)) b).trans (Finset.sum_apply _ _ _)
    have := congrArg det this
    rwa [det_smul, det_mul, Fintype.card_fin] at this
  refine ⟨_, Nat.mul_le_mul eZ ((Finset.sum_le_card_nsmul _ _ Z fun j _ => w517678 j).trans (by
    rw [Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right Z rZ)), _, fun J => (w601798 J).mono (by gcongr), ?_,
      fun J J' y hy => sub_eq_zero.1 ((c.w979629 (f := fun y => (of fun a i => A (J a) i y).det * v778588 D β (fun x => z x ∘ J') y -
        (of fun a i => A (J' a) i y).det * v778588 D β (fun x => z x ∘ J) y) ((v549765 D).sub_mem ((v549765 D).mul_mem (w601798 J).1.1.1 (hw J'))
          ((v549765 D).mul_mem (w601798 J').1.1.1 (hw J))) (hw I) fun y hy => by
            linear_combination v778588 D β (fun x => z x ∘ J) y * k J' y hy - v778588 D β (fun x => z x ∘ J') y * k J y hy).resolve_right
              (fun q => hI (q _ w964983.P.w350410)) y hy)⟩
  obtain ⟨y, hy, v⟩ := c.w806244 (fun o : Option (Fin r) => o.elim (v778588 D β fun x => z x ∘ I) fun j => p j none) fun o => by
    cases o; exacts [hw I, (p1 _ _).1.1.1]
  exact ⟨y, hy, left_ne_zero_of_mul ((k I y hy).symm.trans_ne (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ q =>
    let ⟨x, hx, n⟩ := p2 j; n (v (some j) q x hx))) fun q => hI (v none q _ w964983.P.w350410)))⟩

end w581521.w632733.w779333
