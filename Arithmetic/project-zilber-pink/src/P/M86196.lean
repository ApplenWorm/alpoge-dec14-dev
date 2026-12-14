import P.M73138
import P.M21248
import P.M50720
import P.M87200
import P.M39543

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w599789
open MvPolynomial w581521.Z w399838.w293061 w810138.w250134.w036596
open w299695 (E w633640 w579519)
open w810138.w250134 (w418758 w059768 w047994 w260135 w645496 Indep)
open w810138.F (w340002)
variable {σ ι τ : Type} {T : σ → ℂ} {a z : ℂ} {R Y : ℕ}

def w196953 (T : σ → ℂ) (a : ℂ) (Y : ℕ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ w943200 T c Y ∧ w943200 T (c * a) Y
theorem v099498 (hY : w299695.w524132 Y) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ Y) (h : ∀ k, w418758 (q.coeff k) Y (2 ^ Y))
    (e : q.eval₂ (w059768 T) a = 0) (n : q.map (w059768 T) ≠ 0) : w196953 T a (E 1 Y) := by
  induction c : q.support.card using Nat.strong_induction_on generalizing q with | _ m ih =>
  by_cases l : w059768 T q.leadingCoeff = 0
  · have u : q.eraseLead.map (w059768 T) = q.map (w059768 T) := Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.eraseLead_coeff]
      split_ifs with o
      exacts [(map_zero _).trans (o ▸ l.symm), rfl]
    refine ih _ (c ▸ Polynomial.eraseLead_support_card_lt fun o => n (by simp [o]))
      (Polynomial.eraseLead_natDegree_le_aux.trans d) (fun k => ?_) (by rw [← Polynomial.eval_map, u, Polynomial.eval_map, e]) (u ▸ n) rfl
    rw [Polynomial.eraseLead_coeff]
    split_ifs
    exacts [w595830, h k]
  · exact ⟨_, l, (w919289 hY (h _)).up 1, lead hY d h e⟩
theorem w196953.mono {Y' : ℕ} (h : w196953 T a Y) (l : Y ≤ Y') : w196953 T a Y' := h.imp fun _ h => ⟨h.1, h.2.1.mono l, h.2.2.mono l⟩
theorem w557852 (hY : w299695.w524132 Y) (h : w123946 Y a) : w196953 T a (E 1 Y) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  have u : (w059768 T).comp C = algebraMap ℤ ℂ := RingHom.ext_int _ _
  refine v099498 hY (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => ?_) (by rw [Polynomial.eval₂_map, u]; exact e) ?_
  · rw [Polynomial.coeff_map]
    exact w177536 (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k)))
  · rwa [Polynomial.map_map, u, Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int]
theorem v847465 (t : ℂ) (Q : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ Q).map (w059768 T)).eval t = aeval (fun o : Option σ => o.elim t T) Q := by
  rw [Polynomial.eval_map, (w891315.opt _ _ Q).1]
  simp [w059768]
theorem v717013 (w042049 : w645496) (n : ℕ) {Q : MvPolynomial (Option σ) ℤ} {B : ℝ} (h : w418758 Q Y B) (b : 0 ≤ B)
    (d : ((optionEquivLeft ℤ σ Q).map (w059768 T)).natDegree ≤ n) (u : (optionEquivLeft ℤ σ Q).map (w059768 T) ≠ 0)
    (e : aeval (fun o : Option σ => o.elim z T) Q = 0) : ∃ Q : MvPolynomial (Option σ) ℤ, w418758 Q Y (2 ^ (n * Y) * B) ∧
      aeval (fun o : Option σ => o.elim z T) Q = 0 ∧ aeval (fun o : Option σ => o.elim z T) (pderiv none Q) ≠ 0 := by
  induction n generalizing Q B with
  | zero => exact absurd d (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((v847465 z Q).trans e))).not_ge
  | succ n ih =>
    have l := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((v847465 z Q).trans e))
    by_cases o : aeval (fun o : Option σ => o.elim z T) (pderiv none Q) = 0
    · have v : (optionEquivLeft ℤ σ (pderiv none Q)).map (w059768 T) = ((optionEquivLeft ℤ σ Q).map (w059768 T)).derivative := by
        rw [Polynomial.derivative_map, (w891315.opt (w059768 T) z Q).2]
      rw [add_one_mul, pow_add, mul_assoc]
      exact ih ((w042049 _ Q Y B none).1 h) (by positivity) (v ▸ Nat.le_of_lt_succ ((Polynomial.natDegree_derivative_lt l.ne').trans_le d))
        (v ▸ mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero l.ne') o
    · exact ⟨Q, h.mono le_rfl (le_mul_of_one_le_left b (w755410 _)), e, o⟩
variable [Fintype σ] [Fintype ι] [Fintype τ]
theorem den (hY : w299695.w524132 Y) (c : Fintype.card τ ≤ Y) {u : τ → ℂ} (h : ∀ i, w196953 T (u i) Y) :
    ∃ Δ : ℂ, Δ ≠ 0 ∧ ∀ o : Option τ, w943200 T (o.elim Δ fun i => Δ * u i) (E 2 Y) := by
  classical
  choose f w085608 f1 f2 using h
  have p (s : Finset τ) : w943200 T (∏ i ∈ s, f i) (E 1 Y) := by
    simpa using (w919289 (T := f) hY (w172116 (w791833 s fun i _ => w913296 i) ((mul_one _).trans_le (s.card_le_univ.trans c)))).v159054 hY c f1
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => w085608 i, fun o => ?_⟩
  rcases o with _ | i
  · exact (p _).up 1
  · rw [Option.elim_some, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact (p _).mul (hY.E 1) ((f2 i).up 1)
theorem v485831 (g : w299695.w524132 R) (c : Fintype.card ι ≤ R) {x : ι → ℂ} (hx : ∀ i, w196953 T (x i) (E 2 R)) {P : MvPolynomial (ι ⊕ Unit) ℂ}
    (p : w399838.v071449 R P) (e : eval (Sum.elim x fun _ => z) P = 0) {t : ℂ} (n : eval (Sum.elim x fun _ => t) P ≠ 0) : w196953 T z (E 5 R) := by
  classical
  have s : P.support.card ≤ (R + 1) ^ (R + 1) := (K.w669762.v928440 p.1).trans (Nat.pow_le_pow_right (by omega) (by simpa))
  have c' : Fintype.card (Option (ι ⊕ P.support)) ≤ E 1 R :=
    le_trans (b := R + (R + 1) ^ (R + 1) + 1) (by simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]; omega) (v357555 g)
  obtain ⟨Δ, w024994, h⟩ := den (T := T) (g.E 2) (((Fintype.card_option.ge.trans' (Nat.le_succ _)).trans c').trans (w633640 1 _))
    (u := Sum.elim x fun m : P.support => P.coeff m) (Sum.forall.2 ⟨hx, fun m => (w557852 g (p.2 m)).mono (w633640 1 _)⟩)
  have d (m : P.support) : ∑ j, m.1 (.inl j) + m.1 (.inr ()) ≤ R := by
    have := (le_totalDegree m.2).trans p.1
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at this
  let q : Polynomial (MvPolynomial (Option (ι ⊕ P.support)) ℤ) := ∑ m : P.support, Polynomial.monomial (m.1 (.inr ()))
    (X (some (.inr m)) * X none ^ (R - ∑ j, m.1 (.inl j)) * ∏ j, X (some (.inl j)) ^ m.1 (.inl j))
  have v (t : ℂ) : q.eval₂ (w059768 fun o => o.elim Δ fun i => Δ * Sum.elim x (fun m : P.support => P.coeff m) i) t =
      Δ ^ (R + 1) * eval (Sum.elim x fun _ => t) P := by
    rw [Polynomial.eval₂_finsetSum, eval_eq', ← Finset.sum_coe_sort P.support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans (d m))
    rw [Polynomial.eval₂_monomial, Nat.sub_eq_of_eq_add' hr, show Δ ^ (R + 1) = _ from congrArg (fun n => Δ ^ (n + 1)) hr]
    simp only [w059768, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_prod, aeval_X, Option.elim_some, Option.elim_none,
      Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_sum_type,
      Fintype.sum_unique]
    ring
  obtain ⟨b, w277002, w747348, w583709⟩ := v099498 (g.E 1) (q := q) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_monomial_le _).trans (((Nat.le_add_left _ _).trans (d m)).trans (w633640 1 R))) (fun k => by
      rw [Polynomial.finsetSum_coeff]
      refine w172116 (w530893 (X := (R + 1) ^ (R + 1)) (Y := 1 + R + R * R) (fun m _ => ?_)
        ((Fintype.card_coe _).trans_le (s.trans Nat.lt_two_pow_self.le))) (v357555 g)
      rw [Polynomial.coeff_monomial]
      split_ifs
      · exact w234773 (w234773 (w913296 _) (w172116 (w585800 (w913296 _) _) (by omega))) (w172116 (w791833 (Y := R) _ fun j _ =>
          w172116 (w585800 (w913296 _) _) ((mul_one _).trans_le ((Finset.single_le_sum (f := fun j => m.1 (.inl j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_right _ _).trans (d m))))) (Nat.mul_le_mul_right _ c))
      · exact w595830) ((v z).trans (by rw [e, mul_zero])) fun o => mul_ne_zero (pow_ne_zero _ w024994) n (by
        rw [← v, ← Polynomial.eval_map, o, Polynomial.eval_zero])
  exact ⟨b, w277002, (w747348.up 2).v159054 (g.E 4) (c'.trans (w633640 3 _)) h, (w583709.up 2).v159054 (g.E 4) (c'.trans (w633640 3 _)) h⟩
theorem w065145 (p1 : w047994) (p2 : w260135) (g : w299695.w524132 R) {s : ℕ} (c : s ≤ R) {w : Fin s → ℂ} (h : w647678 R w z) : w196953 w z (E 2 R) := by
  obtain ⟨Q, a, b, d⟩ := h
  obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
  refine v099498 (g.E 1) (q := optionEquivLeft ℤ _ Q) (((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _)).trans
    (a1.trans (w633640 1 R))) (fun k => (p2 _ _ R (2 ^ R) ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => by
      rw [optionEquivLeft_coeff_coeff]; exact a2 _).mono (w633640 1 R) ?_) (by rw [← Polynomial.eval_map, v847465, b]) fun o => d ?_
  · rw [Fintype.card_fin]
    exact_mod_cast (v357555 g (a := (R + 1) ^ s * 2 ^ R)).trans Nat.lt_two_pow_self.le
  · rw [← v847465, ← (w891315.opt (w059768 w) z Q).2, ← Polynomial.derivative_map, o, Polynomial.derivative_zero, Polynomial.eval_zero]
theorem w911472 (w042049 : w645496) (g : w299695.w524132 Y) {s : ℕ} {w : Fin s → ℂ} (i : AlgebraicIndependent ℚ w) (h : w196953 w z Y) : w647678 (E 4 Y) w z := by
  obtain ⟨b, w277002, w747348, w583709⟩ := h
  obtain ⟨F, w042989, w459039, w367924⟩ := v375454 g {b} (by have := w069654 g; simp only [Finset.card_singleton]; omega) (by simpa)
  obtain ⟨p, ⟨m, d, k⟩, e⟩ : w943200 w _ (E 3 Y) := (w367924 b (Finset.mem_singleton_self b)).mul (g.E 2) (w583709.up 2)
  rw [← mul_assoc, div_mul_cancel₀ _ w277002] at e
  replace w459039 : w418758 F (E 3 Y) (2 ^ E 3 Y) := w172116 w459039 (w633640 2 _)
  have g' := g.E 3
  change w647678 (E 1 (E 3 Y)) w z
  generalize E 3 Y = Z at d k w459039 g' ⊢
  have w085608 : w059768 w F ≠ 0 := fun o => w042989 (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ ℚ).injective_int) F o)
  let Q : MvPolynomial (Option (Fin s)) ℤ := ∑ j ∈ Finset.range (p.natDegree + 1), rename some (p.coeff j) * (rename some F * X none) ^ j
  have v : (optionEquivLeft ℤ _ Q).map (w059768 w) = (p.map (w059768 w)).comp (Polynomial.C (w059768 w F) * Polynomial.X) := Polynomial.funext fun t => by
    rw [v847465, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simp [Q, w059768, aeval_rename, Function.comp_def]
  obtain ⟨Q', h⟩ := v717013 (T := w) (z := z) w042049 Z (Q := Q) (w530893 (X := Z) (Y := Z + Z * (Z + 1)) (fun j hj => w234773 (w807417 _ (k j))
    (w172116 (w585800 (w234773 (w807417 _ w459039) (w913296 _)) j) (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 hj).trans d))))
    ((Finset.card_range _).trans_le (d.trans_lt Nat.lt_two_pow_self))) (by positivity)
    (by rw [v, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ w085608, mul_one]; exact Polynomial.natDegree_map_le.trans d)
    (by rw [v, Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero w085608)]; exact (m.map _).ne_zero)
    (by rw [← v847465, v, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e])
  exact ⟨Q', h.1.mono (v357555 g') ((pow_add _ _ _).ge.trans (v847862 (v357555 g'))), h.2⟩
theorem w862728 (p1 : w047994) (p2 : w260135) (w042049 : w645496) : w335149 fun η I R => ∀ z : ℂ, w816339 ℂ R η z → w647678 (A 3 R) (η ∘ I) z := fun s κ _ η I R g n h z r => by
  obtain ⟨P, p, e, t, u⟩ := r ()
  have v (t : ℂ) : eval (Sum.elim (fun i : κ × Unit => η i.1) fun _ : Unit => t) P = ev (η, t) P :=
    congrArg (eval · P) (funext fun i => by cases i <;> rfl)
  have c : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective _ h.1.injective.of_comp).trans n)
  exact (w911472 w042049 (w299695.w524132.E g 5) h.1 (v485831 g (by simpa) (fun i : κ × Unit => w065145 p1 p2 g c (h.2 i.1)) p ((v z).trans e)
    ((v t).trans_ne u))).mono ((w579519 4 5 R).trans_le (w986238 9 R g (v357555 g)))
theorem w708151 (p1 : w047994) (p2 : w260135) (w042049 : w645496) : w135584 := fun s κ _ η I R g n h z r =>
  (w862728 p1 p2 w042049 s κ η I R g n h z r).mono (w599283 (by omega) R)

omit [Fintype ι] in
theorem lift {P : MvPolynomial ι ℂ} (h : w399838.v071449 R P) : ∃ P' : MvPolynomial ι w340002, ∀ x, aeval x P' = eval x P := by
  obtain ⟨P, rfl⟩ : P ∈ (MvPolynomial.map (algebraMap w340002 ℂ)).range := mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    obtain ⟨p, p0, -, -, e⟩ := h.2 m
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨p, p0, e⟩)⟩, rfl⟩
  exact ⟨P, fun x => (aeval_map_algebraMap ℂ x P).symm⟩
theorem w378746 {α : Type} [v405338 ℂ α] (g : w524132 R) (n : v811181 ℂ α ≤ R) (k : ℕ) {f f' : α → ℂ} (h : w704041 ℂ (A k R) f) (h' : w704041 ℂ (A k R) f') :
    (w704041 ℂ (A (k + 1) R) fun a => f a + f' a) ∧ w704041 ℂ (A (k + 1) R) fun a => f a * f' a := by
  have l := Z.w214441 k R
  rw [w160126]
  simpa using (K.P.w455305 ℂ α α _ (w367014 g l) (n.trans l) (n.trans l)).2.2.2.2.2.1 Bool Finset.univ (cond · f f')
    (K.P.v224196 (w367014 g l) (k := 2)) fun i _ => by cases i; exacts [h', h]
theorem w698839 (p1 : w047994) (p2 : w260135) (w042049 : w645496) (sp : w422527) : w512857 := fun s κ _ η I R g n h x hx ind P Q p q => by
  obtain ⟨P', e⟩ := lift p
  obtain ⟨Q', e'⟩ := lift q
  have v (y : κ → ℂ) : aeval y (rename Prod.fst (P' - Q')) = ev y P - ev y Q := by rw [aeval_rename, map_sub, e, e']; rfl
  refine ⟨fun a => by_contra fun b => ?_, fun a => sub_eq_zero.1 ((v x).symm.trans (w853200.1 hx _ ((v η).trans (sub_eq_zero.2 a))))⟩
  have l : R < A 1 R := lt_ack_right 6 R
  have g' := w367014 g l.le
  have n0 : v811181 ℂ (κ → ℂ) ≤ R := (show Fintype.card (κ × Unit) = _ by simp).trans_le n
  have n1 : v811181 ℂ ((κ → ℂ) × ℂ) ≤ A 1 R := (Fintype.card_sum (α := κ × Unit) (β := Unit)).trans_le (n0.trans_lt l)
  obtain ⟨-, f1, f2, -⟩ := K.P.w455305 ℂ (κ → ℂ) ℂ _ g' (n0.trans l.le) (K.P.v224196 g' (k := 1))
  have w207706 (P) (p : w399838.v071449 R P) : w704041 ℂ (A 1 (A 1 R)) fun a : (κ → ℂ) × ℂ => ev a.1 P :=
    (K.P.w455305 ℂ _ _ _ g' n1 (n0.trans l.le)).2.2.2.2.1 ℂ _ (ev · P) f1 fun _ => ⟨P, w456392 p l.le, fun _ => rfl⟩
  have w816711 : w704041 ℂ (A 1 R) fun _ : (κ → ℂ) × ℂ => (-1 : ℂ) := K.P.w220534 fun _ => K.P.w962425 (z := (-1 : ℂ)) g' 1 (by omega) (by norm_num)
  obtain ⟨G, w979360, G2⟩ := (w378746 g' n1 3 (w378746 g' n1 2 (w378746 g' n1 1 (K.P.mono f2 (Z.w214441 1 _)) (w207706 P p)).2 (K.P.mono w816711 (Z.w214441 2 _))).1
    (K.P.mono (w378746 g' n1 1 (w378746 g' n1 0 w816711 f2).2 (w207706 Q q)).2 (w599283 (by omega) _))).1 ()
  have w792351 (t : ℂ) : ev (η, t) G = t * (ev η P - ev η Q) - 1 := (G2 _).symm.trans (by
    change t * ev η P + -1 + -1 * t * ev η Q = _
    ring)
  have i := inv_mul_cancel₀ (sub_ne_zero.2 b : ev η P - ev η Q ≠ 0)
  have w924829 := Z.w214441 5 R
  have w412565 := l.trans_le (w599283 (show 1 ≤ 8 by omega) R)
  obtain ⟨y, hy, rfl⟩ := sp s (Option κ) (·.elim (ev η P - ev η Q)⁻¹ η) (some ∘ I) (A 8 R) (w367014 g w412565.le)
    (Fintype.card_option.trans_le (n.trans_lt w412565)) ⟨h.1, Option.forall.2 ⟨w541192 3 5 R ▸ w862728 p1 p2 w042049 s κ η I _ (w367014 g w924829) (n.trans w924829)
      (h.mono w924829) _ fun _ => ⟨G, w541192 4 1 R ▸ w979360, (w792351 _).trans (sub_eq_zero.2 i), 0, (w792351 0).trans_ne (by simp)⟩,
      fun j => (h.2 j).mono w412565.le⟩⟩ κ some I rfl x hx (w160126 8 R ▸ ind)
  have := w853200.1 hy (X none * rename some (rename Prod.fst (P' - Q')) - 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_rename, v, map_one]; exact sub_eq_zero.2 i)
  rw [map_sub, map_mul, aeval_rename, v, sub_eq_zero.2 (show ev (y ∘ some) P = ev (y ∘ some) Q from a)] at this
  simp at this

end w399838.Z.w599789
