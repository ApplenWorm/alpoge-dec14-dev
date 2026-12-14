import P.M42450
import P.M93313
import P.M11271
import P.M65531
import P.M02019
import P.M79556

set_option autoImplicit false
noncomputable section
namespace w175273.w574571
open MvPolynomial Height w581521 w581521.Z.v080436 w581521.Z.w117227 IntermediateField
open w810138.F (v343061)
open w228282.w642562 (w870640 w022064 ht w337852 v019152 w552000)
open w228282.w642562.w231710 (w877789 w307508 w422056 w100778)
open w399838 (A w123946 v071449 w816339 v405338 w524132 w265480 w733626 w224615 v080436)
open w399838.w693945 (v381367 w220534 ad v665522 w857491)
section
variable {k : w870640} [NumberField k] {ι : Type} {s : Finset ι} {H : ℝ} {b : ℕ} {x : k}
theorem w111191 {f : ι → k} (h : ∀ i ∈ s, w877789 (f i) ≤ H) : w877789 (∑ i ∈ s, f i) ≤ s.card * (1 + H) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w877789]
  | insert a s n ih =>
    rw [Finset.sum_insert n, Finset.card_insert_of_notMem n, Nat.cast_succ]
    linarith [w382738 (f a) (∑ i ∈ s, f i), h a (Finset.mem_insert_self _ _), ih fun i m => h i (Finset.mem_insert_of_mem m),
      Real.log_two_lt_d9]
theorem w721555 {w : ι → k} (e : ι → ℕ) (h : ∀ i, w877789 (w i) ≤ H) : w877789 (∏ i ∈ s, w i ^ e i) ≤ (∑ i ∈ s, e i : ℕ) * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w877789]
  | insert a s n ih =>
    rw [Finset.prod_insert n, Finset.sum_insert n, Nat.cast_add, add_mul]
    refine (w296455 _ _).trans (add_le_add ?_ ih)
    rw [w877789, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _)
theorem w985149 {f : Polynomial k} (w085608 : f ≠ 0) (e : f.eval x = 0) (d : f.natDegree ≤ b) (h : ∀ i, w877789 (f.coeff i) ≤ H) :
    w877789 x ≤ b * (1 + 2 * H) := by
  have H0 := (w307508 _).trans (h 0)
  have a : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 w085608
  rw [Polynomial.eval_eq_sum_range] at e
  generalize f.natDegree = n at a e d
  cases n with
  | zero => exact (a (by simpa using e)).elim
  | succ n =>
    have := div_le_div_of_nonneg_right (w228282.w642562.K.w525377 (x := x) (n := n) (c := fun i => f.coeff i / f.coeff (n + 1)) (by
      rw [Finset.sum_range_succ] at e
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_neg_of_add_eq_zero_left e, neg_div, mul_div_cancel_left₀ _ a, neg_add_cancel])) (v597811 (k := k)).le
    rw [add_div, mul_div_cancel_right₀ _ v597811.ne', Finset.sum_div] at this
    refine (this.trans (add_le_add (mul_le_of_le_one_right n.cast_nonneg (by linarith [Real.log_two_lt_d9]))
      (Finset.sum_le_card_nsmul _ _ (H + H) fun i _ => (w510839 _ _).trans (add_le_add (h _) (h _))))).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) (by linarith)))
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
    linarith
theorem w015237 {n : ℤ} (h : |n| ≤ b) : w877789 (n : k) ≤ b := by
  have a : ∀ m : ℕ, w877789 (m : k) ≤ m := fun m => by
    simpa using w111191 (k := k) (s := Finset.range m) (f := fun _ => 1) (H := 0) fun _ _ => by simp [w877789]
  refine le_trans ?_ ((a n.natAbs).trans (Nat.cast_le.2 (Nat.cast_le.1 ((Int.natCast_natAbs n).trans_le h))))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [w877789, logHeight₁_neg]
theorem w111821 (h : w123946 b (x : ℂ)) : w877789 x ≤ b * (1 + 2 * b) := by
  obtain ⟨P, p, d, c, e⟩ := h
  exact w985149 ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ k) Int.cast_injective).2 p) ((Polynomial.eval_map_algebraMap _ _).trans
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x P).symm.trans e))) (Polynomial.natDegree_map_le.trans d)
    fun i => by rw [Polynomial.coeff_map]; exact w015237 (c i)
theorem w214628 [Fintype ι] (w942729 : ∀ z : ℂ, w123946 b z → z ∈ k) {w : ι → k} (c : Fintype.card ι ≤ b) (H0 : 0 ≤ H) (hw : ∀ i, w877789 (w i) ≤ H)
    (h : w816339 ℂ b (fun i => (w i : ℂ)) (x : ℂ)) : w877789 x ≤ (b * (1 + 2 * ((b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b)))) : ℕ) * (H + 1) := by
  classical
  have q : ∀ t : ℂ, v405338.e (K := ℂ) ((fun i => (w i : ℂ)), t) = Sum.elim (fun i : ι × Unit => (w i.1 : ℂ)) fun _ : Unit => t := fun t =>
    funext (by rintro (i | ⟨⟩) <;> rfl)
  obtain ⟨P, ⟨d, p⟩, e, t, n⟩ : ∃ P : MvPolynomial (ι × Unit ⊕ Unit) ℂ, v071449 b P ∧ eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => x) P = 0 ∧
      ∃ t, eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P ≠ 0 := (h ()).imp fun P u =>
    ⟨u.1, (congrArg (eval · P) (q x)).symm.trans u.2.1, u.2.2.imp fun t v => (congrArg (eval · P) (q t)).symm.trans_ne v⟩
  have dg : ∀ m ∈ P.support, ∑ i, m (.inl i) + m (.inr ()) ≤ b := fun m u => by
    have := (le_totalDegree u).trans d
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique fun a : Unit => m (.inr a)] at this
  obtain ⟨f, hf⟩ : ∃ f : Polynomial k, f = ∑ m ∈ P.support,
    Polynomial.monomial (m (.inr ())) (⟨P.coeff m, w942729 _ (p m)⟩ * ∏ i, w i.1 ^ m (.inl i)) := ⟨_, rfl⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t f = eval (Sum.elim (fun i => (w i.1 : ℂ)) fun _ => t) P := fun t => by
    rw [hf, map_sum, eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Polynomial.aeval_monomial, Fintype.prod_sum_type, Fintype.prod_unique, map_mul, map_prod, map_pow, mul_assoc]
    rfl
  have N : (P.support.card : ℝ) ≤ (b + 1) ^ (b + 1) := by
    exact_mod_cast (w399838.w419881.w399777 d).trans (Nat.pow_le_pow_right b.succ_pos (by simpa using c))
  refine (w985149 (f := f) (b := b) (H := (b + 1) ^ (b + 1) * (1 + (b * (1 + 2 * b) + b * H))) (fun z => n (by rw [← ev, z, map_zero]))
    ((map_eq_zero (algebraMap k ℂ)).1 ((Polynomial.aeval_algebraMap_apply ℂ x f).symm.trans ((ev x).trans e)))
    (hf ▸ Polynomial.natDegree_sum_le_of_forall_le _ _ fun m u => (Polynomial.natDegree_monomial_le _).trans (le_add_self.trans (dg m u)))
    fun i => ?_).trans ?_
  · rw [hf, Polynomial.finset_sum_coeff]
    refine (w111191 fun m u => ?_).trans (mul_le_mul_of_nonneg_right N (by positivity))
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact (w296455 _ _).trans (add_le_add (w111821 (p m)) ((w721555 _ fun i => hw _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_self_add.trans (dg m u))) H0)))
    · exact le_of_eq_of_le (by simp [w877789]) (by positivity : (0 : ℝ) ≤ _)
  push_cast
  have : (0 : ℝ) ≤ b * (H + 2 * ((b + 1) ^ (b + 1) * ((1 + b * (1 + 2 * b)) * H + b))) := by positivity
  generalize ((b : ℝ) + 1) ^ (b + 1) = N at this ⊢
  linarith
end
theorem v511997 {O : ValuationSubring ℂ} (h : ¬ ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) {N : ℕ} (n : 0 < N) : O.valuation (N : ℂ) = 1 := by
  induction N using induction_on_primes with
  | zero => exact n.false.elim
  | one => rw [Nat.cast_one, map_one]
  | prime_mul p a q ih => rw [Nat.cast_mul, map_mul, ih (Nat.pos_of_mul_pos_left n), mul_one,
      ((O.valuation_le_one_iff _).2 (natCast_mem O p)).eq_of_not_lt fun u => h ⟨p, q, u⟩]
attribute [local irreducible] A
open w399838.Z w399838.Z.w536213 in
theorem w863752 {F : ℕ → ℕ} {S : w911996} (g : w265480 F) (nm : w399838.w451509 F S) (red : w399838.w883958 F) {D : w063846} {M R : ℕ} (sd : w224615 D R) (l : v080436 M R) :
    w016176 (S.C D) (F (F R)) M fun _ : Fin (0 + 1) => 1 := by
  have le : ∀ R, R ≤ F R := fun R => (v381367 le_rfl).trans (g.le R)
  have s2 := w892406 sd (le R)
  have l' : v080436 M (F R) := ⟨l.1, l.2.1, l.2.2.trans (le _)⟩
  have w166225 : v080436 3 R := ⟨three_pos, dvd_rfl, w399838.K.P.v224196 sd.1⟩
  have z0 : ∀ {R}, w224615 D R → w399838.w436018 ℝ R (0 : w295602 D.n ℝ) := fun s _ => w399838.w060607.w031921 (w399838.K.P.v224196 s.1)
  have w830720 := nm.nm D M _ sd l
  have w074350 := nm.nm D 3 _ sd w166225
  obtain ⟨k', -, -, -, w605472, -⟩ := w830720.bs
  have dq : H.w802580 D 1 1 := ⟨w597340, fun i j => by rw [Matrix.one_apply]; split_ifs <;> rfl⟩
  refine ⟨⟨⟨l.1, ⟨1, l.2.1, fun _ => ⟨dq, by rwa [inv_one]⟩⟩, fun _ γ u => ⟨γ, w912113 l.2.1 u, by rw [one_mul, mul_one]⟩⟩, rfl⟩,
    ⟨(w399838.w693945.up (ad (j := 2) s2.1 (ad (j := 1) s2.1 (ad (j := 0) s2.1 (v381367 l'.2.2) (v381367 w830720.r)) (v381367 w074350.r)) (v381367 s2.2.1.1))).trans (g.le _),
      w203318 w830720.ζ (le _), w203318 w074350.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
  · rw [w922323]
    exact w474077 (nm.w779923 D D _ 0 M 3 _ sd sd l w166225 (fun i j => by
      rw [Matrix.one_apply]
      split_ifs
      exacts [w399838.w060607.w511838 (c := 1) (by exact_mod_cast l.1.trans_le l.2.2) (l.1.trans_le l.2.2), w399838.w060607.w031921 (l.1.trans_le l.2.2)])
      (z0 sd) (v182749 w597340)) (le _)
  · obtain ⟨t, st, t1, hδ⟩ := ((red D _ sd).2.2 M l.1 l.2.2).2 γ (w784756 hγ fun _ _ => one_dvd _)
    have e : w249888 (S.C D) M M (w430843 γ) = w249888 (S.C D) M M (w430843 t) := funext fun u => propext
      ⟨fun p => by simpa using v156606 w605472 (inv_mem hδ) p, fun p => by simpa using v156606 w605472 hδ p⟩
    rw [e, w922323]
    exact nm.w779923 D D _ 0 M M _ s2 s2 l' l' (fun i j => w399838.w060607.w511838 (st i j).1 (w399838.K.P.v224196 s2.1)) (z0 s2) (v182749 (w287438 t1))
theorem w488658 (a : w481439) (w187008 : Z.w098449) (r2 : Z.w757445) (fl : w399838.K.w663842) (w186730 : w399838.Z.w788443) (w497288 : w399838.Z.w670279) {F : ℕ → ℕ} {S : w911996} (g : w265480 F)
    (nm : w399838.w451509 F S) (red : w399838.w883958 F) : w837530.w241899 (w733626 F) S := fun D M R sd l y m k _ η w209388 w966821 hη => by
  have w433119 := w863752 g nm red sd l
  obtain ⟨M0, w654583, -⟩ := l
  have B : w524132 (F (F R)) := le_trans sd.1 (w399838.Z.w429721 g (j := 0) (k := 2) (by omega) R)
  have N : A 30 (F (F R)) ≤ w733626 F R := (w399838.Z.w476376 g 4 2 R (by omega)).trans (w399838.Z.w429721 g (by omega) R)
  generalize w733626 F R = Z at N ⊢
  generalize F (F R) = b at w433119 B N
  generalize S.C D = C at η w209388 w966821 hη w433119 ⊢
  have sz := w433119.sz.1
  obtain ⟨-, -, ζ, -, w662402, e, -, W⟩ := fl (A 7 b) {z | w123946 (A 7 b) z} (w399838.w693945.w641148 B) fun _ => id
  rw [← e] at W
  haveI := adjoin.finiteDimensional (w662402.tower_top (A := ℚ))
  haveI : NumberField ℚ⟮ζ⟯ := {}
  replace e : ∀ z : ℂ, w123946 (A 7 b) z → z ∈ ℚ⟮ζ⟯ := fun z h => e.ge (subset_adjoin _ _ h)
  refine ⟨?_, fun y' m' O v ⟨σ, s, w410163⟩ => ?_⟩
  · have u : ∀ i, w022064 (C.θ 3 y) i ∈ k := fun i => w483594 a.G k fun σ s => (congrFun (v105279 C M0 w654583 (s _ w209388) (s _ w966821) m m
      (funext fun j => (s _ (hη j ▸ (η j).2)).symm)) i).symm
    obtain ⟨ξ, hξ⟩ : ∃ ξ : _ → k, ∀ i, (ξ i : ℂ) = w022064 (C.θ 3 y) i := ⟨fun i => ⟨_, u i⟩, fun _ => rfl⟩
    refine ⟨ξ, ⟨⟨m, inferInstance, w209388, fun i j => u (i, j)⟩, hξ⟩, ?_⟩
    obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((w462446 C).model.ne y m)
    obtain ⟨k', _, le, z⟩ : ∃ (k' : w870640) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' := ⟨_, w228282.w642562.w842983 k (η := fun _ : Unit => ζ)
      fun _ => (w662402.tower_top (A := ℚ)).isAlgebraic, le_sup_left, w228282.w642562.w471619 k (fun _ : Unit => ζ) ()⟩
    have h0 := w552000 ξ
    have w442963 := w399838.w693945.w641148 (j := 7) B
    have o : ∀ {j}, 1 ≤ A j (A 7 b) := w220534 w442963 (by decide)
    have t : ∀ {j}, 2 ≤ A j (A 7 b) := w220534 w442963 (by decide)
    have i : ∀ {j}, A 7 b ≤ A j (A 7 b) := v381367 le_rfl
    have r : ∀ {j}, C.r M ≤ A j (A 7 b) := v381367 (v381367 (by omega))
    have n := (v665522 (j := 9) w442963 (v665522 (j := 8) w442963 r r) (v665522 (j := 8) w442963 i (ad (j := 7) w442963 o (v665522 (j := 6) w442963 t (v665522 (j := 5) w442963
      (w857491 (j := 4) w442963 (ad (j := 3) w442963 i o) (ad (j := 3) w442963 i o)) (ad (j := 4) w442963 o (ad (j := 3) w442963 (v665522 (j := 2) w442963 i (ad (j := 1) w442963 o
        (v665522 (j := 0) w442963 t i))) i))))))).trans (w399838.w693945.w400815.le.trans ((w399838.w693945.w743159 (by decide)).trans N))
    have hw : ∀ i, w877789 (⟨_, le (ξ (i, c₁)).2⟩ : k') ≤ ht ξ := fun i =>
      (w422056 a.h0 (x := (⟨_, le (ξ (i, c₁)).2⟩ : k')) (x' := ξ (i, c₁)) rfl).trans_le (w100778 ξ (i, c₁))
    have rr : ∀ j, w816339 ℂ (A 7 b) (fun i => (ξ (i, c₁) : ℂ)) (η j : ℂ) := fun j => by
      simp only [hη, hξ]
      exact (w186730 D C b M _ _ B w433119 c₁).2 y m n₁ j.2 (.inl j.1)
    have := fun j => (w422056 a.h0 (x := η j) (x' := (⟨_, le (η j).2⟩ : k')) rfl).trans_le (w214628
      (fun t h => adjoin_simple_le_iff.2 z (e t h)) ((Fintype.card_fin _).trans_le (v381367 (by omega))) h0 hw (rr j))
    refine (w228282.w642562.w231710.w711638 η).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun j _ => this j).trans ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 n) (by linarith)
  have w641148 : ∀ p : ℕ, p.Prime → O.valuation (p : ℂ) < 1 → A 30 b < p := fun p q u =>
    not_le.1 fun l => u.ne (w167232 O (Nat.dvd_factorial q.pos (l.trans N)) v)
  have fx : ∀ z ∈ ℚ⟮ζ⟯, σ z = z := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
    · obtain ⟨p, q, u⟩ := h
      exact fun z w => by_contra fun n => (w641148 p q u).not_ge ((Nat.cast_le.1 ((Int.le_of_dvd (abs_pos.2 (NumberField.discr_ne_zero _))
        ((dvd_abs _ _).2 (r2 _ p O σ q u s ⟨z, w, n⟩))).trans W.2)).trans (w399838.w693945.w400815.le.trans (w399838.w693945.w743159 (by decide))))
    · obtain ⟨N', w966260, w402393⟩ := w228282.w642562.v930162.w402393 ℚ⟮ζ⟯
      exact w402393 O σ (v511997 h w966260) s
  refine ⟨⟨σ, s, v105279 C M0 w654583 (fx _ (e _ (w399838.Z.w203318 w433119.sz.2.2 (v381367 le_rfl)))) (fx _ (e _ (w399838.Z.w203318 w433119.sz.2.1 (v381367 le_rfl)))) m m' w410163⟩, ?_⟩
  rintro nb ⟨γ, hγ, x, rfl, rfl⟩
  obtain ⟨t, t1, t2⟩ := w372730 O ((C.base M M0 w654583).1.model.ne x m)
  have w823203 : C.θ M (v089970 γ x) t ≠ 0 := fun u => by simpa [w022064, u, t1] using congrFun w410163 (t, t)
  have w748634 : ∀ i, v343061 (C.θ M) t x i ∈ O ∧ O.valuation (v343061 (C.θ M) t (v089970 γ x) i - v343061 (C.θ M) t x i) < 1 := fun i => ⟨t2 i, by
    rw [show v343061 (C.θ M) t (v089970 γ x) i = _ from congrFun w410163 (i, t)]
    exact s _ (hη (i, t) ▸ isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (η (i, t)))) (t2 i)⟩
  refine ⟨γ, ?_, x, rfl, rfl⟩
  by_cases h : ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, q, u⟩ := h
    exact w497288 D C b M _ _ B w433119 p q (w641148 p q u) O u x m γ hγ t nb t1 w823203 w748634
  · obtain ⟨N', w966260, hN⟩ := w187008 D C M M0 w654583
    exact hN x m γ hγ O t (v511997 h w966260) nb t1 w823203 w748634
end w175273.w574571
