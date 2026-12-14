import P.M70067
import Mathlib.Combinatorics.Nullstellensatz
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.C.w337339
open MvPolynomial Matrix Height
open E291425 (w687479 w042895)
open w955610 (v818239 v896959 w466653)
open Fintype (card)
open w901613 (v778051)
variable {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℝ} {k m n e : ℕ} {a b : w687479} {A : v288669 2} {y : w480226 2}

theorem lift (x : ι → w687479) : ∃ (K : v896959) (y : ι → K.F), x = fun i => (y i : w687479) := ⟨.gen x, fun i => ⟨_, v896959.w551681 x i⟩, rfl⟩
theorem w401165 (a b : w687479) : ∃ (K : v896959) (x y : K.F), a = x ∧ b = y :=
  ⟨.gen ![a, b], ⟨_, v896959.w551681 _ 0⟩, ⟨_, v896959.w551681 _ 1⟩, rfl, rfl⟩
theorem v154339 (K : v896959) (x : K.F) : v818239 ![1, (x : w687479)] = logHeight₁ x / Module.finrank ℚ K.F := by
  rw [show ![1, (x : w687479)] = fun i => ((![1, x] i : K.F) : w687479) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), w466653,
    logHeight_swap, logHeight₁_eq_logHeight]
def S (H : ℝ) (n : ℕ) (a : w687479) : Prop := v818239 ![1, a] ≤ n * H
theorem S.mono (h : 1 ≤ H) (p : S H m a) (l : m ≤ n) : S H n a :=
  le_trans p (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans h))
theorem S.mul (p : S H m a) (q : S H n b) : S H (m + n) (a * b) := by
  obtain ⟨K, x, y, rfl, rfl⟩ := w401165 a b
  have := div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (v778051 K.F).le
  rw [add_div, ← v154339, ← v154339, ← v154339] at this
  rw [S, Nat.cast_add, add_mul]
  exact this.trans (add_le_add p q)
theorem S.add (h : 1 ≤ H) (p : S H m a) (q : S H n b) : S H (m + n + 1) (a + b) := by
  obtain ⟨K, x, y, rfl, rfl⟩ := w401165 a b
  have := div_le_div_of_nonneg_right (logHeight₁_add_le x y) (v778051 K.F).le
  rw [add_div, add_div, ← v154339, ← v154339, ← v154339, NumberField.totalWeight_eq_finrank, mul_div_cancel_left₀ _ (v778051 K.F).ne'] at this
  rw [S] at p q
  refine this.trans ?_
  push_cast
  linarith [Real.log_two_lt_d9]
theorem S.v480196 (p : S H m a) : S H m (-a) := by
  obtain ⟨K, x, -, rfl, -⟩ := w401165 a 0
  have := v154339 K (-x)
  rw [logHeight₁_neg, ← v154339] at this
  exact this.trans_le p
theorem S.v121055 (h : 1 ≤ H) (p : S H m a) (q : S H n b) : S H (m + n + 1) (a - b) := sub_eq_add_neg a b ▸ p.add h q.v480196
theorem S.v122109 : S H 0 1 := (v154339 (.gen ![0]) 1).trans_le (by simp)
theorem S.v665726 : S H 0 0 := (v154339 (.gen ![0]) 0).trans_le (by simp)
theorem S.pow (p : S H m a) (k : ℕ) : S H (k * m) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact .v122109
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul p
theorem S.v284890 (h : 1 ≤ H) (n : ℕ) : S H n n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact .v665726
  | succ n ih => rw [Nat.cast_succ]; exact ih.add h .v122109
theorem S.v078602 (h : 1 ≤ H) {τ : Type} {s : Finset τ} {x : τ → w687479} (p : ∀ i ∈ s, S H m (x i)) :
    S H (s.card * (m + 1)) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact S.v665726.mono h (Nat.zero_le _)
  | cons i s z ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact ((p i (Finset.mem_cons_self _ _)).add h (ih fun j u => p j (Finset.mem_cons_of_mem u))).mono h (le_of_eq (by ring))
theorem S.v454453 (p : ∀ i, S H m (y i)) (α : Fin 3 → ℕ) : S H ((∑ i, α i) * m) (∏ i, y i ^ α i) := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three, add_mul, add_mul]
  exact (((p 0).pow _).mul ((p 1).pow _)).mul ((p 2).pow _)
theorem v928440 (d : A.totalDegree ≤ e) : A.support.card ≤ (e + 1) ^ 3 :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun α i => α i)
    (fun _ z => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
      ((monomial_le_degreeOf i z).trans ((degreeOf_le_totalDegree _ _).trans d)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem w508339 {α} (z : α ∈ A.support) : ∑ i, α i ≤ A.totalDegree :=
  (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans_le (le_totalDegree z)
theorem S.ev (h : 1 ≤ H) (d : A.totalDegree ≤ e) (c : ∀ α ∈ A.support, S H k (A.coeff α)) (p : ∀ i, S H m (y i)) :
    S H ((e + 1) ^ 3 * (k + e * m + 1)) (eval y A) := by
  rw [eval_eq']
  exact (S.v078602 h fun α z => ((c α z).mul (S.v454453 p α)).mono h
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((w508339 z).trans d)) _)).mono h (Nat.mul_le_mul_right _ (v928440 d))
theorem v821038 {x : ι → w687479} (p : ∀ i, S H m (x i)) : v818239 x ≤ card ι * (m * H) := by
  classical
  obtain ⟨K, y, rfl⟩ := lift x
  have u : logHeight y ≤ ∑ s, logHeight ![1, y s] := by
    rw [← logHeight_fun_prod_eq (K := K.F) (α := ι) (ι := fun _ => Fin 2) (x := fun s => ![1, y s]) fun _ e =>
      one_ne_zero (congrFun e 0)]
    refine le_of_eq_of_le (congrArg _ (funext fun k => ?_)) (logHeight_comp_le (fun k => Pi.single k 1) _)
    rw [Function.comp_apply, Finset.prod_eq_single k (fun s _ z => by simp [z]) (by simp)]
    simp
  rw [w466653]
  refine (div_le_div_of_nonneg_right u (v778051 _).le).trans ?_
  rw [Finset.sum_div, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, ← v154339]
  exact p s
theorem v121055 (x : ι → w687479) (f : κ → ι) : v818239 (x ∘ f) ≤ v818239 x := by
  obtain ⟨K, y, rfl⟩ := lift x
  exact ((w466653 K (y ∘ f)).trans_le (div_le_div_of_nonneg_right (logHeight_comp_le f y) (v778051 _).le)).trans_eq (w466653 K y).symm
theorem w327749 (R : ι → κ → w687479) {J : ℝ} (w847787 : 0 ≤ J) (r : ∀ i, v818239 (R i) ≤ J) {v : κ → w687479} {o : κ} (n : v o ≠ 0)
    (z : ∀ i, R i ⬝ᵥ v = 0) : ∃ w : κ → w687479, w o ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ v818239 w ≤ card κ * J + card κ ^ 2 := by
  obtain ⟨K, R, v, rfl, rfl⟩ : ∃ (K : v896959) (R' : ι → κ → K.F) (v' : κ → K.F),
      (R = fun i k => (R' i k : w687479)) ∧ v = fun k => (v' k : w687479) :=
    ⟨.gen (Sum.elim (fun a : ι × κ => R a.1 a.2) v), fun i k => ⟨_, v896959.w551681 _ (.inl (i, k))⟩,
      fun k => ⟨_, v896959.w551681 _ (.inr k)⟩, rfl, rfl⟩
  have c : ∀ i (w : κ → K.F), ((fun k => (R i k : w687479)) ⬝ᵥ fun k => (w k : w687479)) = (R i ⬝ᵥ w : K.F) := fun i w =>
    ((algebraMap K.F w687479).map_dotProduct _ _).symm
  obtain ⟨w, a, b, d⟩ := w901613.small R w847787 (fun i => (w466653 K _).symm.trans_le (r i)) (.proj o : (κ → K.F) →ₗ[K.F] K.F)
    ⟨v, fun e => n (congrArg Subtype.val e), fun i => Subtype.ext ((c i v).symm.trans (z i))⟩
  exact ⟨_, fun e => a (Subtype.ext e), fun i => (c i w).trans (congrArg _ (b i)), (w466653 K w).trans_le d⟩
theorem w474205 (h : 1 ≤ H) (A : κ → v288669 2) (d : ∀ s, (A s).totalDegree ≤ e)
    (p : ∀ y : w480226 2, (∀ i, S H e (y i)) → ∀ s, S H m (eval y (A s))) {v : κ → w687479} {o : κ} (n : v o ≠ 0)
    (z : ∑ s, v s • A s = 0) : ∃ w : κ → w687479, w o ≠ 0 ∧ ∑ s, w s • A s = 0 ∧ v818239 w ≤ (card κ ^ 2 * (m + 1) : ℕ) * H := by
  classical
  have c : ∀ (y : w480226 2) (w : κ → w687479), (fun s => eval y (A s)) ⬝ᵥ w = eval y (∑ s, w s • A s) := fun y w => by
    simp [dotProduct, smul_eval, mul_comm]
  obtain ⟨w, a, b, u⟩ := w327749 (fun (y : Fin 3 → Fin (e + 1)) s => eval (fun i => ((y i : ℕ) : w687479)) (A s))
    (J := card κ * (m * H)) (by positivity) (fun y => v821038 (p _ fun i => (S.v284890 h _).mono h (y i).is_le)) n fun y => by rw [c, z, map_zero]
  refine ⟨w, a, eq_zero_of_eval_zero_at_prod_finset _ (fun _ => (Finset.range (e + 1)).image Nat.cast) (fun i => ?_) fun x hx => ?_,
    u.trans ?_⟩
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans
      (totalDegree_finsetSum_le fun s _ => (totalDegree_smul_le _ _).trans (d s)))
  · choose y w223984 y2 using fun i => Finset.mem_image.1 (hx i)
    rw [← c, ← show (fun i => (y i : w687479)) = x from funext y2]
    exact b fun i => ⟨y i, Finset.mem_range.1 (w223984 i)⟩
  · push_cast
    linarith [mul_nonneg (sq_nonneg (card κ : ℝ)) (sub_nonneg.2 h)]
theorem w373349 (h : 1 ≤ H) (g : w463224 2) (G : w042895 A) (hk : 2 * A.totalDegree * g.d ≤ k) (he : g.d * (2 * k) = e)
    (p : ∀ y : w480226 2, (∀ i, S H e (y i)) → S H m (eval y A) ∧ ∀ i, S H m (g.v987712 y i)) : ∃ V, w036667 (2 * k) V ∧
      v926915 V ≤ (((k + 1) * (k + 1) + (e + 1) ^ 3) ^ 2 * (2 * k * m + (m + e * e) + 1) : ℕ) * H ∧ A ∣ g.pull V := by
  classical
  obtain ⟨ν, w450665, w948310⟩ : ∃ ν : Fin (k + 1) × Fin (k + 1) → Fin 3 →₀ ℕ, ν.Injective ∧ ∀ u, ∑ i, ν u i = 2 * k :=
    ⟨fun u => Finsupp.equivFunOnFinite.symm ![u.1, u.2, 2 * k - u.1 - u.2],
      fun u u' z => Prod.ext (Fin.ext (DFunLike.congr_fun z 0)) (Fin.ext (DFunLike.congr_fun z 1)), fun u => by
        have := u.1.2
        have := u.2.2
        rw [Fin.sum_univ_three]
        show (u.1 + u.2 + (2 * k - u.1 - u.2) : ℕ) = _
        omega⟩
  have hm : ∀ u, (monomial (ν u) (1 : w687479)).IsHomogeneous (2 * k) := fun u =>
    isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (w948310 u))
  have cf : ∀ (c : _ → w687479) u, (∑ u, c u • monomial (ν u) (1 : w687479)).coeff (ν u) = c u := fun c u => by
    simp [coeff_sum, coeff_monomial, w450665.eq_iff]
  have w357546 := fun (c : _ → w687479) u (n : c u ≠ 0) => w042895.w647353 (A := ∑ u, c u • monomial (ν u) (1 : w687479))
    (.sum _ _ _ fun u _ => (homogeneousSubmodule _ w687479 _).smul_mem _ (hm u)) fun z => n (by rw [← cf c u, z]; simp)
  have pl : ∀ c : _ → w687479, ∑ u, c u • g.pull (monomial (ν u) 1) = g.pull (∑ u, c u • monomial (ν u) 1) := fun c => by
    simp only [map_sum, map_smul]
  have ev : ∀ (y : w480226 2) α, eval y (monomial α 1) = ∏ i, y i ^ α i := fun y α => by
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  obtain ⟨c, c0, Q, q⟩ := E291425.w686482 G _ _ (fun u => g.w295335 (hm u)) (by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_right k hk, Nat.mul_le_mul_left A.totalDegree g.d_pos])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 c0
  have F := g.w047498 (w357546 c o ho).1
  rw [(w357546 c o ho).2, ← pl, q, he] at F
  have dq := (totalDegree_mul_of_isDomain G.1 (right_ne_zero_of_mul F.1.1)).symm.trans F.2
  obtain ⟨w, w579066, w247127, w187560⟩ := w474205 h (Sum.elim (fun u => g.pull (monomial (ν u) 1)) fun α : Q.support => A * monomial α.1 1)
    (e := e) (m := 2 * k * m + (m + e * e)) (Sum.forall.2 ⟨fun u => he ▸ (g.w295335 (hm u)).totalDegree_le, fun α =>
      (totalDegree_mul _ _).trans ((Nat.add_le_add_left ((totalDegree_monomial_le _ _).trans (le_totalDegree α.2)) _).trans dq.le)⟩)
    (fun y s => Sum.forall.2 ⟨fun u => by
      rw [Sum.elim_inl, show eval y _ = eval (g.v987712 y) _ from g.w506261 y _, ev]
      exact (S.v454453 (p y s).2 _).mono h (w948310 u ▸ Nat.le_add_right _ _), fun α => by
      rw [Sum.elim_inr, map_mul, ev]
      exact ((p y s).1.mul (S.v454453 s _)).mono h ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ((w508339 α.2).trans (by omega))) _).trans
        (Nat.le_add_left _ _))⟩)
    (v := Sum.elim c fun α => -Q.coeff α.1) (o := .inl o) ho (by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, q, neg_smul, ← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort Q.support fun α => monomial α (Q.coeff α), support_sum_monomial_coeff, mul_neg, add_neg_cancel])
  refine ⟨_, ⟨(w357546 (w ∘ .inl) o w579066).1, (w357546 _ o w579066).2.le⟩, le_trans ?_ (w187560.trans ?_), ?_⟩
  · have : ∀ α : (∑ u, (w ∘ .inl) u • monomial (ν u) (1 : w687479)).support, ∃ u, ν u = α := fun α => by_contra fun z =>
      mem_support_iff.1 α.2 (by simp [coeff_sum, coeff_monomial, not_exists.1 z])
    choose u hu using this
    exact le_of_eq_of_le (congrArg v818239 (funext fun α => by rw [← hu α, cf]; rfl)) (v121055 w (.inl ∘ u))
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have := v928440 (A := Q) (e := e) (by omega)
    gcongr
  · rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg] at w247127
    rw [← pl]
    exact (dvd_neg.2 (Finset.dvd_sum fun α _ => by rw [smul_eq_C_mul]; exact (dvd_mul_right _ _).mul_left _)).trans w247127.symm.dvd
variable {f : w463224 2}
theorem v858917 (s : w943200 f H) (m0 : 0 < m) (p : ∀ i, S H m (y i)) (r : ℕ) :
    ∀ i, S H (((f.d + 1) ^ 3 * (f.d + 2)) ^ r * m) (f.v987712^[r] y i) := by
  induction r with
  | zero => rwa [pow_zero, one_mul]
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, mul_assoc]
    have : 0 < ((f.d + 1) ^ 3 * (f.d + 2)) ^ r * m := by positivity
    exact fun i => (S.ev (k := 1) s.2.1 (f.hom i).totalDegree_le (fun α _ => (s.2.2.2 i α).trans_eq (by simp)) ih).mono s.2.1
      (Nat.mul_le_mul_left _ (by nlinarith))
theorem w707046 (s : w943200 f H) (p : ∀ i, S H m (y i)) : S H (18 * ((f.d + 1) ^ 3 * (f.d + 2 + f.d * m + 1)) + 5) (eval y f.v511422) := by
  have h := s.2.1
  have u : ∀ i j, S H _ (eval y (pderiv j (f.F i))) := fun i j =>
    have d := ((f.hom i).pderiv (i := j)).totalDegree_le.trans (Nat.sub_le _ _)
    S.ev (k := f.d + 2) h d (fun α z => by
      have := (monomial_le_degreeOf j z).trans ((degreeOf_le_totalDegree _ _).trans d)
      rw [coeff_pderiv]
      exact (S.mul (m := 1) ((s.2.2.2 i _).trans_eq (by simp)) ((S.v284890 h _).add h .v122109)).mono h (by omega)) p
  have t := fun i j k => ((u 0 i).mul (u 1 j)).mul (u 2 k)
  rw [E291425.v838904.v511422, det_fin_three]
  simp only [map_add, map_sub, map_mul, of_apply]
  exact ((((((t 0 1 2).v121055 h (t 0 2 1)).v121055 h (t 1 0 2)).add h (t 1 2 0)).add h (t 2 0 1)).v121055 h (t 2 1 0)).mono h (by omega)
theorem w474833 (s : w943200 f H) {L r : ℕ} (l : r ≤ L) : ∃ V, w036667 (T 5 (L + f.d)) V ∧ v926915 V ≤ (T 32 (L + f.d) : ℕ) * H ∧
    f.v511422 ∣ (f.pow r).pull V := by
  have J := w042895.w647353 f.w854214 f.w258796
  have d0 := f.d_pos
  obtain ⟨V, a, b, c⟩ := w373349 s.2.1 (f.pow r) J.1 (k := 6 * f.d * f.d ^ r) (by
    rw [J.2, f.w302535]; exact Nat.mul_le_mul_right _ (by omega)) (congrArg (· * _) (f.w302535 r)) fun y p =>
      ⟨(w707046 s p).mono s.2.1 (Nat.le_add_right _ _), fun i => by
        rw [f.w529610]; exact (v858917 s (by positivity) p r i).mono s.2.1 (Nat.le_add_left _ _)⟩
  have hr : r ≤ T 0 (L + f.d) := w718892 0
  have hd : f.d ≤ T 0 (L + f.d) := w718892 0
  refine ⟨V, ⟨a.1, a.2.trans (w560616 5 0 ?_)⟩,
    b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w560616 30 0 ?_)) (zero_le_one.trans s.2.1)), c⟩
  all_goals
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow

end w456828.C.w337339
