import P.M54013
import P.M08591
set_option autoImplicit false

namespace w901613.C
open E291425 MvPolynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [Field Φ] [Algebra k Φ] {v O : w877358 k Φ} {a b x y : Φ} {c d : k}

def w820043 (v : w877358 k Φ) (a : Φ) (c : k) : Prop := v.w961495 (a - algebraMap k Φ c) 1
theorem w820043.v494659 (h : w820043 v a c) : v.w961495 a 0 := by simpa using (h.mono zero_le_one).add (v.w133803 c)
theorem w688498 (v : w877358 k Φ) (c : k) : w820043 v (algebraMap k Φ c) c := by simp [w820043]
theorem w558381 : w820043 v a 0 ↔ v.w961495 a 1 := by simp [w820043]
theorem w820043.add (h : w820043 v a c) (h' : w820043 v b d) : w820043 v (a + b) (c + d) := by
  simpa only [w820043, map_add, add_sub_add_comm] using w877358.w961495.add h h'
theorem w820043.v121055 (h : w820043 v a c) (h' : w820043 v b d) : w820043 v (a - b) (c - d) := by
  simpa only [w820043, map_sub, sub_sub_sub_comm a b] using w877358.w961495.v121055 h h'
theorem w820043.mul (h : w820043 v a c) (h' : w820043 v b d) : w820043 v (a * b) (c * d) := by
  have h1 := w877358.w961495.add (w877358.w961495.mul h h'.v494659) ((v.w133803 c).mul h')
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at h1
theorem w820043.pow (h : w820043 v a c) (n : ℕ) : w820043 v (a ^ n) (c ^ n) := by
  induction n with
  | zero => simp [w820043]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem w820043.eq (h : w820043 v a c) (h' : w820043 v a d) : c = d := by
  have h1 := w877358.w961495.v121055 h' h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.w209885, sub_eq_zero] at h1
theorem w820043.v791575 (h : w820043 v a c) (c0 : c ≠ 0) : a ≠ 0 ∧ v.v121985 a = 0 := by
  have h1 : ¬ v.w961495 a 1 := fun e => c0 (h.eq (w558381.2 e))
  have h2 := (w016844 v le_rfl).1 h.v494659
  rw [v.w520643, not_or] at h1
  exact ⟨h1.1, by omega⟩
theorem w708260 (a0 : a ≠ 0) (h : v.w961495 b (v.v121985 a + 1)) : a + b ≠ 0 ∧ v.v121985 (a + b) = v.v121985 a := by
  have h1 : ¬ v.w961495 (a + b) (v.v121985 a + 1) := fun e => by simpa [v.v364476 a0] using e.v121055 h
  have h2 := (v.w271392 a).add (h.mono (by omega))
  rw [v.w520643, not_or] at h1
  rw [v.v364476 h1.1] at h2
  exact ⟨h1.1, by omega⟩
theorem w602365 {ι : Type} {y : ι → Φ} {p : ι → k} {n : ℤ} (hn : 0 ≤ n) (h : ∀ i, v.w961495 (y i - algebraMap k Φ (p i)) n)
    (A : MvPolynomial ι k) : v.w961495 (aeval y A - algebraMap k Φ (eval p A)) n := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simpa only [map_add, add_sub_add_comm] using hs.add ht
  | mul_X s i hs =>
    have h1 := hs.mul (((h i).mono hn).add (v.w133803 (p i)))
    have h2 := (v.w133803 (eval p s)).mul (h i)
    rw [add_zero, sub_add_cancel] at h1
    rw [zero_add] at h2
    simpa only [map_mul, aeval_X, eval_X, sub_mul, mul_sub, sub_add_sub_cancel] using h1.add h2
theorem w626183 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation k Φ Φ) (y : ι → Φ) (A : MvPolynomial ι k) :
    D (aeval y A) = ∑ i, aeval y (pderiv i A) * D (y i) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simp [hs, ht, add_mul, Finset.sum_add_distrib]
  | mul_X s i hs =>
    simp [hs, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, apply_ite (aeval y), mul_assoc]

variable [IsAlgClosed k] [CharZero k] [w030724 k Φ]
theorem w060626 (S : Finset (w877358 k Φ)) : ∃ v, v ∉ S := by
  classical
  obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := Φ)
  choose! r hr using fun (v : w877358 k Φ) (w573381 : v.w961495 t 0) => v.w280025 w573381
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S.image r)
  obtain ⟨T, t1, t2⟩ := w881394 (k := k) (t - algebraMap k Φ c)
  obtain ⟨v, w573381, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by rw [w690124.w670036]; exact_mod_cast (v625252 ht).ne'))
  have e : w820043 v t c := v.w520643.2 (.inr ((t1 v).1 w573381))
  exact ⟨v, fun n => hc (Finset.mem_image.2 ⟨v, n, w820043.eq (hr v e.v494659) e⟩)⟩

theorem w883195 (P : w300491 k 2) : -(2 * (P.e : ℤ) ^ 2 + 1) ≤ w344779 k P.Φ := by
  classical
  obtain ⟨i, hi⟩ := P.w499199
  have ib : P.b ≠ i := fun e => hi (by rw [← e, P.one]; exact isAlgebraic_one)
  obtain ⟨j, w630743, w367541, w030712⟩ := (by decide : ∀ b i : Fin 3, b ≠ i → ∃ j, b ∉ ({i, j} : Finset (Fin 3)) ∧ i ≠ j ∧
    Finset.univ = ({b, i, j} : Finset (Fin 3))) _ _ ib
  have al : ∀ l, l = P.b ∨ l = i ∨ l = j := fun l => by simpa using w030712.subset (Finset.mem_univ l)
  obtain ⟨D, d0, d1⟩ := w690124.w992329 hi
  have H0 := (P.w316870 P.w425752.2).2 dvd_rfl
  have hg := fun l => P.w425752.2.pderiv (i := l)
  have r1 := w626183 D P.y P.H
  have r2 := congrArg (aeval P.y) P.w425752.2.sum_X_mul_pderiv
  rw [H0, map_zero, w030712, Finset.sum_insert w630743, Finset.sum_pair w367541, P.one, d1, D.map_one_eq_zero, mul_zero, zero_add,
    mul_one, eq_comm, add_eq_zero_iff_neg_eq] at r1
  have w586492 : aeval P.y (pderiv j P.H) ≠ 0 := fun e => by
    obtain ⟨l, hl⟩ := w006135 P.w891689 P.w891689.squarefree dvd_rfl
    rw [e, zero_mul, neg_eq_zero] at r1
    rw [w030712, Finset.sum_insert w630743, Finset.sum_pair w367541] at r2
    refine hl ((P.w316870 (hg l)).1 ?_)
    rcases al l with rfl | rfl | rfl
    exacts [by simpa [H0, e, r1, P.one] using r2, r1, e]
  obtain ⟨μ, m1, w066881, w894543⟩ : ∃ μ : w877358 k P.Φ → ℤ, (∀ v : w877358 k P.Φ, v.w929671 P.y (pderiv j P.H) (μ v)) ∧
      (∀ v, 0 ≤ μ v) ∧ ∀ v : w877358 k P.Φ, v.w961495 (D (P.y j)) (-μ v) :=
    ⟨fun v => v.v121985 (aeval P.y (pderiv j P.H)) - (P.H.totalDegree - 1 : ℕ) * v.w723818 P.y,
      fun v => (w877358.w454966 (hg j)).2 ((v.w271392 _).mono (by linarith)),
      fun v => by linarith [(v.v364476 w586492).1 ((w877358.w454966 (hg j)).1 (v.w921236 _ _))],
      fun v => ((w877358.w219072 w586492).1 (r1 ▸ ((w877358.w454966 (hg i)).1 (v.w921236 _ _)).v480196)).mono (by linarith)⟩
  have w396367 : ∀ (v : w877358 k P.Φ) l (c : k), v.w961495 (D (P.y l)) (-μ v) → v.v121985 (P.y l - algebraMap k _ c) ≠ 0 →
      1 - v.v121985 (P.y l - algebraMap k _ c) - μ v ≤ v.w454797 D := fun v l c a b => by
    obtain ⟨s, t⟩ := v.w865025 d0 b
    rw [map_sub, D.map_algebraMap, sub_zero] at s t
    rw [v.v364476 s] at a
    omega
  have w258653 : ∀ v : w877358 k P.Φ, v.w961495 (D (P.y i)) (-μ v) := fun v => d1 ▸ v.w520859.mono (neg_nonpos.2 (w066881 v))
  have nu : ∀ v : w877358 k P.Φ, ∃ n : ℤ, 1 - n - μ v ≤ v.w454797 D ∧
      ∀ (A : w704041 k 2) r, A.IsHomogeneous r → v.w929671 P.y A 1 → v.w929671 P.y A n := fun v => by
    by_cases e : ∀ l, v.w961495 (P.y l) 0
    · choose p hp using fun l => v.w280025 (e l)
      have z : v.w723818 P.y = 0 := w877358.w410975 (i := P.b) e (by simp [P.one, w877358.w520643])
      have w253539 : (fun l => P.y l - algebraMap k _ (p l)) ≠ 0 := fun s =>
        v941678.1 hi _ (sub_eq_zero.1 (congrFun s i))
      obtain ⟨l, w702372, l1⟩ := v.w792584 w253539
      have w079641 := (v.v364476 w702372).1 (hp l)
      refine ⟨_, w396367 v l (p l) ?_ (by omega), fun A r hA s => ?_⟩
      · rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.w874764 _, w258653 v, w894543 v]
      rw [w877358.w454966 hA, z, mul_zero, zero_add] at s ⊢
      have := w602365 (by omega) (fun s => l1 ▸ v.w403476 (fun l => P.y l - algebraMap k _ (p l)) s) A
      rwa [w820043.eq (w602365 zero_le_one hp A) (w558381.2 s), map_zero, sub_zero] at this
    · obtain ⟨l, hl⟩ := not_forall.1 e
      have := w396367 v l 0 (by
        rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.w874764 _, w258653 v, w894543 v])
      rw [w016844 v le_rfl] at hl
      rw [map_zero, sub_zero] at this
      exact ⟨1, by have := this (by omega); omega, fun _ _ _ => id⟩
  choose ν n1 w570428 using nu
  rw [w269544 d0, finsum_eq_sum_of_support_subset _ (s := (w148877 D).toFinset) fun v w573381 => by simpa using w573381]
  generalize (w148877 D).toFinset = S
  obtain ⟨O, hO⟩ := w060626 S
  have e0 := P.w126749
  obtain ⟨N, hN⟩ : ∃ N, N + S.card + 1 = P.e * (S.card + 1) := ⟨P.e * (S.card + 1) - (S.card + 1), by
    have := Nat.le_mul_of_pos_left (S.card + 1) e0; omega⟩
  have ne : ∀ v ∈ S, v ≠ O := fun v w573381 => ne_of_mem_of_not_mem w573381 hO
  obtain ⟨A, a1, a2, a3⟩ := w684590 P (S.card + 1) (insert O S) (fun v => if v = O then N else 1) (by
    rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v w573381 => if_neg (ne v w573381), ← Finset.card_eq_sum_ones]
    omega)
  have h1 := w988618 a1 a2 (insert O S) (fun v => if v = O then N else ν v) fun v w573381 => by
    have := a3 v w573381
    split_ifs at this ⊢
    exacts [this, w570428 v A _ a1 this]
  have h2 := w988618 (hg j) w586492 S μ fun v _ => m1 v
  have h3 := Finset.sum_le_sum (s := S) fun v _ => n1 v
  have h4 : ((P.H.totalDegree - 1 : ℕ) : ℤ) ≤ P.e := Nat.cast_le.2 (Nat.sub_le _ _)
  rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v w573381 => if_neg (ne v w573381), ← P.w314360] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at h3
  rw [← P.w314360] at h2
  zify at hN
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg P.e)]

theorem w427570 (hx : w014574 O x) (h2 : O.v121985 x = -2) (hy : w799124 O y) (h3 : O.v121985 y = -3) : ∃ (y : Φ) (p q r : k), w799124 O y ∧
    O.v121985 y = -3 ∧ y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have w253539 : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨w550517, w727708⟩ := v040221 (O := O) (a := x ^ 3) (pow_ne_zero 2 w253539) ((O.w271392 _).mono (by simp [h2, h3]))
  have c0 : w550517 ≠ 0 := fun e => by simp [e, O.v364476 (pow_ne_zero 3 x0), h2, h3] at w727708
  obtain ⟨w383179, w574061⟩ := v040221 (mul_ne_zero x0 w253539) (w727708.mono (by simp [O.v232594 x0 w253539, h2, h3]))
  obtain ⟨w905775, w033666⟩ := v040221 (pow_ne_zero 2 x0) (w574061.mono (by simp [O.v232594 x0 w253539, h2, h3]))
  obtain ⟨w915672, w694113⟩ := v040221 w253539 (w033666.mono (by simp [h2, h3]))
  obtain ⟨α, β, e⟩ := hx.v957874 (fun v w573381 => ((((hx.reg.pow 3 v w573381).v121055 ((hy.pow 2 v w573381).smul w550517)).v121055
    ((hx.reg.mul hy v w573381).smul w383179)).v121055 ((hx.reg.pow 2 v w573381).smul w905775)).v121055 ((hy v w573381).smul w915672))
    ((w016844 O hx.neg.le).1 (w694113.mono (by omega)))
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w550517 two_pos
  have s0 : s ≠ 0 := fun e => c0 (by simp [e])
  obtain ⟨w383179, rfl⟩ : ∃ t, w383179 = 2 * s * t := ⟨w383179 / (2 * s), by field_simp⟩
  obtain ⟨w915672, rfl⟩ : ∃ t, w915672 = 2 * s * t := ⟨w915672 / (2 * s), by field_simp⟩
  have s1 : O.v121985 (s • y) = -3 := by rw [Algebra.smul_def, O.v232594 ((map_ne_zero _).2 s0) w253539, O.w621130, h3, zero_add]
  refine ⟨s • y + (w383179 • x + algebraMap k Φ w915672), w383179 ^ 2 - w905775, 2 * w383179 * w915672 - α, w915672 ^ 2 - β,
    fun v w573381 => ((hy v w573381).smul s).add (hx.reg.w255389 _ _ v w573381), (w708260 (smul_ne_zero s0 w253539)
      ((((O.w271392 x).mono (by omega)).smul w383179).add ((O.w133803 w915672).mono (by omega)))).2.trans s1, ?_⟩
  simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_ofNat] at e ⊢
  linear_combination -e

variable [Field E] [Algebra k E] [w030724 k E]
theorem w827411 (φ : E →ₐ[k] Φ) {P Q : w877358 k Φ} {h : Φ} {z : E} (hh : w014574 P h) (hz : w014574 (v163401 φ P) z)
    (le : (v163401 φ P).v121985 z ≤ P.v121985 h) (e : v163401 φ O = v163401 φ P) (h1 : O.w961495 h 1) (h2 : Q.w961495 h 1) : v163401 φ Q = v163401 φ P := by
  obtain ⟨m, α, β, m0, -, -, rel, -, w073250⟩ := (v791119 φ hh hz).2 le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have ev : ∀ (v : w877358 k Φ) (γ : ℕ → k), v.w961495 h 1 →
      w820043 v (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (γ i) * h ^ i) (γ 0) := fun v γ s => by
    rw [w820043, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    exact w877358.w961495.v078602 fun i _ => ((v.w133803 _).mul (s.pow _)).mono (by omega)
  have r : (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (α i) * h ^ i) * φ z =
      0 - (h ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), algebraMap k Φ (β i) * h ^ i) := by
    rw [← rel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring
  have w521630 := fun (v : w877358 k Φ) (s : v.w961495 h 1) =>
    r ▸ (w558381.2 (v.w874764 1)).v121055 (((w558381.2 s).pow (m + 1)).add (ev v β s))
  have a0 : α 0 = 0 := by_contra fun n => by
    have s := w877358.w961495.v058612 (m := 0) (n := 0) (w521630 O h1).v494659 fun t => n ((ev O α h1).eq (w558381.2 t))
    rw [w514457, e, w016844 _ le_rfl] at s
    exact s.not_gt hz.neg
  by_contra n
  have s := (w521630 Q h2).eq (w558381.2 ((w558381.1 (a0 ▸ ev Q α h2)).mul ((w514457 φ Q z).2 (hz.reg _ n))))
  exact w073250 0 (by simpa [Finset.sum_range_succ'] using s) (by simp [Finset.sum_range_succ', a0])

theorem v863677 (w962180 : ∀ (O : w877358 k Φ) a, w799124 O a → O.v121985 a ≠ -1) (hx : w014574 O x) (h2 : O.v121985 x = -2) (hy : w799124 O y)
    (h3 : O.v121985 y = -3) {p q r a : k}
    (e : y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r) {P : w877358 k Φ}
    (ha : w820043 P x a) (c0 : a ^ 3 + p * a ^ 2 + q * a + r ≠ 0) : ∃ (h : Φ) (Q : w877358 k Φ) (a' : k), w014574 P h ∧
      P.v121985 h = -2 ∧ O.w961495 h 1 ∧ Q.w961495 h 1 ∧ w820043 Q x a' ∧
        4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (a' + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 := by
  classical
  have w253539 : y ≠ 0 := fun e => by simp [e] at h3
  have w382319 : P ≠ O := fun s => ((w016844 O le_rfl).1 (s ▸ ha.v494659)).not_gt hx.neg
  obtain ⟨b, hb : w820043 P y b⟩ := P.w280025 (hy P w382319)
  have w747348 := (hb.pow 2).eq (e ▸ (((ha.pow 3).add ((w688498 P p).mul (ha.pow 2))).add ((w688498 P q).mul ha)).add (w688498 P r))
  have w277002 : b ≠ 0 := fun s => c0 (by rw [← w747348, s, zero_pow two_ne_zero])
  obtain ⟨l, hl⟩ : ∃ l, 2 * b * l = 3 * a ^ 2 + 2 * p * a + q := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero w277002)⟩
  have w971503 := congrArg (algebraMap k Φ) w747348
  have w643057 := congrArg (algebraMap k Φ) hl
  simp only [map_add, map_mul, map_pow, map_ofNat] at w971503 w643057
  obtain ⟨w778853, w468464, w214124⟩ := hx.v121055 a
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap k Φ b + algebraMap k Φ l * (x - algebraMap k Φ a) := ⟨_, rfl⟩
  have t1 : w799124 O t := fun v w573381 => ht ▸ (v.w133803 b).add ((v.w133803 l).mul (w778853.reg v w573381))
  have t2 : O.w961495 t (O.v121985 y + 1) :=
    ht ▸ ((O.w133803 b).mono (by omega)).add (((O.w133803 l).mul (O.w271392 _)).mono (by omega))
  have w823203 : ∀ v, w820043 v x a → w820043 v t b := fun v s => by
    simpa [ht] using (w688498 v b).add ((w688498 v l).mul (s.v121055 (w688498 v a)))
  have id : (y - t) * ((y + t) / (x - algebraMap k Φ a) ^ 2) = x - algebraMap k Φ (l ^ 2 - p - 2 * a) := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 w214124), ht]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination e - w971503 - (x - algebraMap k Φ a) * w643057
  obtain ⟨u0, u1⟩ := w708260 w253539 t2
  obtain ⟨w579066, w247127⟩ := w708260 w253539 t2.v480196
  rw [← sub_eq_add_neg] at w579066 w247127
  have w243276 := fun v : w877358 k Φ => v.w620740 u0 (pow_ne_zero 2 w214124)
  simp only [w877358.v182947, Nat.cast_ofNat] at w243276
  have h0 := div_ne_zero u0 (pow_ne_zero 2 w214124)
  generalize (y + t) / (x - algebraMap k Φ a) ^ 2 = h at id w243276 h0
  have w354858 : ∀ v, v ≠ O → 0 ≤ v.v121985 (y - t) + v.v121985 h := fun v w573381 => by
    rw [← v.v232594 w579066 h0, id]
    exact (w016844 v le_rfl).1 ((hx.v121055 _).1.reg v w573381)
  have w802905 := fun v w573381 => (w016844 v le_rfl).1 ((hy v w573381).v121055 (t1 v w573381))
  have w538570 := fun v w573381 => (w016844 v le_rfl).1 ((hy v w573381).add (t1 v w573381))
  have w289015 := ((hb.add (w823203 P ha)).v791575 (add_self_eq_zero.not.2 w277002)).2
  obtain ⟨R, w179815, hR⟩ : ∃ R, R ≠ O ∧ R.v121985 (y - t) < R.v121985 (x - algebraMap k Φ a) := by_contra fun n =>
    w962180 O ((y - t) / (x - algebraMap k Φ a)) (fun v w573381 => (w016844 v le_rfl).2 (by
      rw [v.w620740 w579066 w214124, sub_nonneg]
      exact not_lt.1 fun s => n ⟨v, w573381, s⟩)) (by rw [O.w620740 w579066 w214124]; omega)
  have w588463 := w802905 R w179815
  have w047994 := (P.v364476 w214124).1 ha
  have w916794 : P ≠ R := fun s => by
    have := w354858 P w382319
    rw [w243276, w289015, s] at this
    omega
  obtain ⟨T, s1, s2⟩ := w881394 (k := k) (x - algebraMap k Φ a)
  rw [w778853.reg.w445574, w468464, h2] at s2
  have w624511 : ∀ U ⊆ T, ∑ v ∈ U, v.v121985 (x - algebraMap k Φ a) ≤ 2 := fun U s =>
    (Finset.sum_le_sum_of_subset_of_nonneg s fun v w573381 _ => ((s1 v).1 w573381).le).trans s2.le
  have w886459 : ({P, R} : Finset _) ⊆ T := Finset.insert_subset ((s1 P).2 w047994) (Finset.singleton_subset_iff.2 ((s1 R).2 (by omega)))
  have w407511 := w624511 _ w886459
  rw [Finset.sum_pair w916794] at w407511
  have hP : P.v121985 h = -2 := by rw [w243276]; omega
  have hO : O.v121985 h = 1 := by rw [w243276]; omega
  have w510753 : w799124 P h := fun v w573381 => (w016844 v le_rfl).2 (by
    by_cases w370381 : v = O
    · rw [w370381]; omega
    by_cases w909415 : v = R
    · have := w354858 R w179815
      rw [w909415]; omega
    have a1 := w538570 v w370381
    by_cases w525842 : v ∈ T
    · have a2 := w624511 _ (Finset.insert_subset w525842 w886459)
      rw [Finset.sum_insert (by simp [w573381, w909415]), Finset.sum_pair w916794] at a2
      rw [s1] at w525842
      omega
    · rw [s1] at w525842
      rw [w243276]; omega)
  obtain ⟨U, w780697, w991243⟩ := w881394 (k := k) h
  rw [w510753.w445574, hP, ← Finset.add_sum_erase _ _ ((w780697 O).2 (by omega)), hO] at w991243
  obtain ⟨Q, hQ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := U.erase O) (f := fun v => v.v121985 h) (by omega)
  obtain ⟨w926827, hQ⟩ := Finset.mem_erase.1 hQ
  have w087246 : Q.w961495 h 1 := (Q.v364476 h0).2 ((w780697 Q).1 hQ)
  exact ⟨h, Q, _, ⟨w510753, by omega, fun a s s' => by have := w962180 P a s; omega⟩, hP, (O.v364476 h0).2 hO.ge, w087246,
    show Q.w961495 _ 1 from id ▸ ((hy Q w926827).v121055 (t1 Q w926827)).mul w087246, by rw [← w747348, ← hl]; ring⟩

end
end w901613.C
