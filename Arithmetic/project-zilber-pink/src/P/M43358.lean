import P.M11511
import P.M03544

set_option autoImplicit false
noncomputable section
namespace w581521.H.w047103
open Polynomial w399838.w624951.v532899
open w399838.K (w219439 o097893 w975141)
theorem w976684 : w399838.w624951.w687109 := fun r f b dg cf hf hd => by
  classical
  have : w219439 (w975141 b) f.natDegree 0 := ⟨dg⟩
  have : w219439 (w975141 b) (f.coeff 0).natAbs 0 := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (cf 0))⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (Bool → Fin f.natDegree) = n := ⟨_, rfl⟩
  have : w219439 (w975141 b) n 1 := ⟨hn ▸ o097893 _ _ _⟩
  obtain ⟨R, w588463, w678882, w355143⟩ := w100542 hf hd cf hn
  obtain ⟨c, _, hc₀⟩ : w218171 (w975141 b) 9 fun U => n.factorial * (U + 2 * r) ^ n := w785210.ex (by
    repeat' with_reducible first
      | exact w785210.const (o097893 _ _ _) | exact w785210.v011996 | apply w785210.add | apply w785210.mul | refine w785210.pow ?_ (o097893 _ _ _))
  have hc := fun U h u e => (w678882 U h e).trans (hc₀ U u)
  obtain ⟨T, _, hT⟩ : ∃ T : ℕ, w219439 (w975141 b) T 9 ∧ ∀ h : ℤ, T ≤ h.natAbs → R.eval h ≠ 0 ∧ f.divX.eval h ≠ 0 :=
    ⟨n * (2 * r) + r + 2, ⟨o097893 _ _ _⟩, fun h e => ⟨fun z => by have := w355143 h z; omega, fun z => by
      have := (w399838.K.v783589.w085240 r _ (w399838.K.P.w174985 (Int.castRingHom ℂ) (z := h) ⟨f.divX, fun e => hd.ne' (by
        rw [divX_eq_zero_iff.1 e, natDegree_C]), natDegree_divX_le.trans dg, fun i => coeff_divX (p := f) ▸ cf _,
          (congrFun (coe_aeval_eq_eval h) _).trans z⟩)).1
      rw [eq_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at this
      have : h.natAbs ≤ r + 1 := by exact_mod_cast this
      omega⟩⟩
  obtain ⟨c', lc, hc'⟩ : w218171 (w975141 b) 30 fun Z => (T * (4 * Z) + 2) ^ (c * 4) + ((f.coeff 0).natAbs + T + 1) + T * (4 * Z) := w785210.ex (by
    repeat' with_reducible first
      | exact w785210.const (o097893 _ _ _) | exact w785210.v011996 | apply w785210.add | apply w785210.mul | refine w785210.pow ?_ (o097893 _ _ _))
  refine ⟨c', lc.le, fun Z N w512847 w314287 hN => by_contra fun H => ?_⟩
  specialize hc (T * (4 * Z) + 2)
  specialize hc' Z w512847
  have w383021 : ∀ h : ℤ, h.natAbs ≤ 4 * Z → (R.eval (T * h)).natAbs ≤ (T * (4 * Z) + 2) ^ c := fun h e =>
    hc _ (Nat.le_add_left _ _) (by rw [Int.natAbs_mul]; exact (Nat.mul_le_mul_left T e).trans (Nat.le_add_right _ _))
  have w851666 : 0 < (T * (4 * Z) + 2) ^ c := by positivity
  simp only [pow_mul] at hc'
  generalize (T * (4 * Z) + 2) ^ c = U at hc' w383021 w851666
  let a := fun i : ℕ => U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i
  let F := fun i => (f.eval (a i : ℤ)).natAbs
  have w459039 : ∀ i, U ^ 4 + 1 ≤ F i := fun i => by
    have h1 := Nat.le_mul_of_pos_right (a i) (Int.natAbs_pos.2 (hT (a i) (by simp only [a, Int.natAbs_natCast]; omega)).2)
    have h2 := congrArg (eval (a i : ℤ)) (X_mul_divX_add f)
    have h3 := Int.natAbs_mul (a i) (f.divX.eval (a i : ℤ))
    rw [eval_add, eval_mul, eval_X, eval_C] at h2
    have h4 : a i = U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i := rfl
    rw [Int.natAbs_natCast] at h3
    simp only [F, ← h2]
    omega
  have w042989 : ∀ i, F i ≠ 0 := fun i => (Nat.succ_pos _).trans_le (w459039 i) |>.ne'
  let S := Finset.range Z ∪ N.natAbs.primeFactors
  have S1 : S.card ≤ 2 * Z := by
    have h1 : 2 ^ N.natAbs.primeFactors.card ≤ 2 ^ Z := (Finset.pow_card_le_prod _ id 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le).trans ((Nat.le_of_dvd (Int.natAbs_pos.2 w314287) (Nat.prod_primeFactors_dvd _)).trans
        (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast hN))
    have h2 := Finset.card_union_le (Finset.range Z) N.natAbs.primeFactors
    rw [Nat.pow_le_pow_iff_right one_lt_two] at h1
    rw [Finset.card_range] at h2
    exact h2.trans (by omega)
  have w649985 : ∀ p, p.Prime → p ∉ S → ∀ i < 4 * Z, ¬ p ∣ F i := fun p hp hS i hi e => H ⟨p, a i, hp,
    not_lt.1 fun c => hS (Finset.mem_union_left _ (Finset.mem_range.2 c)), fun c => hS (Finset.mem_union_right _
      (hp.mem_primeFactors (Int.natCast_dvd.1 c) (Int.natAbs_ne_zero.2 w314287))), by
        rw [Nat.abs_cast]
        exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_left T hi.le) _).trans hc', Int.natAbs_ne_zero.1 (w042989 i), Int.natCast_dvd.2 e⟩
  choose j w630743 w367541 using fun p : ℕ => Finset.exists_max_image (Finset.range (4 * Z)) (fun i => (F i).factorization p)
    ⟨0, Finset.mem_range.2 (by omega)⟩
  let W := (Finset.Icc (-(4 * Z) : ℤ) (4 * Z)).erase 0
  have w492572 : ∀ h ≠ 0, (R.eval (T * h : ℤ)).natAbs ≠ 0 := fun h e => Int.natAbs_ne_zero.2 (hT _ (by
    rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_right T (Int.natAbs_pos.2 e))).1
  have w352017 := Finset.prod_ne_zero_iff.2 fun h (e : h ∈ W) => w492572 h (Finset.mem_erase.1 e).1
  have w269440 : ∏ i ∈ Finset.range (4 * Z) \ S.image j, F i ∣ ∏ h ∈ W, (R.eval (T * h : ℤ)).natAbs := by
    refine (Nat.factorization_prime_le_iff_dvd (Finset.prod_ne_zero_iff.2 fun i _ => w042989 i) w352017).1 fun p hp => ?_
    rw [Nat.factorization_prod_apply fun i _ => w042989 i, Nat.factorization_prod_apply fun h e => w492572 h (Finset.mem_erase.1 e).1]
    by_cases hS : p ∈ S
    swap
    · exact (Finset.sum_eq_zero fun i hi => Nat.factorization_eq_zero_of_not_dvd
        (w649985 p hp hS i (Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1))).trans_le (Nat.zero_le _)
    have ne : ∀ i ∈ Finset.range (4 * Z) \ S.image j, (i : ℤ) - j p ≠ 0 := fun i hi e =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_image.2 ⟨p, hS, by omega⟩)
    refine (Finset.sum_le_sum (g := fun i : ℕ => (R.eval (T * ((i : ℤ) - j p))).natAbs.factorization p) fun i hi => ?_).trans
      ((Finset.sum_image (f := fun h => (R.eval (T * h : ℤ)).natAbs.factorization p) (g := fun i : ℕ => (i : ℤ) - j p)
        fun i _ i' _ e => by simpa using e).ge.trans (Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun i hi => ?_)))
    · have := w588463 _ (a i) (a (j p)) (Int.natCast_dvd.2 (Nat.ordProj_dvd (F i) p)) (Int.natCast_dvd.2
        ((hp.pow_dvd_iff_le_factorization (w042989 _)).2 (w367541 p i (Finset.mem_sdiff.1 hi).1)))
      rw [show (a i : ℤ) - a (j p) = T * (i - j p) by simp only [a]; push_cast; ring] at this
      exact (hp.pow_dvd_iff_le_factorization (w492572 _ (ne i hi))).1 (Int.natCast_dvd.1 this)
    · have h1 := Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1
      have h2 := Finset.mem_range.1 (w630743 p)
      exact Finset.mem_erase.2 ⟨ne i hi, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have c1 : 2 * Z ≤ (Finset.range (4 * Z) \ S.image j).card := by
    have h1 := Finset.le_card_sdiff (S.image j) (Finset.range (4 * Z))
    have h2 := Finset.card_image_le (s := S) (f := j)
    rw [Finset.card_range] at h1
    omega
  have c2 : W.card = 4 * (2 * Z) := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
    omega
  refine (Nat.pow_lt_pow_left (Nat.lt_succ_self (U ^ 4)) (n := 2 * Z) (by omega)).not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos _) c1).trans ((Finset.pow_card_le_prod _ _ _ fun i _ => w459039 i).trans
      ((Nat.le_of_dvd w352017.bot_lt w269440).trans ((Finset.prod_le_pow_card _ _ U fun h e => w383021 h ?_).trans_eq (by rw [c2, pow_mul])))))
  have := Finset.mem_Icc.1 (Finset.mem_erase.1 e).2
  omega
end w581521.H.w047103

namespace w581521.w624951.w172655
open Matrix w581521.N w581521.N.w334136 w810138.w250134 w399838.w624951.v532899
open Finsupp (degree single)
open w399838.K (w219439 o097893 w975141)
theorem w802270 : w399838.w624951.w159975 := fun r k N j b l => by
  have : w219439 (w975141 b) N 0 := ⟨le_of_add_le_left l⟩
  have : w219439 (w975141 b) j 0 := ⟨le_of_add_le_right l⟩
  obtain ⟨c, lc, hc⟩ : w218171 (w975141 b) 30 fun X =>
    (2 * X + X + (N + 1).factorial) * (1 + (((((1 + 1) * N + 1) * j + (1 + 2 * X) + 1) * (N + 1) + 1) +
    ((1 + 1) * (N + 1) + 1 + 1) * (j - 1) + 1)) := w785210.ex (by
    repeat' with_reducible first
      | exact w785210.const (o097893 _ _ _) | exact w785210.v011996 | apply w785210.add | apply w785210.mul | refine w785210.pow ?_ (nb _ _ _))
  refine ⟨c, lc.le, fun A _ _ R κ ι φ ψ T z M H h1 h2 => ?_⟩
  have m1 : M + 1 ≤ M + H + 2 ∧ H ≤ M + H + 2 ∧ 2 ≤ M + H + 2 := by omega
  generalize M + H + 2 = X at m1
  obtain ⟨D, d1, d2, d3, w485701⟩ : ∃ D, (N + 1).factorial ≤ D ∧ 2 ^ M ∣ D ∧ D ≤ 2 ^ (2 * X + X + (N + 1).factorial) ∧
      ∀ a ∈ R.w515110 φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}, w224615 k (D ^ 1) a := by
    obtain ⟨D, a1, a2, a3⟩ := w689697 h2
    refine ⟨D * 2 ^ M * (N + 1).factorial, Nat.le_mul_of_pos_left _ (by positivity), (dvd_mul_left _ _).mul_right _, ?_,
      fun a ha => (a3 a ha).up ⟨_, by rw [pow_one, mul_assoc]⟩ (by positivity)⟩
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (Nat.pow_le_pow_right two_pos (by omega))) Nat.lt_two_pow_self.le
  have d0 := (Nat.factorial_pos _).trans_le d1
  have w247127 : ∀ i, w654877 k R 1 (M + 1) (D ^ 1) (φ i) := fun i => w719129.2 fun w hw => w485701 _ (.inl ⟨i, w, hw, rfl⟩)
  have w187560 : ∀ g a b, w224615 k (D ^ 1) (T g a b) := fun g a b => w485701 _ (.inr (.inr ⟨g, a, b, rfl⟩))
  have w850106 : ∀ g i, w654877 k R 1 (M + 1) (D ^ (((1 + 1) * N + 1) * j + (1 + 2 * X))) ((T g).det ^ j • ψ g (φ i)) := fun g i => by
    rw [pow_add, pow_mul]
    exact (w719129.2 fun w hw => w224615.le (pow_add D _ _ ▸ w493655 (h1 g) (w187560 g) (N.le_succ.trans ((Nat.self_le_factorial _).trans d1)) w _
      fun u c => w719129.1 (w247127 i) u (c.trans_le hw)) d0 (by omega)).smul ((w009344 ((Nat.factorial_le N.le_succ).trans d1) (w187560 g)).pow j)
  refine w519644 (pow_pos d0 _) ((Nat.pow_le_pow_left d3 _).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos (hc X m1.2.2)))) ?_
  rintro _ (⟨i, w, hw, rfl⟩ | ⟨p, w, hw, rfl⟩)
  · exact (w719129.1 (w247127 i) w (hw.trans M.le_succ)).le d0 le_self_add
  · rw [pow_add]
    refine w719129.1 (((w934180 (fun i => ?_) d1 d2).mul ((w934180 (fun i => w247127 _) d1 d2).pow d0 one_pos d2 _) d0 one_pos d2).smul
      (w485701 z (.inr (.inl rfl)))) w hw
    rw [Function.update_apply]
    split_ifs
    exacts [w850106 _ _, (w247127 _).le d0 one_pos (by omega)]
end w581521.w624951.w172655
