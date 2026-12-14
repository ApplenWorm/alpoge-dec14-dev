import P.M47783
import P.M73985

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.E
open Matrix Finset
open w399838.w059462 (w646213)
theorem w740368 {R n c₁ c₃ c : ℕ} {s η : ℝ} (w669257 : 8192 ≤ R) (nR : n ≤ R) (l1 : c₁ ≤ R) (w166225 : c₃ ≤ R) (s1 : 1 ≤ Real.exp (Real.exp R) * s)
    (s2 : s ≤ 1) (e1 : 1 ≤ Real.exp (Real.exp R) * η) (w972207 : Real.exp (Real.exp (Real.exp (Real.exp R))) ≤ c) : 0 < s ∧ 0 < η ∧
    ∃ u C : ℕ, ((2 : ℝ) ≤ 2 ^ u ∧ (R : ℝ) ≤ 2 ^ u ∧ ((2 : ℝ) ^ c₁) ^ n ≤ 2 ^ u ∧ (η / (2 * (n + 1))) ^ (-s)⁻¹ ≤ 2 ^ u) ∧
      2 * 2 ^ c₁ < Real.exp (η / 2) ^ C ∧ (u * 13 + c₃) * (n + 1) + (n + (R + (R + 1) * n) * ⌈s⌉₊) * C * 2 ≤ c := by
  have Rx : R ≤ Real.exp (Real.exp R) := by linarith [Real.add_one_le_exp (R : ℝ), Real.add_one_le_exp (Real.exp R)]
  have x0 := Real.exp_pos (Real.exp R)
  generalize Real.exp (Real.exp R) = x at *
  have w237649 := (Nat.ceil_lt_add_one x0.le).le.trans (Real.add_one_le_exp x)
  have w763874 := Nat.le_ceil x
  generalize ⌈x⌉₊ = N at *
  have w491011 : R ≤ N := Nat.cast_le.1 (Rx.trans w763874)
  have s0 := (mul_pos_iff_of_pos_left x0).1 (one_pos.trans_le s1)
  have w512593 := (mul_pos_iff_of_pos_left x0).1 (one_pos.trans_le e1)
  have w314287 : (8192 : ℝ) ≤ N := by exact_mod_cast w669257.trans w491011
  have nN : (n : ℝ) ≤ N := by exact_mod_cast nR.trans w491011
  have p : ∀ a ≤ N * N, (2 : ℝ) ^ a ≤ 2 ^ (4 * N ^ 2 * N) := fun a l => pow_le_pow_right₀ one_le_two (l.trans (Nat.mul_le_mul_right _
    (by nlinarith)))
  have q : ∀ a : ℕ, (a : ℝ) ≤ 2 ^ a := fun a => by exact_mod_cast Nat.lt_two_pow_self.le
  refine ⟨s0, w512593, 4 * N ^ 2 * N, 2 * N * (c₁ + 1), ⟨(pow_one _).ge.trans (p 1 (by nlinarith)), (q R).trans (p R (by nlinarith)),
    (pow_mul _ _ _).ge.trans (p _ (Nat.mul_le_mul (l1.trans w491011) (nR.trans w491011))), ?_⟩, ?_, Nat.cast_le.1 (le_trans ?_ w972207)⟩
  · rw [inv_neg, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), pow_mul, ← Real.rpow_natCast _ N]
    refine (Real.rpow_le_rpow (by positivity) (le_trans ?_ (q _)) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (((inv_le_iff_one_le_mul₀ s0).2 s1).trans w763874))
    rw [inv_div, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left (((inv_le_iff_one_le_mul₀ w512593).2 e1).trans w763874) (by positivity)).trans ?_
    push_cast
    nlinarith
  · rw [← pow_succ', pow_mul, ← Real.exp_nat_mul]
    refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ (Real.add_one_lt_exp (ne_of_gt ?_))) two_pos.le c₁.succ_ne_zero <;> push_cast <;>
      nlinarith [mul_le_mul_of_nonneg_right w763874 w512593.le]
  have w624511 : ⌈s⌉₊ ≤ 1 := Nat.ceil_le.2 (s2.trans_eq Nat.cast_one.symm)
  have w966260 : 1 ≤ N := by omega
  have N2 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have w447294 : N ≤ N ^ 3 := Nat.le_self_pow three_ne_zero N
  refine (Nat.cast_le.2 (show _ ≤ (4 * N ^ 2 * N * 13 + N ^ 3) * (N + N) + (N ^ 2 + (N ^ 2 + (N + N) * N) * 1) * (2 * N * (N + N)) * 2 by
    gcongr <;> omega)).trans (le_trans ?_ ((Real.pow_div_factorial_le_exp N (by positivity) 6).trans (Real.exp_le_exp.2 w237649)))
  rw [le_div_iff₀ (by positivity), show (N : ℝ) ^ 6 = N ^ 4 * (N * N) by ring]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (show (138 * 720 : ℝ) ≤ N * N by nlinarith) (by positivity))
  simp only [Nat.factorial]
  push_cast
  ring
variable {n : ℕ} {c : ℝ}
theorem w788086 (h : w646213 c n) : 1 ≤ c ∧ ∀ Q : w427199 n ℝ, Q.PosDef → ∃ (P : w473129 n) (χ : ℕ → ℝ), (∀ i, 0 < χ i) ∧
    (∀ i i', i ≤ i' → i' < n → χ i ≤ χ i') ∧ (∀ i, w555943 Q (P.1ᵀ i) ≤ c * χ i ∧ ∀ m, m i ≠ 0 → χ i ≤ c * w555943 Q (P.1 *ᵥ m)) ∧
    ∀ j (h : j ≤ n), ∏ i ∈ range j, χ i ≤ c * w894435 Q j ∧ w894435 Q j ≤ c * ∏ i ∈ range j, χ i ∧ ∀ (T : ℝ) (Q' : w427199 n ℝ), Q'.PosDef →
      (T • Q - Q').PosSemidef → w894435 Q' j ≤ T ^ j * w894435 Q j ∧ ((T • Q' - Q).PosSemidef → (∀ i i', i < j → j ≤ i' → i' < n →
        c * T ^ (2 * n) * χ i ≤ χ i') → w894435 Q' j = w113447 Q' ((P.1.submatrix id (Fin.castLE h)).map Int.cast)) := by
  obtain ⟨c1, h⟩ := h
  refine ⟨c1, fun Q q => ?_⟩
  obtain ⟨P, χ, w097175, ⟨-, p, w247127, w187560⟩, k⟩ := h Q q
  obtain ⟨χ', e, p'⟩ : ∃ χ' : ℕ → ℝ, (∀ i : Fin n, χ' i = χ i) ∧ ∀ i, 0 < χ' i :=
    ⟨fun i => if h : i < n then χ ⟨i, h⟩ else 1, fun i => dif_pos i.2, fun i => by beta_reduce; split_ifs; exacts [p _, one_pos]⟩
  have c0 := one_pos.trans_le c1
  have t : ∀ m, w555943 Q (P.1 *ᵥ m) = w729349 (w684624 m) ⬝ᵥ ((w810138.w163463 P.1)ᵀ * Q * w810138.w163463 P.1) *ᵥ w729349 (w684624 m) := fun m => by
    rw [w555943, w454314, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (w729349 _), vecMul_transpose]; rfl
  refine ⟨P, χ', p', fun i i' l l' => (e ⟨i, by omega⟩).trans_le ((w097175 l).trans_eq (e ⟨i', l'⟩).symm), fun i => ⟨?_, fun m z => ?_⟩,
    fun j l => ?_⟩
  · rw [e, ← inv_mul_le_iff₀ c0, ← show P.1 *ᵥ Pi.single i 1 = P.1ᵀ i from mulVec_single_one _ _, t,
      show w729349 (w684624 (Pi.single i 1)) = Pi.single i 1 from funext fun a => by by_cases o : a = i <;> simp [w729349, w684624, o], single_one_dotProduct,
      mulVec_single_one]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.2 c0).le).trans (w247127 i i)
  · rw [e, ← inv_mul_le_iff₀ c0, t]
    refine (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (p i).le ?_).trans (single_le_sum
      (fun a _ => mul_nonneg (p a).le (sq_nonneg _)) (mem_univ i))) (inv_pos.2 c0).le).trans (w187560 _)
    simpa [w729349, w684624] using (by exact_mod_cast Int.one_le_abs z : (1 : ℝ) ≤ |(m i : ℝ)|)
  rw [prod_range, show ∏ i : Fin j, χ' i = ∏ i, χ (Fin.castLE l i) from prod_congr rfl fun i _ => e (i.castLE l)]
  exact (k j l).imp_right (.imp_right fun u T Q' a b => (u T Q' a b).imp_right fun v a b => v a fun i i' x y =>
    e i ▸ e i' ▸ b i i' x y i'.2)
variable (h : w347849) (hm : w646213 c n) {s η T : ℝ}
include h hm
theorem w302216 {a : ℕ} (ha : c < 2 ^ a) (s0 : 0 < s) : ∀ (G Z Y : ℝ) (Q : w427199 n ℝ), Q.PosDef → 1 ≤ G → 2 ≤ Y → 0 ≤ Z → Z ≤ Y →
    (∀ a ≠ 0, 1 ≤ Z * w555943 Q a) → v599770 s G Q ≤ Y ^ (n + (a + (a + 1) * n) * ⌈s⌉₊) := by
  obtain ⟨c1, k⟩ := w788086 hm
  intro G Z Y Q q g y z0 z t
  obtain ⟨P, χ, p, -, w, k⟩ := k Q q
  have w223984 : 1 ≤ Y := by linarith
  have w093081 : c ≤ Y ^ a := ha.le.trans (pow_le_pow_left₀ two_pos.le y a)
  refine (sum_le_card_nsmul _ _ (Y ^ ((a + (a + 1) * n) * ⌈s⌉₊)) fun j m => ?_).trans ?_
  · have l := mem_range_succ_iff.1 m
    have m0 := w373205 h q le_rfl l
    have u : 1 ≤ ∏ i ∈ range j, Y ^ (a + 1) * χ i := w720544 fun i o => by
      have o' := (mem_range.1 o).trans_le l
      refine (t (P.1ᵀ ⟨i, o'⟩) fun e => ?_).trans ((mul_le_mul_of_nonneg_left (w ⟨i, o'⟩).1 z0).trans ?_)
      · have := congrFun₂ P.inv_mul ⟨i, o'⟩ ⟨i, o'⟩
        rw [one_apply_eq, show _ = _ ⬝ᵥ P.1ᵀ ⟨i, o'⟩ from mul_apply, e, dotProduct_zero] at this
        exact zero_ne_one this
      · rw [← mul_assoc, pow_succ']
        exact mul_le_mul_of_nonneg_right (mul_le_mul z w093081 (by linarith) (by linarith)) (p i).le
    simp only [v817012, one_pow, prod_const_one, mul_one] at m0
    rw [prod_mul_distrib, prod_const, card_range, ← pow_mul] at u
    have v : (v817012 G Q j)⁻¹ ≤ Y ^ (a + (a + 1) * n) := by
      rw [inv_le_iff_one_le_mul₀ (w373205 h q g l), pow_add, mul_comm (Y ^ a), mul_assoc]
      exact u.trans (mul_le_mul (pow_le_pow_right₀ w223984 (Nat.mul_le_mul_left _ l)) ((k j l).1.trans (mul_le_mul w093081
        (le_mul_of_one_le_right m0.le (w720544 fun i _ => one_le_pow₀ g)) m0.le (by positivity)))
          (prod_pos fun i _ => p i).le (by positivity))
    rw [Real.rpow_neg (w373205 h q g l).le, ← Real.inv_rpow (w373205 h q g l).le, pow_mul, ← Real.rpow_natCast _ ⌈s⌉₊]
    exact (Real.rpow_le_rpow (inv_pos.2 (w373205 h q g l)).le v s0.le).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ w223984) (Nat.le_ceil s))
  rw [card_range, nsmul_eq_mul, pow_add Y n]
  exact mul_le_mul_of_nonneg_right ((by exact_mod_cast Nat.lt_two_pow_self : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n).trans
    (pow_le_pow_left₀ two_pos.le y n)) (by positivity)
theorem w841818 (s0 : 0 < s) (w512593 : 0 < η) (w305028 : η ≤ 1) (T1 : 1 ≤ T) {U : ℝ} (u1 : 2 ≤ U) (w780697 : c ≤ U) (w991243 : T ^ n ≤ U)
    (u4 : (η / (2 * (n + 1))) ^ (-s)⁻¹ ≤ U) : ∃ K : ℝ, 1 ≤ K ∧ K ≤ U ^ 13 ∧ ∀ (H : ℝ) (Q : w427199 n ℝ) (ι : Type) [Fintype ι]
    (Q' : ι → w427199 n ℝ), 1 ≤ H → Q.PosDef → (∀ p, (Q' p).PosDef ∧ (T • Q - Q' p).PosSemidef ∧ (T • Q' p - Q).PosSemidef) →
    (∀ j (B : Matrix (Fin n) (Fin (j + 1)) ℤ), (B.map (Int.cast : ℤ → ℝ)).rank = j + 1 → (∀ k, w555943 Q (Bᵀ k) < 1 ∧
      ∀ w, w555943 Q w ≤ H * w555943 Q (Bᵀ k) → ∃ z, w = B *ᵥ z) →
        ∑ p, w113447 (Q' p) (B.map Int.cast) ^ (-s) ≤ (1 - η) * Fintype.card ι * w113447 Q (B.map Int.cast) ^ (-s)) →
    (∀ a ≠ 0, 1 ≤ (K * H) ^ (n + 1) * w555943 Q a) ∨ ∑ p, v599770 s (K * H) (Q' p) ≤ (1 - η / 2) * Fintype.card ι * v599770 s (K * H) Q := by
  obtain ⟨c1, k⟩ := w788086 hm
  obtain ⟨ε, e2, e1, e⟩ : ∃ ε ≤ U, 1 ≤ ε ∧ ε ^ (-s) = η / (2 * (n + 1)) := ⟨_, u4,
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
      (inv_nonpos.2 (by linarith)), Real.rpow_inv_rpow (by positivity) (by linarith)⟩
  have t1 := one_le_pow₀ (n := n) T1
  have t2 := one_le_pow₀ (n := 2 * n) T1
  obtain ⟨L, hL⟩ : ∃ L, L = c * (T ^ n * ε * c) := ⟨_, rfl⟩
  have o := fun {a b : ℝ} => one_le_mul_of_one_le_of_one_le (a := a) (b := b)
  have L1 : 1 ≤ L := hL ▸ o c1 (o (o t1 e1) c1)
  have K1 := o (o L1 L1) (o (o c1 t2) (o one_le_two c1))
  refine ⟨_, K1, by
    rw [hL, two_mul n, pow_add, show U ^ 13 = U * (U * U * U) * (U * (U * U * U)) * (U * (U * U) * (U * U)) by ring]
    gcongr, fun H Q ι _ Q' H1 q q' w130284 => or_iff_not_imp_left.2 fun w408590 => ?_⟩
  clear u1 w780697 w991243 u4 e2
  have w979360 := o K1 H1
  generalize hG : _ * H = G at w979360 w408590
  obtain ⟨P, χ, p, w097175, w, k'⟩ := k Q q
  have m0 := fun j l => w373205 h q w979360 (j := j) l
  have a0 : ∀ j ∈ range (n + 1), 0 ≤ v817012 G Q j ^ (-s) := fun j m => Real.rpow_nonneg (m0 j (mem_range_succ_iff.1 m)).le _
  have w160042 : 0 ≤ v599770 s G Q := sum_nonneg a0
  have w459173 : ∀ j, 0 < ∏ i ∈ range j, G ^ (n - i) := fun j => by positivity
  have sj : ∀ a, ∃ m, a = P.1 *ᵥ m := fun a => ⟨P⁻¹.1 *ᵥ a, by rw [mulVec_mulVec, P.mul_inv, one_mulVec]⟩
  simp only [v599770]
  rw [sum_comm]
  refine (sum_le_sum (g := fun j => (1 - η) * Fintype.card ι * v817012 G Q j ^ (-s) + Fintype.card ι * (η / (2 * (n + 1)) * v599770 s G Q))
    fun j m => ?_).trans_eq (by rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, v599770]; push_cast; field_simp; ring)
  have l := mem_range_succ_iff.1 m
  by_cases w726247 : ∀ j' ≤ n, v817012 G Q j ≤ T ^ n * ε * v817012 G Q j'
  swap
  · obtain ⟨j', l', b⟩ : ∃ j' ≤ n, T ^ n * ε * v817012 G Q j' < v817012 G Q j := by simpa using w726247
    refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (a0 j m))
      ((sum_le_card_nsmul _ _ _ fun r _ => ?_).trans_eq (nsmul_eq_mul _ _))
    obtain ⟨_, _, -, -, -, u⟩ := k _ (q' r).1
    have v := mul_le_mul_of_nonneg_right ((u j l).2.2 T Q q (q' r).2.2).1 (w459173   j).le
    rw [mul_assoc] at b v
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) (m0 j' l'))           (le_of_mul_le_mul_left (b.le.trans (v.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ T1 l) (w373205 h (q' r).1       w979360 l).le))) (by linarith)) (by linarith)).trans ?_
    rw [Real.mul_rpow (by linarith) (m0 j' l').le, e]
    exact mul_le_mul_of_nonneg_left (single_le_sum a0 (mem_range_succ_iff.2          l')) (by positivity)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have v0 : ∀ j, 0 < ∏ i ∈ range j, χ i * G ^ (n - i) := fun j => prod_pos fun i _ => mul_pos (p i) (by positivity)
  have w321856 : ∀ j' ≤ n, ∏ i ∈ range j, χ i * G ^ (n - i) ≤ L * ∏ i ∈ range j', χ i * G ^ (n - i) := fun j' l' => by
    rw [prod_mul_distrib, prod_mul_distrib, hL]
    refine (mul_le_mul_of_nonneg_right (k' j l).1 (w459173 j).le).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left
      ((w726247 j' l').trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (k' j' l').2.1 (w459173 j').le) (by positivity)))
        (by linarith)).trans_eq (by ring)))
  have up : ∀ i, j ≤ i → i < n → 1 ≤ L * (χ i * G ^ (n - j)) := fun i a b => by
    have := w321856 (j + 1) (by omega)
    rw [prod_range_succ, mul_left_comm, le_mul_iff_one_le_right (v0 j)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w097175 j i a b) (by positivity)) (by linarith))
  have cG : L * L * (c * T ^ (2 * n)) ≤ G ∧ L * L * (2 * c * c * H) ≤ G := hG ▸ ⟨
    (le_mul_of_one_le_right (by positivity) (o (o one_le_two c1) H1)).trans_eq (by ring),
    (le_mul_of_one_le_right (by positivity) t2).trans_eq (by ring)⟩
  have w809109 : 2 * (c * L) ≤ G := (le_mul_of_one_le_right (by positivity) (o L1 (o c1 H1))).trans (le_of_eq_of_le (by ring) cG.2)
  rcases j with _ | j
  · refine absurd (fun a z => ?_) w408590
    obtain ⟨m, rfl⟩ := sj a
    obtain ⟨i, z⟩ := Function.ne_iff.1 (show m ≠ 0 from fun u => z (by rw [u, mulVec_zero]))
    have u := (w i).2 m z
    have u0 := (mul_pos_iff_of_pos_left (one_pos.trans_le c1)).1 ((p i).trans_le u)
    refine (up i i.1.zero_le i.2).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (by positivity))
      (by linarith)).trans ?_)
    rw [Nat.sub_zero, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left w809109 (mul_pos (pow_pos (one_pos.trans_le w979360) n) u0).le, (by positivity : 0 ≤ G ^ n * G * w555943 Q _)]
  have w807418 : ∀ i ≤ j, G * χ i * G ^ (n - (j + 1)) ≤ L := fun i a => by
    have := w321856 j (by omega)
    rw [prod_range_succ, mul_comm L, mul_le_mul_iff_right₀ (v0 j), show n - j = n - (j + 1) + 1 by omega, pow_succ'] at this
    exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right (w097175 i j a (by omega)) (by positivity)).trans this)
  have w938749 : ∀ i i' (R : ℝ), i < j + 1 → j + 1 ≤ i' → i' < n → L * L * R ≤ G → R * χ i ≤ χ i' := fun i i' R a b b' r => by
    have := p i
    have := p i'
    refine le_of_mul_le_mul_left (((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right r (p i).le)).trans
      ((le_mul_of_one_le_right (by positivity) (up i' b b')).trans ?_)) (by positivity : 0 < L * L)
    exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left (w807418 i (by omega)) (by positivity : 0 ≤ L * χ i')).trans_eq (by ring))
  have eq := fun Q' a b b' => ((k' _ l).2.2 T Q' a b).2 b' fun i i' a b b' => w938749 i i' _ a b b' cG.1
  have w150603 : (T • Q - Q).PosSemidef := by simpa only [sub_smul, one_smul] using q.posSemidef.smul (sub_nonneg.2 T1)
  have w586492 := fun (Q' : w427199 n ℝ) (a : Q'.PosDef) => ((mul_pos_iff_of_pos_right (w459173 _)).1 (w373205 h a w979360 l)).le
  simp only [v817012, Real.mul_rpow (w586492 _ q) (w459173 _).le, fun r => Real.mul_rpow (w586492 _ (q' r).1) (w459173 (j + 1)).le (z := -s)]
  rw [← sum_mul, ← mul_assoc, eq Q q w150603 w150603, sum_congr rfl fun r _ => by rw [eq _ (q' r).1 (q' r).2.1 (q' r).2.2]]
  refine mul_le_mul_of_nonneg_right (w130284 j _ ((rank_le_width _).antisymm ?_) fun i => ?_) (Real.rpow_nonneg (w459173 _).le _)
  · have := rank_mul_le_right ((P⁻¹.1.submatrix (Fin.castLE l) id).map (Int.castRingHom ℝ))
      ((P.1.submatrix id (Fin.castLE l)).map (Int.castRingHom ℝ))
    rwa [← Matrix.map_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, P.inv_mul, submatrix_one _ (Fin.castLE_injective l),
      Matrix.map_one _ (map_zero _) (map_one _), rank_one, Fintype.card_fin] at this
  have u : w555943 Q ((P.1.submatrix id (Fin.castLE l))ᵀ i) ≤ c * χ i := (w (i.castLE l)).1
  have := p i
  refine ⟨u.trans_lt ?_, fun a b => ?_⟩
  · have := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w979360)).trans (w807418 i (by omega))
    nlinarith [mul_le_mul_of_nonneg_right w809109 (p i).le, (by positivity : 0 < c * L * χ i)]
  obtain ⟨m, rfl⟩ := sj a
  refine ⟨m ∘ Fin.castLE l, funext fun r => (Fintype.sum_of_injective _ (Fin.castLE_injective l) _ _ (fun i' z => ?_) fun _ => rfl).symm⟩
  rw [show m i' = 0 from by_contra fun z' => ?_, mul_zero]
  have := (w938749 i i' _ i.2 (not_lt.1 fun y => z ⟨⟨i', y⟩, rfl⟩) i'.2 cG.2).trans (((w i').2 m z').trans (mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_left u (by linarith))) (by linarith)))
  nlinarith [(by positivity : 0 < c * c * H * χ i)]
end w581521.w926680.E
