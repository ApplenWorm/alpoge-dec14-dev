import P.M45729
import P.M79974
import P.M45247

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w308390
open MvPolynomial Finset w060607
open w810138.w250134 (w418758 w047994 w645496)
open w581521.Z.w328453 (w046264 w218667)
section
variable {k : Type} [Field k] {v : AbsoluteValue k ℝ} {E B : ℝ} (e : 1 ≤ E) (u : ∀ p q, v (p + q) ≤ E * max (v p) (v q))
include e u
theorem w387907 {ι : Type} (t : Finset ι) {f : ι → k} (b : 0 ≤ B) (h : ∀ i ∈ t, v (f i) ≤ B) : v (∑ i ∈ t, f i) ≤ E ^ t.card * B := by
  induction t using Finset.cons_induction with
  | empty => simpa using b
  | cons a t m ih =>
    rw [sum_cons, card_cons, pow_succ', mul_assoc]
    exact (u _ _).trans (mul_le_mul_of_nonneg_left (max_le ((h a (mem_cons_self _ _)).trans (le_mul_of_one_le_left b (one_le_pow₀ e)))
      (ih fun i m => h i (mem_cons_of_mem m))) (one_pos.le.trans e))
theorem w213143 {m : ℤ} {R : ℕ} (h : m.natAbs ≤ R) : v m ≤ E ^ R := by
  have : ∀ n : ℕ, v n ≤ E ^ n := fun n => by simpa using w387907 e u (range n) (f := fun _ => 1) one_pos.le fun _ _ => by simp
  refine le_trans ?_ (pow_le_pow_right₀ e h)
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg <;> simpa using this n
theorem v485831 {a : ℕ → k} {d R : ℕ} {x : k} (l : d ≤ R) (h : ∑ i ∈ range (d + 1), a i * x ^ i = 0) (b : ∀ i, v (a i) ≤ B) :
    v (a d * x) ≤ E ^ R * B := by
  have w277002 := (v.nonneg _).trans (b 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e l) w277002)
  obtain z | z := le_total (v x) 1
  · exact (map_mul v _ _).trans_le ((mul_le_of_le_one_right (v.nonneg _) z).trans ((b d).trans (le_mul_of_one_le_left w277002 (one_le_pow₀ e))))
  obtain _ | d := d
  · rw [show a 0 = 0 by simpa using h]
    simpa using w277002
  have p := pow_pos (one_pos.trans_le z) d
  have := w387907 e u (range (d + 1)) (f := fun i => a i * x ^ i) (mul_nonneg w277002 p.le) fun i m => by
    rw [map_mul, map_pow]
    exact mul_le_mul (b i) (pow_le_pow_right₀ z (Nat.lt_succ_iff.1 (mem_range.1 m))) (by positivity) w277002
  rw [sum_range_succ, add_eq_zero_iff_eq_neg] at h
  rw [h, v.map_neg, pow_succ' x, ← mul_assoc, map_mul, map_pow, card_range, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this p
end
theorem v146156 : w064892 := fun k σ _ R Q v s y ω w641148 n al w097175 dq w603763 s0 u hy eq => by
  have e := Real.one_le_exp s0
  have w456038 : ∀ c : k, w123946 R (c : ℂ) → v (R.factorial * c) ≤ Real.exp s ^ (R.factorial + R + R) := fun c ⟨P, p0, d, b, z⟩ => by
    have b' : ∀ i, (P.coeff i).natAbs ≤ R := fun i => by
      have := b i
      rw [← Int.natCast_natAbs] at this
      exact_mod_cast this
    obtain ⟨m, hm⟩ : P.coeff P.natDegree ∣ (R.factorial : ℤ) :=
      Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (mt Polynomial.leadingCoeff_eq_zero.1 p0)) (b' _)))
    have := v485831 e u (a := fun i => (P.coeff i : k)) (x := c) d (Subtype.ext (by
      simpa [Polynomial.aeval_eq_sum_range] using z)) fun i => w213143 e u (b' i)
    rw [← Int.cast_natCast, hm, Int.cast_mul, mul_right_comm, mul_comm, map_mul, add_assoc, pow_add, pow_add]
    exact mul_le_mul (w213143 e u (Nat.le_of_dvd R.factorial_pos (Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ hm.symm)))) this (v.nonneg _)
      (by positivity)
  let q : ℕ → k := fun i => ∑ m ∈ (Q.coeff i).support, ⟨_, al _ ((w603763 i).2 m)⟩ * ∏ j, y j ^ m j
  have hq : ∀ i, (q i : ℂ) = eval (fun j => (y j : ℂ)) (Q.coeff i) := fun i => by simp [q, eval_eq']
  have := v485831 e u (a := fun i => R.factorial * q i) (x := ω) (B := Real.exp s ^ w857491 R * Real.exp s ^ (R.factorial + R + R)) dq (by
    simp only [mul_assoc, ← mul_sum]
    refine mul_eq_zero_of_right _ (Subtype.ext ?_)
    simpa [hq, Polynomial.eval₂_eq_sum_range] using eq) fun i => by
      simp only [q, mul_sum, ← mul_assoc]
      refine (w387907 e u _ (by positivity) fun m _ => ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e (w919638 n (w603763 i).1))
        (by positivity))
      rw [map_mul, map_prod]
      exact (mul_le_of_le_one_right (v.nonneg _) (prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => by
        rw [map_pow]; exact pow_le_one₀ (v.nonneg _) (hy j))).trans (w456038 _ ((w603763 i).2 m))
  rw [show q Q.natDegree = 1 from Subtype.ext ((hq _).trans (by rw [w097175.coeff_natDegree, map_one]; rfl)), mul_one, ← pow_add,
    ← pow_add] at this
  rw [Real.exp_nat_mul]
  refine this.trans (pow_le_pow_right₀ e (le_trans ?_ (w461592 (k := 2) w641148)))
  have := w414567 R
  have : 3 * R + 3 ≤ w857491 R := by nlinarith [v032406 R]
  exact le_trans (by omega) (v904578 (a := 3) (x := w857491 R) (by omega) le_rfl)

variable {σ τ K : Type} [Field K] {f g : MvPolynomial σ ℤ} {N M : ℕ} {e : σ → K} {p q : K}
def w117227 (N : ℕ) (f : MvPolynomial σ ℤ) : Prop := w418758 f N (2 ^ N)
theorem w117227.up (h : w418758 f N (2 ^ M)) {L : ℕ} (l : N ≤ L) (l' : M ≤ L) : w117227 L f := fun t ρ a b => (h t ρ a b).trans
  (mul_le_mul (pow_le_pow_right₀ one_le_two l') (pow_le_pow_right₀ a l) (by positivity) (by positivity))
theorem w117227.mul (h : w117227 N f) (h' : w117227 M g) : w117227 (N + M) (f * g) := fun t ρ a b => by
  rw [map_mul, norm_mul, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h t ρ a b) (h' t ρ a b) (norm_nonneg _) (by positivity)
theorem w117227.add (h : w117227 N f) (h' : w117227 N g) : w117227 (N + 1) (f + g) := w117227.up (N := N) (M := N + 1) (fun t ρ a b => by
  rw [map_add, pow_succ]
  linarith [norm_add_le (aeval t f) (aeval t g), h t ρ a b, h' t ρ a b]) (Nat.le_succ N) le_rfl
theorem w117227.v480196 (h : w117227 N f) : w117227 N (-f) := fun t ρ a b => by rw [map_neg, norm_neg]; exact h t ρ a b
theorem w117227.w876644 (h : w117227 N f) (r : σ → τ) : w117227 N (rename r f) := fun t ρ a b => by rw [aeval_rename]; exact h _ ρ a fun i => b _
theorem w117227.w107538 (w042049 : w645496) (h : w117227 N f) (i : σ) : w117227 (N + N) (pderiv i f) :=
  w117227.up (N := N) (M := N + N) (by rw [pow_add]; exact (w042049 σ f N _ i).1 h) (Nat.le_add_right _ _) le_rfl
theorem w173465 : w117227 N (1 : MvPolynomial σ ℤ) := w117227.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
theorem w410564 : w117227 N (0 : MvPolynomial σ ℤ) := w117227.up (N := 0) (M := 0) (fun _ _ _ _ => by simp) N.zero_le N.zero_le
def w196953 (e : σ → K) (N : ℕ) (q : K) : Prop := ∃ a b, w117227 N a ∧ w117227 N b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
theorem w117227.v099498 (h : w117227 N f) : w196953 e N (aeval e f) := ⟨f, 1, h, w173465, by simp, by simp⟩
theorem w322674 : w196953 e N 0 := by simpa using (w410564 (N := N)).v099498 (e := e)
theorem w867806 : w196953 e N 1 := by simpa using (w173465 (N := N)).v099498 (e := e)
theorem w196953.up (h : w196953 e N q) (l : N ≤ M) : w196953 e M q := let ⟨a, b, x, y, z⟩ := h; ⟨a, b, w117227.up x l l, w117227.up y l l, z⟩
theorem w196953.mul (h : w196953 e N p) (h' : w196953 e M q) : w196953 e (N + M) (p * q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * a', b * b', x.mul x', y.mul y', by rw [map_mul]; exact mul_ne_zero z z', by rw [map_mul, map_mul, ← w, ← w']; ring⟩
theorem w196953.add (h : w196953 e N p) (h' : w196953 e M q) : w196953 e (N + M + 1) (p + q) :=
  let ⟨a, b, x, y, z, w⟩ := h
  let ⟨a', b', x', y', z', w'⟩ := h'
  ⟨a * b' + b * a', b * b', (x.mul y').add (y.mul x'), w117227.up (y.mul y') (Nat.le_succ _) (Nat.le_succ _),
    by rw [map_mul]; exact mul_ne_zero z z', by rw [map_add, map_mul, map_mul, map_mul, ← w, ← w']; ring⟩
theorem w196953.v480196 (h : w196953 e N q) : w196953 e N (-q) := let ⟨a, b, x, y, z, w⟩ := h; ⟨-a, b, x.v480196, y, z, by rw [map_neg, neg_mul, w]⟩
theorem w196953.v308409 (h : w196953 e N q) : w196953 e N q⁻¹ := by
  obtain rfl | t := eq_or_ne q 0
  · rwa [inv_zero]
  obtain ⟨a, b, x, y, z, w⟩ := h
  exact ⟨b, a, y, x, w ▸ mul_ne_zero t z, by rw [← w, inv_mul_cancel_left₀ t]⟩
theorem w096633 (t : Finset τ) {x : τ → K} (h : ∀ i, w196953 e N (x i)) : w196953 e (t.card * (N + 1)) (∑ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact w322674
  | cons a t m ih => rw [sum_cons, card_cons]; exact ((h a).add ih).up (le_of_eq (by ring))
theorem w926902 (t : Finset τ) {x : τ → K} (h : ∀ i, w196953 e N (x i)) : w196953 e (t.card * N) (∏ i ∈ t, x i) := by
  induction t using Finset.cons_induction with
  | empty => exact w867806
  | cons a t m ih => rw [prod_cons, card_cons]; exact ((h a).mul ih).up (le_of_eq (by ring))
theorem w660373 {s : ℕ} {A : Matrix (Fin s) (Fin s) K} (h : ∀ i j, w196953 e N (A i j)) : w196953 e (s.factorial * (s * N + 1)) A.det := by
  rw [Matrix.det_apply']
  refine (w096633 (N := s * N) univ fun π => ?_).up (by simp [Fintype.card_perm])
  have := w926902 univ fun i => h (π i) i
  rw [card_univ, Fintype.card_fin] at this
  obtain z | z := Int.units_eq_one_or π.sign <;> rw [z]
  · simpa using this
  · simpa using this.v480196
variable [CharZero K] [Fintype σ] (d : Derivation ℚ K K)
theorem v113546 (x : σ → K) (P : MvPolynomial σ ℤ) : d (aeval x P) = ∑ j, aeval x (pderiv j P) * d (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, pderiv_C, map_zero, zero_mul, sum_const_zero]; rw [eq_intCast, d.map_intCast]
  | add p q a b => simp only [map_add, a, b, add_mul, sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, a, map_add, add_mul, sum_add_distrib, pderiv_X, Pi.single_apply, mul_sum,
      mul_assoc, apply_ite (aeval x), map_one, map_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
theorem w196953.w107538 (w042049 : w645496) (n : Fintype.card σ ≤ N) (l : 1 ≤ N) (b : ∀ j, w196953 e (N + N) (d (e j))) (h : w196953 e N q) : w196953 e (13 * N ^ 2) (d q) := by
  have k : ∀ a, w117227 N a → w196953 e (N * (4 * N + 1)) (d (aeval e a)) := fun a x => by
    rw [v113546]
    exact (w096633 univ fun j => (x.w107538 w042049 j).v099498.mul (b j)).up (Nat.mul_le_mul n (by omega))
  obtain ⟨a, c, x, y, z, w⟩ := id h
  have t := congrArg d w
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at t
  rw [show d q = (d (aeval e a) + -(q * d (aeval e c))) * (aeval e c)⁻¹ by rw [← t]; field_simp; ring]
  exact (((k a x).add (h.mul (k c y)).v480196).mul y.v099498.v308409).up (by nlinarith)
theorem w566256 (p1 : w047994) (w042049 : w645496) : w819712 := fun K κ _ _ _ s R δ e I w641148 n st eq m l => by
  classical
  have w765248 : 65536 ≤ R := w641148
  have du : ∀ a b, δ a (e (I b)) = if a = b then 1 else 0 := fun a b => (congrFun₂ st.dual a b).trans Matrix.one_apply
  have w980156 : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective I fun a b h => by
    simpa using ((du a a).symm.trans (h ▸ rfl)).trans (du a b)).trans n)
  have de : ∀ a j, w196953 e (R + R) (δ a (e j)) := fun a j => by
    obtain ⟨Q, w087246, w105579, w358612⟩ := eq j
    have r : e ∘ (fun o : Option (Fin s) => o.elim j I) = fun o => o.elim (e j) (e ∘ I) := funext fun o => by cases o <;> rfl
    have t := v113546 (δ a) (fun o : Option (Fin s) => o.elim (e j) (e ∘ I)) Q
    rw [w105579, map_zero, Fintype.sum_option] at t
    simp only [Option.elim_none, Option.elim_some, Function.comp_apply, du, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at t
    refine ⟨_, _, ((w117227.w107538 w042049 w087246 (some a)).w876644 fun o => o.elim j I).v480196, (w117227.w107538 w042049 w087246 none).w876644 fun o => o.elim j I, ?_, ?_⟩
    · rwa [aeval_rename, r]
    · rw [map_neg, aeval_rename, aeval_rename, r]
      linear_combination -t
  have key : ∀ m, ∃ T : Finset K, w046264 δ (Set.range e ∪ Set.range e⁻¹) m = T ∧ T.card ≤ w857491^[3 * m + 1] R ∧ ∀ q ∈ T, w196953 e (w857491^[3 * m + 1] R) q := fun m => by
    induction m with
    | zero =>
      have f : ∀ j, w196953 e (w857491 R) (e j) := fun j => by
        simpa using (w117227.up (f := X j) (N := 1) (M := 0) (L := w857491 R) (fun t ρ _ b => by simpa using b j) (le_trans (by omega) (w962675 R))
          (Nat.zero_le _)).v099498 (e := e)
      refine ⟨univ.image e ∪ univ.image e⁻¹, by rw [w046264, coe_union, coe_image, coe_image, coe_univ, Set.image_univ, Set.image_univ], (card_union_le _ _).trans ((Nat.add_le_add (card_image_le.trans n)
        (card_image_le.trans n)).trans (show R + R ≤ w857491 R by nlinarith [v032406 R])), fun q h => ?_⟩
      obtain h | h := mem_union.1 h <;> obtain ⟨j, -, rfl⟩ := mem_image.1 h
      exacts [f j, (f j).v308409]
    | succ m ih =>
      obtain ⟨T, t1, t2, w823203⟩ := ih
      have l := w180749 (3 * m + 1) R
      rw [show 3 * (m + 1) + 1 = 3 + (3 * m + 1) by ring, Function.iterate_add_apply]
      generalize w857491^[3 * m + 1] R = N at t2 w823203 l
      have c : (Fintype.piFinset fun _ : Fin s => T).card ≤ w857491 N := (Fintype.card_piFinset_const T s).trans_le (v049081 (by omega) (by omega))
      have w287158 : ∀ x ∈ Fintype.piFinset fun _ : Fin s => T, w196953 e (N.factorial * (N * (13 * N ^ 2) + 1)) (w218667 δ x) := fun x h =>
        (w660373 fun a b => (w823203 _ (Fintype.mem_piFinset.1 h b)).w107538 (δ a) w042049 (n.trans l) (by omega) fun j => (de a j).up (by omega)).up
          (Nat.mul_le_mul (Nat.factorial_le (w980156.trans l)) (Nat.succ_le_succ (Nat.mul_le_mul_right _ (w980156.trans l))))
      have two : ∀ a b, a ≤ w857491 (w857491 N) → b ≤ w857491 (w857491 N) → a + b ≤ w857491^[3] N := fun a b x y =>
        show a + b ≤ w857491 (w857491 (w857491 N)) by nlinarith [v032406 (w857491 (w857491 N))]
      have w236842 : N.factorial * (N * (13 * N ^ 2) + 1) ≤ w857491 (w857491 N) := v904578 (w414567 N) (le_trans (by
        have : 13 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
        nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]) (v049081 (a := N + 2) (b := 4) le_rfl (by omega)))
      refine ⟨T ∪ image₂ (fun x x' => w218667 δ x / w218667 δ x') (Fintype.piFinset fun _ => T) (Fintype.piFinset fun _ => T), ?_,
        (card_union_le _ _).trans (two _ _ (t2.trans (w180749 2 N)) ((card_image₂_le _ _ _).trans (v904578 c c))), fun q h => ?_⟩
      · rw [w046264, t1, coe_union, coe_image₂, show (↑(Fintype.piFinset fun _ : Fin s => T) : Set (Fin s → K)) = {x | ∀ a, x a ∈ (T : Set K)} from
          Set.ext fun x => Fintype.mem_piFinset]
      obtain h | h := mem_union.1 h
      · exact (w823203 q h).up (w180749 3 N)
      · obtain ⟨x, a, x', b, rfl⟩ := mem_image₂.1 h
        rw [div_eq_mul_inv]
        exact ((w287158 x a).mul (w287158 x' b).v308409).up (two _ _ w236842 w236842)
  obtain ⟨T, t1, t2, w823203⟩ := key m
  have top : w857491 (w857491^[3 * m + 1] R) ≤ A 1 R := by
    rw [← Function.iterate_succ_apply' w857491]
    refine (w098987 _ R).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 R))
    rw [ack_succ_succ]
    refine ack_le_ack le_rfl (le_trans ?_ ((w844177 (k := 1) (by omega)).trans (ack_le_ack (by omega) le_rfl)))
    exact le_trans (by nlinarith) (v032406 R)
  generalize w857491^[3 * m + 1] R = N at t2 w823203 top
  have w603763 : ∀ a : MvPolynomial κ ℤ, w117227 N a → v071449 (A 1 R) a := fun a h =>
    w172116 ⟨(p1 κ a N _ h).1.trans (w962675 N), fun μ => by
      have : |a.coeff μ| ≤ ((2 ^ N : ℕ) : ℤ) := by exact_mod_cast (p1 κ a N _ h).2 μ
      exact w758391 (w511838 (K := ℤ) this Nat.one_le_two_pow) (v049081 (by omega) (by omega))⟩ top
  intro L
  rw [show L = T from t1, Set.ncard_coe_finset]
  exact ⟨t2.trans ((w962675 N).trans top), fun q h => let ⟨a, b, x, y, z⟩ := w823203 q h; ⟨a, b, w603763 a x, w603763 b y, z⟩⟩
end w399838.Z.w308390
