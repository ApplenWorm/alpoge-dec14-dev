import P.M13224
import P.M82421

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w543396
open Polynomial Matrix w581521.L
open w692049 (w277309 w962158)
variable {n : ℕ} {D : w063846} {y : w295602 D.n ℝ}
theorem w387356 : w399838.v683949.w220970 := by
  intro D w608293 w774495 sz ⟨c, _, E⟩
  have := sz.1
  obtain ⟨s, _, hs⟩ : ∃ s ≤ w608293, ∀ p : Fin D.n × Fin D.n × Fin D.n, (D.L.c p.1 p.2.1 p.2.2).natAbs ≤ s := ⟨w608293, le_rfl, fun p => sz.2 _ _ _⟩
  obtain ⟨c', w283160, b⟩ := w399838.w693945.w817717 (C (c + 1) * ((C D.n * (C D.n * (X * C s)) + 2) ^ c * (C D.n * (C D.n * (X * C s)) + 1) ^ c) +
    (C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b w283160
  refine ⟨c', w283160.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun x hx a B H => ?_⟩
  have w087246 : ad D.L ℚ (w684624 a) = w277309 (ad D.L ℤ a) := (w240050.w769822.w600122 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (w684624 a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    w087246 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, w624511⟩ := v657442 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(w624511 μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (w624511 μ m).2⟩
  have I := fun {t P q m z₀} (u : w854751 c t (w467740 ((ad D.L ℤ a).map (Int.castRingHom ℂ))) P q m z₀) (w : ℚ) (n : aeval w q ≠ 0) =>
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
    have k : aeval (0 : ℂ) (w156992 P q w) = 1 := by rw [(w809962 P q w 0).1, u.zero (.inl rfl), ← (w809962 P q w 0).2, inv_mul_cancel₀ n']
    And.intro k (v939934 hx H hA k fun μ m ν m' l => by
      have := congrArg (eval (w : ℂ)) (u.mul μ m ν m' l)
      rw [eval_mul, eval_mul, ← (w809962 P q w 0).2] at this
      rw [(w809962 P q w _).1, (w809962 P q w _).1, (w809962 P q w _).1, mul_mul_mul_comm, ← this]
      field_simp)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have t : ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (B * s) : ℕ) := fun i j => by
      rw [ad, Matrix.sum_apply]
      exact w234091.w475849.w236842 k fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (l, i, j)))
    obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (D.n * (B * s))) fun μ v e z => (w799975 (fun i j => (Complex.norm_intCast _).trans_le
      (by exact_mod_cast t i j)) e z).trans_eq (Nat.cast_mul _ _).symm
    obtain ⟨u1, w780697, w991243, u4, -, w801816, -⟩ := u.sz
    have l := le_self_add.trans (b B)
    have l1 := (Nat.le_succ c).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)
    have J : ∀ (l : ℕ) (M : w427199 D.n ℤ), (∀ μ ∈ w467740 ((ad D.L ℤ a).map (Int.castRingHom ℂ)), ∀ v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v =
        μ • v → (ev P μ).coeff l • v = M.map (Int.castRingHom ℂ) *ᵥ v) → (aeval ((ad D.L ℤ a).map C) P).map (·.coeff l) = M :=
      fun l M e => map_injective (Int.castRingHom ℂ).injective_int (ex hx H hA fun μ m _ v k => (w511571 P l k).trans (e μ m v k))
    refine ⟨aeval ((ad D.L ℤ a).map C) P, q, m, ⟨u4, w801816, ?_⟩, ⟨J 0 _ fun μ m v k => ?_, J 1 _ fun μ m v k => ?_⟩, fun w n => ?_⟩
    · rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨w991243.1.trans l1, fun i => (w991243.2 i).trans (Int.ofNat_le.2 (((Nat.le_mul_of_pos_right _ (by positivity)).trans
          (Nat.le_mul_of_pos_left _ c.succ_pos)).trans l))⟩
      · exact (w312827 u1 w780697 t i.1 i.2).imp l1.trans' fun e i => (e i).trans (Int.ofNat_le.2 l)
    · rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.w324956 μ m).1,
        Int.cast_smul_eq_zsmul]
    · rw [← RingHom.mapMatrix_apply, map_add, map_zsmul, map_zsmul, RingHom.map_one, add_mulVec, smul_mulVec, smul_mulVec,
        one_mulVec, RingHom.mapMatrix_apply, k, (u.w324956 μ m).2]
      module
    · rw [← w672347, ← w087246]
      exact ⟨(I u w n).2.1, aeval_mem_adjoin_singleton ℚ _, (I u w n).2.2.2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (w260896 (t := B) (w396750 (w915505 hx)) (v940888 hx H) (by
    rw [← w891079, show w729349 (w684624 a) ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 (w684624 a) = (a ⬝ᵥ w825663 D.L ℤ *ᵥ a : ℤ) by
      simp [w729349, w684624, w825663, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [w691207, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, w991243, -, u4, -, w801816⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 w801816
  obtain ⟨i0, w674330, w399631, w514551⟩ := I u _ n
  have d : ∀ M : w427199 D.n ℤ, w277309 (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (w277309 M) (w156992 P q z₀) := fun M => by
    rw [w672347, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [w277309, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (le_add_self.trans (b B)), w674330.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 w801816) 2, (isUnit_det_of_right_inverse w399631).ne_zero, _, _, w087246 ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv w399631, w087246, w277309, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, aeval_mem_adjoin_singleton ℚ _,
    fun v => ⟨fun t => ?_, w514551 v⟩⟩
  · rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le w991243.1), Finset.sum_range]
    exact w234091.w475849.w236842 (fun i => w991243.2 i) fun i => by
      exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
  have := s1.to_subtype
  obtain ⟨p, hp⟩ := (exists_eval_eq_iff (fun μ : w467740 _ => aeval μ.1 (w156992 P q z₀)) fun μ => μ.1).2 fun μ ν t => u.inj μ.2 ν.2 (by
    simp only [(w809962 P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero (Rat.cast_ne_zero.2 n)) t)
  have w := w376445 ((w240050.w769822.v481252 (Rat.castHom ℂ) _ v).symm.trans ((congrArg _ t).trans (one_smul ℂ _).symm)) p
  rw [← i0, hp ⟨0, .inl rfl⟩, zero_smul, ex hx H hA (M := aeval ((aeval (ad D.L ℚ (w684624 a)) (w156992 P q z₀)).map
    (Rat.castHom ℂ)) p) (M' := (ad D.L ℚ (w684624 a)).map (Rat.castHom ℂ))
    fun μ m _ v k => (w376445 (w234091.w634216.ev (hA.symm ▸ k) _) p).trans (by rw [hp ⟨μ, m⟩, ← k, ← hA]; rfl), ← w240050.w769822.v481252] at w
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun w i)
end w581521.w209888.w543396
namespace w581521.w209888.w607465
open Matrix Polynomial w581521.L w581521.w209888.w543396
open w608183 (w288919)
open w608183.w421579 (v481252 v620471 w296646 v098781 w901414 w121806 w395087 w915545)
open w692049 (w277309 w962158)
variable {D : w063846} {U : w508236 D.n} {x y : w295602 D.n ℝ}
theorem w512365 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (D : w063846) (_ : D.n ≤ w608293) (el : ∃ c ≤ w608293, w399838.w693945.w694372 (1 + D.n + D.n) c) : ∃ c ≤ w399838.A 12 w608293, w399838.w693945.w236842 (fun h => w580016 h D) c := by
  obtain ⟨c, _, E⟩ := el
  obtain ⟨c', w283160, b⟩ := w399838.w693945.w817717 ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b w283160
  refine ⟨c', w283160.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun x hx a B H k => ?_⟩
  have w087246 : ad D.L ℚ (w684624 a) = w277309 (ad D.L ℤ a) := (w240050.w769822.w600122 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (w684624 a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    w087246 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, w624511⟩ := w543396.v657442 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(w624511 μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (w624511 μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (w260896 (t := B) (w396750 (w915505 hx)) (v940888 hx H) (by
    rw [← w891079, show w729349 (w684624 a) ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 (w684624 a) = (a ⬝ᵥ w825663 D.L ℤ *ᵥ a : ℤ) by
      simp [w729349, w684624, w825663, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [w691207, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, w991243, -, u4, -, w801816⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 w801816
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (w156992 P q z₀) = 1 := by rw [(w809962 P q z₀ 0).1, u.zero (.inl rfl), ← (w809962 P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨w674330, w399631, -⟩ := v939934 hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (w809962 P q z₀ 0).2] at this
    rw [(w809962 P q z₀ _).1, (w809962 P q z₀ _).1, (w809962 P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : w427199 D.n ℤ, w277309 (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (w277309 M) (w156992 P q z₀) := fun M => by
    rw [w672347, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [w277309, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), w674330.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 w801816) 2, (isUnit_det_of_right_inverse w399631).ne_zero, _, _, w087246 ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv w399631, w087246, w277309, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(w809962 P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le w991243.1), Finset.sum_range]
  exact w234091.w475849.w236842 (fun i => w991243.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)
theorem w683641 (lv : F.w249175) (w924829 : F.w311857) (w599009 : F.w997614) (w733006 : w399838.w764516.w548538) (D : w063846) {w608293 : ℕ} (w833574 : w399838.v683949.w094225 D w608293) :
    ∃ c ≤ w399838.A 20 w608293, ∀ y U (B : ℕ), D.w496948 U y → D.v699124 U B → w892880 D U → w161820 D U y ((B + 2) ^ c) := by
  have w774495 := w833574.w641148
  have := w833574.sz.1
  have : w608293 ≤ w608293 := le_rfl
  obtain ⟨c, PP, re, -, w222901, -⟩ := w399838.v683949.B.v040221 w833574.red
  obtain ⟨c1, _, w153357⟩ := w833574.w727795
  obtain ⟨κ, _, w733006⟩ : ∃ κ ≤ w399838.A 3 w608293, w399838.w693945.w236842 (fun h => w394167 h D) κ := ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, w733006 D⟩
  obtain ⟨s, _, hs⟩ := w399838.v683949.B.w723186 w774495 w833574.sz
  obtain ⟨e, el, he⟩ := w399838.w693945.w817717 (C D.n * ((C w608293 * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C w608293 * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he el
  refine ⟨e, el.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun y U B o de w382937 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := v783488.w851393.w206181 hγ
  refine v037707 lv w599009 g o ?_
  replace o := (v286093.v159054 lv w599009 g o).1
  replace de := v286093.w497516 g de
  replace w382937 : w892880 D (U.map (w430843 γ).mulVecLin) := w382937.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : w656176 ℚ γ *ᵥ w656176 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (w619373 γ).1, one_mulVec]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (w619373 γ).2, ← mulVec_mulVec, w954675.w059037 (w787498 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  generalize U.map (w430843 γ).mulVecLin = U at o de w382937
  generalize v089970 γ y = y at o hr
  obtain ⟨G, g1, g2, w731638⟩ := gen w924829 o (w382937.imp fun a h => ⟨h.1, fun b k => Submodule.mem_sup_left (h.2 b k)⟩)
  rw [sup_of_le_left (w382937.elim fun a h b k => h.2 b (w860166.1 k a h.1))] at w731638
  obtain ⟨_, ⟨a, m, rfl⟩, w896515⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun a => w214344 (ad D.L ℂ (w321856 a))) '' (U : Set _))
    ⟨D.n, by rintro _ ⟨a, -, rfl⟩; exact w944230 _⟩ ⟨_, 0, U.zero_mem, rfl⟩
  obtain ⟨Q, w087246, w105579, w358612⟩ := w733006 a
  obtain ⟨t, x, m, p, n, b⟩ := w153357 U y _ _ _ o (w222901 P hP U y B hr o de).1
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 w087246)) (v224196 g2 ⟨a, m, w105579⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((w608293 * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (w234091.w475849.w236842 b fun i => w234091.w475849.w236842 (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), w731638 _ p.1 n.1, fun a' m' => (w896515 ⟨a', m', rfl⟩).trans (w358612 _ n.2)⟩
theorem w842611 (lv : F.w249175) (w924829 : F.w311857) (w599009 : F.w997614) (w510753 : w248003.w064591) : w399838.v683949.w493627 := by
  intro w733006 D w608293 w833574 w410163
  have w774495 := w833574.w641148
  obtain ⟨c, _, h⟩ := w683641 lv w924829 w599009 w733006 D w833574
  obtain ⟨c', _, el⟩ := w512365 w774495 D w833574.sz.1 w410163
  refine ⟨(c + 2) * c', by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun y U B am de w382937 => ?_⟩
  obtain ⟨t, x, m, p, b, k, l⟩ := h y U B (w115923 am) de w382937
  obtain ⟨P, N, n1, w570428, w074350, w809400, w888237⟩ := el x m.1 t _ (w234091.w006108.v505063 p) b
  rw [w234091.w290982] at p
  generalize w684624 t = t at *
  obtain ⟨𝔱, e, w127631⟩ : ∃ 𝔱 : w508236 D.n, 𝔱 = LinearMap.ker (ad D.L ℚ t).mulVecLin ∧ ∀ a, a ∈ 𝔱 ↔ ad D.L ℚ t *ᵥ a = 0 := ⟨_, rfl, fun _ => Iff.rfl⟩
  have A (a) : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (w321856 a) := v620471 (Rat.castHom ℂ) a
  have tt : t ∈ 𝔱 := (w127631 t).2 (w567354 t)
  have hd (a) (q : a ∈ 𝔱) : w234091.w776185 D x a := p.2 a (k a ((w127631 a).1 q)) (by rw [w605519, (w127631 a).1 q, neg_zero])
  have w377402 (s) : s ∈ v015092 𝔱 ↔ ad D.L ℂ (w321856 t) *ᵥ s = 0 := ⟨fun q => w121806 (V := LinearMap.ker (ad D.L ℂ (w321856 t)).mulVecLin) (fun a q =>
    show ad D.L ℂ (w321856 t) *ᵥ w321856 a = 0 by rw [← v620471, ← v481252, (w127631 a).1 q, v098781]) q, fun q => w101330.2 fun φ => (w127631 _).2 (funext fun i => by
      simpa [← A, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun q i))⟩
  have dg (a) (q : a ∈ 𝔱) := v407508 (B := ad D.L ℂ (w321856 a)) fun M z => ex m.1 (hd a q) (A a) fun μ _ _ v w => (z μ v w).trans (zero_mulVec v).symm
  have cm (a) (q : a ∈ 𝔱) : ad D.L ℂ (w321856 t) * ad D.L ℂ (w321856 a) = ad D.L ℂ (w321856 a) * ad D.L ℂ (w321856 t) :=
    sub_eq_zero.1 (by rw [← w343292, (w377402 _).1 (w901414.2 q), w611040])
  have on (a) (q : a ∈ 𝔱) := v122109 (cm a q) fun s => by
    rw [← w758509, ← w512220, show w321856 t + (s : ℂ) • w321856 a = w321856 (t + s • a) from funext fun i => by simp]
    exact l _ (add_mem p.1 (U.smul_mem s (k a ((w127631 a).1 q))))
  have w085426 (a) (q : a ∈ 𝔱) : ∀ s ∈ v015092 𝔱, ad D.L ℂ (w321856 a) *ᵥ s = 0 := dg a q _ (fun s w => (w377402 _).2 (by
      rw [mulVec_mulVec, cm a q, ← mulVec_mulVec, (w377402 s).1 w, mulVec_zero])) fun ν v w z r => by
    by_cases a0 : w321856 a = 0
    · rw [a0, w611040, zero_mulVec] at r; exact (smul_eq_zero_iff_left z).1 r.symm
    · exact congrArg Prod.snd (on a q (x₁ := (0, ν)) (x₂ := (0, 0)) ⟨v, z, ((w377402 v).1 w).trans (zero_smul ℂ v).symm, r⟩
        ⟨_, a0, ((w377402 _).1 (w901414.2 q)).trans (zero_smul ℂ _).symm, (w567354 _).trans (zero_smul ℂ _).symm⟩ rfl)
  obtain ⟨R⟩ := w510753 _ D.L ℂ (v015092 𝔱) ⟨_, D.mem⟩ (fun s w => w121806 (V := LinearMap.ker (ad D.L ℂ s).mulVecLin) fun a q =>
    show ad D.L ℂ s *ᵥ w321856 a = 0 by rw [w605519, w085426 a q s w, neg_zero]) fun s w => (w377402 s).2 (dg t tt ((v015092 𝔱).comap (ad D.L ℂ (w321856 t)).mulVecLin)
      (fun u r => show ad D.L ℂ (w321856 t) *ᵥ ad D.L ℂ (w321856 t) *ᵥ u ∈ v015092 𝔱 by rw [(w377402 (ad D.L ℂ (w321856 t) *ᵥ u)).1 r]; exact zero_mem _) (fun ν v r z q => by
        have := (w377402 (ad D.L ℂ (w321856 t) *ᵥ v)).1 r
        rw [q, mulVec_smul, q, smul_smul] at this
        exact mul_self_eq_zero.1 ((smul_eq_zero_iff_left z).1 this)) s
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w _) (w901414.2 tt)))
  have w337609 (a) (q : a ∈ 𝔱) (j) := ((R.w648953 _ (w901414.2 q)).2 j).1
  have bi : Function.Injective fun o : Option (Fin R.m) => aeval (o.elim 0 (R.α · (w321856 t))) P := by
    have z (j) : R.α j (w321856 t) ≠ 0 := fun z => (R.w314679 j).1 ((R.w314679 j).2.1.symm.trans ((R.w314679 j).2.2.2 _ ((w377402 _).2 (by
      rw [w337609 t tt, z, zero_smul]))))
    have s (o : Option (Fin R.m)) : o.elim 0 (R.α · (w321856 t)) ∈ w467740 ((ad D.L ℚ t).map (Rat.cast : ℚ → ℂ)) := by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨_, (R.w314679 j).1, .inl (A t ▸ w337609 t tt j)⟩
    rintro (_ | i) (_ | j) q <;> replace q := w888237 (s _) (s _) q
    exacts [rfl, absurd q.symm (z j), absurd q (z i), congrArg some (R.inj i j (w121806 (V := LinearMap.eqLocus (R.α i) (R.α j)) fun a w =>
      congrArg Prod.snd (on a w (x₁ := (_, _)) (x₂ := (_, _)) ⟨_, (R.w314679 i).1, w337609 t tt i, w337609 a w i⟩ ⟨_, (R.w314679 j).1, w337609 t tt j, w337609 a w j⟩ q)))]
  have d0 (s) (w : s ∈ v015092 𝔱) := w234091.w634216.ev (A := ad D.L ℚ t) (μ := 0) (A t ▸ ((w377402 s).1 w).trans (zero_smul ℂ s).symm) P
  have d1 (j) := w234091.w634216.ev (A := ad D.L ℚ t) (A t ▸ w337609 t tt j) P
  generalize aeval (ad D.L ℚ t) P = δ at *
  have w022064 {μ : ℂ} {v} (z : v ≠ 0) (q : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : aeval μ (minpoly ℚ δ) = 0 := by
    have := w234091.w634216.ev q (minpoly ℚ δ)
    rw [minpoly.aeval, Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at this
    exact (smul_eq_zero_iff_left z).1 this.symm
  have us : U ≤ v657442 D U := fun a q => Submodule.subset_span ⟨1, fun z => Commute.one_left _, a, q, (one_mulVec a).symm⟩
  have w410407 : 𝔱 ≤ U := fun a q => k a ((w127631 a).1 q)
  refine ⟨x, 𝔱, δ, ⟨⟨⟨m.1, e ▸ w240050.w769822.v569334.1, e ▸ w240050.w769822.v569334.2 x (hd t tt)⟩, le_antisymm (fun a q => (w127631 a).2 (w860166.1 q t tt))
    fun a q => w860166.2 fun s w => w296646 (Rat.castHom ℂ) (by rw [v481252, v620471, w085426 s w _ (w901414.2 q), v098781]), fun a => ⟨fun q =>
      w296646 (Rat.castHom ℂ) ((v481252 _ _ _).trans ((d0 _ (w901414.2 q)).trans (by rw [w809400, one_smul]))), fun q => w901414.1 (w395087 R le_rfl fun j =>
        .inl ?_)⟩⟩, ⟨w570428, ⟨N, w608183.w421579.w857491 le_rfl n1, w074350⟩, v709014 fun r q => w608183.w421579.w506545 (Rat.castHom ℂ) ?_, (v857391 R).trans (Nat.add_le_add_right ?_ _)⟩,
    ⟨m.1, w156905.2 us m.2⟩, w410407.trans (us.trans le_sup_left)⟩, w410407⟩
  · have s : R.π j * δ.map (Rat.cast : ℚ → ℂ) = aeval (R.α j (w321856 t)) P • R.π j := w915545 R (fun s w => by
      rw [← mulVec_mulVec, d0 s w, mulVec_smul, smul_mulVec, (R.w314679 j).2.2.2 s w, smul_zero, smul_zero]) fun i => by
        rw [← mulVec_mulVec, d1, mulVec_smul, smul_mulVec]
        by_cases w : j = i
        · rw [w]
        · rw [(R.w314679 i).2.2.1 j w, smul_zero, smul_zero]
    have := congrArg (R.π j *ᵥ Rat.castHom ℂ ∘ ·) q
    simp only [v481252, mulVec_mulVec] at this
    rw [Rat.coe_castHom, s, smul_mulVec] at this
    exact by_contra fun z => Option.some_ne_none j (bi ((smul_left_injective ℂ z (this.trans (one_smul _ _).symm)).trans w809400.symm))
  · have w {μ : ℂ} {v} (s : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : (aeval δ r).map (Rat.cast : ℚ → ℂ) *ᵥ v = (0 : w427199 D.n ℂ) *ᵥ v := by
      rw [w234091.w634216.ev s, zero_mulVec]; exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => q _ (w022064 z s))
    rw [w608183.w421579.v674970]
    exact w915545 R (fun s u => w (d0 s u)) fun j => w (d1 j)
  · refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun z => Nat.le_sub_one_of_lt ?_
    simpa using v957260 (minpoly.ne_zero_of_finite ℚ δ) bi fun o => by
      cases o with
      | none => exact w022064 (fun q => by simpa [q, (R.co _).2.1] using ((R.co ⟨0, z⟩).2.2 ⟨0, z⟩).1) (d0 _ (R.co ⟨0, z⟩).1)
      | some j => exact w022064 (R.w314679 j).1 (d1 j)
end w581521.w209888.w607465
