import P.M70985
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w901613.w101355
open MvPolynomial IntermediateField E291425 Matrix w901613.w546555
noncomputable section
variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]

theorem v345744 (a a' s : Fin 2 → K) : !![a 0, a' 0; a 1, a' 1] *ᵥ s = s 0 • a + s 1 • a' :=
  funext (Fin.forall_fin_two.2 ⟨by simp [mulVec, dotProduct, mul_comm], by simp [mulVec, dotProduct, mul_comm]⟩)
theorem v224196 {S : ℕ → (Fin 2 → K) → Prop} (mono : ∀ n n' t, n ≤ n' → S n t → S n' t)
    (w942729 : ∀ n (c : K) t, S n t → S n (c • t)) (h : ∀ n (M : Matrix (Fin 2) (Fin 2) K), M.det ≠ 0 →
      S n (M *ᵥ ![1, 0]) → S n (M *ᵥ ![0, 1]) → ¬ S n (M *ᵥ ![1, 1])) :
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧ ∀ n s, S n (M *ᵥ s) → s 0 * s 1 = 0 := by
  by_contra e
  push Not at e
  obtain ⟨n, a, a1, a2⟩ := e 1 (by simp)
  rw [one_mulVec] at a1
  obtain ⟨n', r, r1, r2⟩ := e !![a 0, (![0, 1] : Fin 2 → K) 0; a 1, (![0, 1] : Fin 2 → K) 1]
    (by simpa using left_ne_zero_of_mul a2)
  rw [v345744] at r1
  have d : a 0 * (r 0 • a + r 1 • ![0, 1] : Fin 2 → K) 1 - (r 0 • a + r 1 • ![0, 1] : Fin 2 → K) 0 * a 1 = a 0 * r 1 := by
    simp; ring
  generalize (r 0 • a + r 1 • ![0, 1] : Fin 2 → K) = a' at r1 d
  have d0 := mul_ne_zero (left_ne_zero_of_mul a2) (right_ne_zero_of_mul r2)
  obtain ⟨n'', s, s1, s2⟩ := e !![a 0, a' 0; a 1, a' 1] (by rw [det_fin_two_of, d]; exact d0)
  rw [v345744] at s1
  refine h (n + n' + n'') !![(s 0 • a) 0, (s 1 • a') 0; (s 0 • a) 1, (s 1 • a') 1] (fun z => mul_ne_zero s2 d0 ?_) ?_ ?_ ?_
  · rw [det_fin_two_of] at z
    simp only [Pi.smul_apply, smul_eq_mul] at z
    linear_combination z - s 0 * s 1 * d
  all_goals rw [v345744]
  · simpa using mono _ _ _ (by omega) (w942729 _ (s 0) _ a1)
  · simpa using mono _ _ _ (by omega) (w942729 _ (s 1) _ r1)
  · simpa using mono _ _ _ (by omega) s1

variable [IsAlgClosed K] [CharZero K]
theorem w844245 {σ : Type} [Finite σ] {A B : MvPolynomial σ K} (h : ∀ y, eval y A = 0 → eval y B = 0) : ∃ n, A ∣ B ^ n := by
  obtain ⟨n, hn⟩ : B ∈ (Ideal.span {A}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    exact fun x hx => h x (hx A (Ideal.subset_span rfl))
  exact ⟨n, Ideal.mem_span_singleton.1 hn⟩
theorem v121985 {σ : Type} {i : σ} {A B : MvPolynomial σ K} (hB : ¬ X i ∣ B) (hA : X i ∣ A) (k : ℕ)
    (h : X i ^ k ∣ pderiv i A * B - A * pderiv i B) : X i ^ (k + 1) ∣ A := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    obtain ⟨R, rfl⟩ := ih ((pow_dvd_pow _ k.le_succ).trans h)
    have e : pderiv i (X i ^ (k + 1) * R) * B - X i ^ (k + 1) * R * pderiv i B
        = X i ^ k * (C ((k + 1 : ℕ) : K) * (R * B)) + X i ^ (k + 1) * (pderiv i R * B - R * pderiv i B) := by
      rw [pderiv_mul, pderiv_pow, pderiv_X_self, map_natCast, Nat.add_sub_cancel]; ring
    rw [e, dvd_add_left (dvd_mul_right _ _), pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero i)),
      ((Nat.cast_ne_zero.2 k.succ_ne_zero : ((k + 1 : ℕ) : K) ≠ 0).isUnit.map C).dvd_mul_left] at h
    rw [pow_succ]
    exact mul_dvd_mul_left _ ((X_prime.dvd_or_dvd h).resolve_right hB)
theorem v778588 (Ψ : v838904 K 1) : ∀ i, Ψ.v511422 ∣ pderiv i (Ψ.F 0) * Ψ.F 1 - Ψ.F 0 * pderiv i (Ψ.F 1) := by
  have e : ∀ r, X 0 * pderiv 0 (Ψ.F r) + X 1 * pderiv 1 (Ψ.F r) = C (Ψ.d : K) * Ψ.F r := fun r =>
    (Fin.sum_univ_two fun i => X i * pderiv i (Ψ.F r)).symm.trans
      ((Ψ.hom r).sum_X_mul_pderiv.trans (by rw [nsmul_eq_mul, map_natCast]))
  have j : Ψ.v511422 = pderiv 0 (Ψ.F 0) * pderiv 1 (Ψ.F 1) - pderiv 1 (Ψ.F 0) * pderiv 0 (Ψ.F 1) := det_fin_two _
  have u : IsUnit (C (Ψ.d : K) : w704041 K 1) := (Nat.cast_ne_zero.2 Ψ.d_pos.ne' : (Ψ.d : K) ≠ 0).isUnit.map C
  have a : C (Ψ.d : K) * (pderiv 0 (Ψ.F 0) * Ψ.F 1 - Ψ.F 0 * pderiv 0 (Ψ.F 1)) = Ψ.v511422 * X 1 := by
    linear_combination pderiv 0 (Ψ.F 1) * e 0 - pderiv 0 (Ψ.F 0) * e 1 - X 1 * j
  have b : C (Ψ.d : K) * (pderiv 1 (Ψ.F 0) * Ψ.F 1 - Ψ.F 0 * pderiv 1 (Ψ.F 1)) = Ψ.v511422 * -X 0 := by
    linear_combination pderiv 1 (Ψ.F 1) * e 0 - pderiv 1 (Ψ.F 0) * e 1 + X 0 * j
  exact Fin.forall_fin_two.2 ⟨u.dvd_mul_left.1 ⟨_, a⟩, u.dvd_mul_left.1 ⟨_, b⟩⟩
theorem w447088 (Ψ : v838904 K 1) (i : Fin (1 + 1)) (a : Fin 2 → K) (a0 : a ≠ 0) (w465623 : a i = 0)
    (ha : ∀ y : Fin 2 → K, y i = 0 → ∃ c : K, y = c • a) (k : ℕ) (h : X i ^ k ∣ Ψ.v511422) : k < Ψ.d ∧ (Ψ.d ≤ k + 1 →
      ∃ c ≠ 0, ∀ s, Ψ.v987712 a 1 * Ψ.v987712 s 0 - Ψ.v987712 a 0 * Ψ.v987712 s 1 = c * s i ^ Ψ.d) := by
  obtain ⟨v, w573381⟩ : ∃ v, v = Ψ.v987712 a := ⟨_, rfl⟩
  have v0 : v ≠ 0 := w573381 ▸ Ψ.w585018 a0
  obtain ⟨r, hr⟩ := Function.ne_iff.1 v0
  have ev : ∀ s, eval s (C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1) = v 1 * Ψ.v987712 s 0 - v 0 * Ψ.v987712 s 1 := fun s => by
    rw [map_sub, map_mul, map_mul, eval_C, eval_C]; rfl
  have w160042 : C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1 ≠ 0 := fun z => v0 (by
    have := (map_eq_zero_iff _ Ψ.w338841).1 (show Ψ.pull (C (v 1) * X 0 - C (v 0) * X 1) = 0 by
      simpa [v838904.pull] using z)
    exact funext (Fin.forall_fin_two.2
      ⟨by simpa using congrArg (eval ![0, 1]) this, by simpa using congrArg (eval ![1, 0]) this⟩))
  have w : ∀ r, pderiv i (C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1) * Ψ.F r - (C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1) * pderiv i (Ψ.F r)
      = (pderiv i (Ψ.F 0) * Ψ.F 1 - Ψ.F 0 * pderiv i (Ψ.F 1)) * C (v r) := by
    rw [map_sub, pderiv_C_mul, pderiv_C_mul]
    exact Fin.forall_fin_two.2 ⟨by ring, by ring⟩
  obtain ⟨n, d⟩ := w844245 (A := X i) (B := C (v 1) * Ψ.F 0 - C (v 0) * Ψ.F 1) fun y hy => by
    obtain ⟨c, rfl⟩ := ha y ((eval_X i).symm.trans hy)
    rw [ev, Ψ.v501751, ← w573381, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨R, e⟩ := v121985 (B := Ψ.F r) (fun ⟨R, e⟩ => hr (by rw [w573381, v838904.v987712, e, map_mul, aeval_X, w465623, zero_mul, Pi.zero_apply]))
    (X_prime.dvd_of_dvd_pow d) k (h.trans (by rw [w]; exact (v778588 Ψ i).mul_right _))
  have w669257 := right_ne_zero_of_mul (e ▸ w160042)
  have g := (((Ψ.hom 0).C_mul (v 1)).sub ((Ψ.hom 1).C_mul (v 0))).totalDegree w160042
  rw [e, totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero i)) w669257, totalDegree_X_pow] at g
  refine ⟨by omega, fun l => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, R = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  exact ⟨c, fun z => w669257 (by rw [z, C_0]), fun s => by
    rw [← w573381, ← ev, e, map_mul, map_pow, eval_X, eval_C, mul_comm, show Ψ.d = k + 1 by omega]⟩
theorem v764731 (Ψ : v838904 K 1) (h : ∀ s, eval s Ψ.v511422 = 0 → s 0 * s 1 = 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) K, M.det ≠ 0 ∧ ∀ s : Fin 2 → K, Ψ.v987712 s = M *ᵥ s ^ Ψ.d := by
  obtain ⟨n, d⟩ := w844245 (A := Ψ.v511422) (B := X 0 * X 1) fun y z => by rw [map_mul, eval_X, eval_X]; exact h y z
  rw [mul_pow] at d
  obtain ⟨a, b, ha, hb, e⟩ := exists_dvd_and_dvd_of_dvd_mul d
  obtain ⟨k, -, ha⟩ := (dvd_prime_pow X_prime n).1 ha
  obtain ⟨k', -, hb⟩ := (dvd_prime_pow X_prime n).1 hb
  have g := totalDegree_le_of_dvd_of_isDomain (e ▸ (ha.mul_mul hb).dvd : Ψ.v511422 ∣ _)
    (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _)))
  rw [Ψ.w854214.totalDegree Ψ.w258796,
    totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _)), totalDegree_X_pow,
    totalDegree_X_pow] at g
  obtain ⟨w702372, h0⟩ := w447088 Ψ 0 ![0, 1] (by simp) rfl (fun y z => ⟨y 1, funext (Fin.forall_fin_two.2
    ⟨z.trans (mul_zero _).symm, (mul_one _).symm⟩)⟩) k (ha.symm.dvd.trans ⟨_, e⟩)
  obtain ⟨l1, h1⟩ := w447088 Ψ 1 ![1, 0] (by simp) rfl (fun y z => ⟨y 0, funext (Fin.forall_fin_two.2
    ⟨(mul_one _).symm, z.trans (mul_zero _).symm⟩)⟩) k' (hb.symm.dvd.trans ⟨_, e.trans (mul_comm _ _)⟩)
  obtain ⟨c, c0, h0⟩ := h0 (by omega)
  obtain ⟨c', -, h1⟩ := h1 (by omega)
  have e0 := (h0 ![1, 0]).trans ((congrArg _ (one_pow _)).trans (mul_one _))
  have e1 := (h1 ![0, 1]).trans ((congrArg _ (one_pow _)).trans (mul_one _))
  generalize Ψ.v987712 (L := K) ![1, 0] = v, Ψ.v987712 (L := K) ![0, 1] = v' at *
  refine ⟨!![v 0, v' 0; v 1, v' 1], fun z => c0 (by rw [det_fin_two_of] at z; linear_combination z - e0),
    fun s => .trans (funext fun r => mul_left_cancel₀ c0 ?_) (v345744 v v' _).symm⟩
  have : ∀ r, c * Ψ.v987712 s r = c * (s 0 ^ Ψ.d * v r + s 1 ^ Ψ.d * v' r) := Fin.forall_fin_two.2
    ⟨by linear_combination v 0 * h0 s - v' 0 * h1 s - Ψ.v987712 s 0 * e0 + v' 0 * s 1 ^ Ψ.d * (e0 + e1),
      by linear_combination v 1 * h0 s - v' 1 * h1 s - Ψ.v987712 s 1 * e0 + v' 1 * s 1 ^ Ψ.d * (e0 + e1)⟩
  exact this r

def v957874 (M : Matrix (Fin 2) (Fin 2) K) (h : M.det ≠ 0) : v838904 K 1 := ⟨M.toMvPolynomial, 1, one_pos,
  M.toMvPolynomial_isHomogeneous, fun y z => eq_zero_of_mulVec_eq_zero h
    (funext fun i => by rw [← toMvPolynomial_eval_eq_apply, z, Pi.zero_apply])⟩
theorem w036717 (M : Matrix (Fin 2) (Fin 2) K) (h : M.det ≠ 0) (s : Fin 2 → K) : (v957874 M h).v987712 s = M *ᵥ s :=
  funext fun i => M.toMvPolynomial_eval_eq_apply i s
variable {f : v838904 κ 2} {b m : ℕ} {ι : Fin 3 → w704041 K 1} {q : w704041 K 2}
theorem w227897 (p : w682678 m ι q) (M : Matrix (Fin 2) (Fin 2) K) (h : M.det ≠ 0) :
    ∃ ι', w682678 m ι' q ∧ ∀ s : Fin 2 → K, v749107 ι' s = v749107 ι (M *ᵥ s) :=
  ⟨fun i => (v957874 M h).pull (ι i), ⟨⟨fun i => by
      simpa only [show (v957874 M h).d = 1 from rfl, one_mul] using (v957874 M h).w295335 (p.hom.1 i), p.hom.2⟩,
    fun t z => by_contra fun t0 => (v957874 M h).w585018 t0 (p.nz _ fun i => ((v957874 M h).w506261 t _).symm.trans (z i)),
    p.prime, (bind₁_bind₁ _ _ _).symm.trans (by rw [p.on, map_zero])⟩,
    fun s => funext fun i => by rw [← w036717 M h]; exact (v957874 M h).w506261 s _⟩
theorem w806794 {N : ℕ} {L L' : Type} [CommRing L] [Algebra κ L] [CommRing L'] [Algebra κ L'] (f : v838904 κ N) (ψ : L →ₐ[κ] L')
    (y : Fin (N + 1) → L) : f.v987712 (ψ ∘ y) = ψ ∘ f.v987712 y :=
  _root_.funext fun i => (comp_aeval_apply y ψ (f.F i)).symm
theorem w199244 {L : Type} [Field L] [Algebra K L] (h : ∀ i, (ι i).IsHomogeneous m) (c : L) (s : Fin 2 → L) :
    v749107 ι (c • s) = c ^ m • v749107 ι s := funext fun i => w399216 (h i) c s
theorem w712618 (p : w682678 m ι q) : 0 < m := Nat.pos_of_ne_zero fun e => p.prime.not_isUnit (by
  have := totalDegree_eq_zero_iff_eq_C.1 ((p.hom.2.totalDegree p.prime.ne_zero).trans e)
  rw [this]
  exact (Ne.isUnit fun z => p.prime.ne_zero (by rw [this, z, map_zero])).map C)
def w353565 (f : v838904 κ 2) (b : ℕ) (ι : Fin 3 → w704041 K 1) : Prop := ∀ n, ∃ m' ι' q' e, m' ≤ b ∧ w682678 m' ι' q' ∧ f.d ^ n ≤ e * b ∧
  (f.pow n).v987712 ι = fun i => bind₁ (fun k => X k ^ e) (ι' i)
theorem v666667 {m : ℕ → ℕ} {ι : ℕ → Fin 3 → w704041 K 1} {q : ℕ → w704041 K 2} {φ : ℕ → v838904 K 1} (h : w947295 f b m ι q φ)
    (h3 : ∀ n, ¬ v599322 (comp φ n)) : ∃ (M : Matrix (Fin 2) (Fin 2) K) (ι₀ : Fin 3 → w704041 K 1), M.det ≠ 0 ∧
      w682678 (m 0) ι₀ (q 0) ∧ (∀ s : Fin 2 → K, v749107 ι₀ s = v749107 (ι 0) (M *ᵥ s)) ∧ w353565 f b ι₀ := by
  obtain ⟨M, M0, hM⟩ := v224196 (S := fun n t => eval t (comp φ n).v511422 = 0) (fun n n' t l z => by
    induction l with
    | refl => exact z
    | step _ z => rw [w546555.comp, v838904.w965922, map_mul, z, mul_zero]) (fun n c t z =>
      (w399216 (comp φ n).w854214 c t).trans (mul_eq_zero_of_right _ z)) fun n M a b c d =>
        h3 n ⟨M, a, by rintro _ (rfl | rfl | rfl) <;> assumption⟩
  obtain ⟨ι₀, p, e⟩ := w227897 (h.pr 0).2 M M0
  refine ⟨M, ι₀, M0, p, e, fun n => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : K, ∀ s : Fin 2 → K, v749107 (ι n) ((comp φ n).v987712 s) = c • (f.pow n).v987712 (v749107 (ι 0) s) := by
    induction n with
    | zero => exact ⟨1, fun s => by
        rw [one_smul, v838904.w529610, Function.iterate_zero_apply,
          show (w546555.comp φ 0).v987712 s = s from _root_.funext fun i => aeval_X s i]⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', st⟩ := h.step n
      refine ⟨c' * c ^ f.d, fun s => ?_⟩
      rw [w546555.comp, v838904.w755973, v838904.w482122, v838904.w755973, mul_smul, ← v838904.v501751, ← hc]
      refine _root_.funext fun i => ((φ n).w506261 ((w546555.comp φ n).v987712 s) (ι (n + 1) i)).symm.trans ?_
      rw [st, map_mul, aeval_C, aeval_bind₁, aeval_map_algebraMap]; rfl
  have c0 : c ≠ 0 := fun z => (comp φ n).w585018 (L := K) (y := 1) one_ne_zero
    ((h.pr n).2.nz _ (congrFun ((hc 1).trans (by rw [z, zero_smul]; rfl))))
  obtain ⟨M', w064955, h'⟩ := v764731 ((v957874 M M0).v115946 (comp φ n)) fun s z => by
    obtain ⟨r, hr⟩ : ∃ r, (v957874 M M0).v511422 = C r := ⟨_, totalDegree_eq_zero_iff_eq_C.1
      (((v957874 M M0).w854214.totalDegree (v957874 M M0).w258796).trans rfl)⟩
    rw [v838904.w965922, map_mul, hr, eval_C, mul_eq_zero,
      or_iff_left fun y => (v957874 M M0).w258796 (by rw [hr, y, C_0])] at z
    refine hM n s ?_
    rw [← w036717 M M0]
    exact ((v957874 M M0).w506261 s _).symm.trans z
  generalize ((v957874 M M0).v115946 (comp φ n)).d = E at h'
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (w712618 (h.pr n).2)
  obtain ⟨ι', p', e'⟩ := w227897 (h.pr n).2 (l • M') (by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ fun z => inv_ne_zero c0 (by rw [← hl, z, zero_pow (w712618 (h.pr n).2).ne'])) w064955)
  have k : ∀ s : Fin 2 → K, (f.pow n).v987712 (v749107 ι₀ s) = v749107 ι' (s ^ E) := fun s => by
    rw [e', smul_mulVec, w199244 (h.pr n).2.hom.1, ← h', v838904.w755973, w036717, hc, hl, inv_smul_smul₀ c0, e]
  refine ⟨_, ι', _, E, (h.pr n).1, p', ?_, _root_.funext fun i => MvPolynomial.funext fun s => ?_⟩
  · obtain ⟨i, hi⟩ := not_forall.1 (mt (p'.nz 1) one_ne_zero)
    have := congrFun (k ((2 : K) • 1)) i
    rw [w199244 p.hom.1, v838904.v501751, k, _root_.smul_pow, w199244 p'.hom.1, one_pow, ← pow_mul, ← pow_mul, v838904.w302535] at this
    have := Nat.pow_right_injective le_rfl (show 2 ^ (m 0 * f.d ^ n) = 2 ^ (E * m n) by
      exact_mod_cast mul_right_cancel₀ hi this)
    exact (Nat.le_mul_of_pos_left _ (w712618 p)).trans (this.trans_le (Nat.mul_le_mul_left _ (h.pr n).1))
  · have a := congrFun (w806794 (f.pow n) ((aeval s : w704041 K 1 →ₐ[K] K).restrictScalars κ) ι₀) i
    rw [show ((aeval s : w704041 K 1 →ₐ[K] K).restrictScalars κ) ∘ ι₀ = v749107 ι₀ s from rfl, k] at a
    change aeval s _ = aeval s _
    rw [aeval_bind₁]
    simp only [map_pow, aeval_X]
    exact a.symm

end
end w901613.w101355
