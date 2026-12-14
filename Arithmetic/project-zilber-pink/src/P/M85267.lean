import P.M73067
import P.M85531
import P.M41291
import P.M84421
import P.M12687
import P.M79938

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w209888.w543396
open Polynomial Matrix w581521.L
open w692049 (w277309 w962158)
variable {n : ℕ} {D : w063846} {y : w295602 D.n ℝ}

theorem w179757 {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K') (M : w427199 n K) (p : K[X]) :
    (aeval M p).map φ = aeval (M.map φ) (p.map φ) := by
  exact map_aeval_eq_aeval_map (φ := φ) (ψ := φ.mapMatrix) (RingHom.ext fun c => Matrix.ext fun i j => by
    simp [Matrix.algebraMap_matrix_apply, apply_ite φ]) p M
theorem w376445 {K : Type} [CommRing K] {M : w427199 n K} {μ : K} {v : w295602 n K} (h : M *ᵥ v = μ • v) (p : K[X]) :
    aeval M p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  | add p q a b => rw [map_add, add_mulVec, a, b, eval_add, add_smul]
  | monomial k c a => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, h, mulVec_smul, a, eval_mul_X, smul_smul,
      mul_comm]
theorem w799975 {M : w427199 n ℂ} {t : ℝ} (b : ∀ i j, ‖M i j‖ ≤ t) {μ : ℂ} {v : w295602 n ℂ} (h : M *ᵥ v = μ • v) (z : v ≠ 0) : ‖μ‖ ≤ n * t := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 z
  have t0 := (norm_nonneg _).trans (b i i)
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 z)
  rw [← norm_smul, ← h]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le_of_le (n := fun _ => t * ‖v‖) _ fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (b i j) (norm_le_pi_norm v j) (norm_nonneg _) t0)).trans_eq (by simp [mul_assoc])
theorem w260896 {Q A : w427199 n ℝ} (h : Q.PosDef) (s : Aᵀ * Q = -(Q * A)) {t : ℝ} (b : |(A * A).trace| ≤ t) {μ : ℂ} {v : w295602 n ℂ}
    (e : A.map Complex.ofRealHom *ᵥ v = μ • v) (z : v ≠ 0) : ‖μ‖ ≤ n * (t + 1) := by
  obtain ⟨P, P', -, i, rfl, -⟩ := w450089 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have k : (P' * A * P)ᵀ = -(P' * A * P) := by
    have j := congrArg transpose i'
    rw [transpose_mul, transpose_one] at j
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * Aᵀ * P'ᵀ * i' - j * P' * A * P
  rw [show (A * A).trace = (P' * A * P * (P' * A * P)).trace by
    rw [← mul_assoc, trace_mul_comm _ P]
    exact congrArg trace (by linear_combination (norm := noncomm_ring) -(i * A * P * P' * A) - A * i * A)] at b
  refine w799975 (M := (P' * A * P).map Complex.ofRealHom) (v := P'.map Complex.ofRealHom *ᵥ v) (fun a l => ?_) (by
    rw [mulVec_mulVec, ← Matrix.map_mul, mul_assoc, i, mul_one, Matrix.map_mul, ← mulVec_mulVec, e, mulVec_smul]) fun w => z (by
      rw [← one_mulVec v, ← Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _), ← i, Matrix.map_mul, ← mulVec_mulVec, w,
        mulVec_zero])
  generalize P' * A * P = S at k b
  have : (S * S).trace = -∑ a, ∑ l, S a l ^ 2 := by
    simp only [trace, diag_apply, mul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by
      rw [show S l a = -S a l from congrFun (congrFun k a) l]; ring
  have c := (Finset.single_le_sum (f := fun l => S a l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun a => ∑ l, S a l ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a))
  refine (Complex.norm_real _).trans_le (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [neg_abs_le (S * S).trace]
theorem w456807 {A : w427199 n ℤ} {t : ℕ} (b : ∀ i j, |A i j| ≤ t) (k : ℕ) : ∀ i j, |(A ^ k) i j| ≤ ((n * t) ^ k : ℕ) := by
  induction k with
  | zero => intro i j; rw [pow_zero, one_apply]; split_ifs <;> simp
  | succ k ih => intro i j; rw [pow_succ', pow_succ', mul_assoc]; exact w234091.w475849.w236842 (b i) fun l => ih l j
theorem v940888 (h : y ∈ D.X) {a : w295602 D.n ℝ} (H : ad D.L ℝ y *ᵥ a = 0) :
    (ad D.L ℝ a)ᵀ * w814766 D.L y = -(w814766 D.L y * ad D.L ℝ a) := by
  have c := w343292 (L := D.L) y a
  rw [H, w611040] at c
  simp only [w814766, w178655, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (w825663 D.L ℝ * (c * ad D.L ℝ y + ad D.L ℝ y * c)) -
    w003932 (L := D.L) a * (1 + 2 * ad D.L ℝ y ^ 2)

def w467740 (A : w427199 n ℂ) : Set ℂ := {μ | μ = 0 ∨ ∃ v ≠ 0, A *ᵥ v = μ • v ∨ -A *ᵥ v = μ • v}
theorem v657442 (A : w427199 n ℤ) : (w467740 (A.map (Int.castRingHom ℂ))).Finite ∧ (w467740 (A.map (Int.castRingHom ℂ))).ncard ≤ 1 + n + n ∧
    ∀ μ ∈ w467740 (A.map (Int.castRingHom ℂ)), IsIntegral ℤ μ ∧ ∀ σ : ℂ ≃+* ℂ, σ μ ∈ w467740 (A.map (Int.castRingHom ℂ)) := by
  have m := (monic_X.mul A.charpoly_monic).mul (-A).charpoly_monic
  have k : ∀ (B : w427199 n ℤ) (μ : ℂ) v, v ≠ 0 → B.map (Int.castRingHom ℂ) *ᵥ v = μ • v → aeval μ B.charpoly = 0 := fun B μ v z e => by
    have := w376445 e (B.charpoly.map (Int.castRingHom ℂ))
    rw [← w179757, aeval_self_charpoly, Matrix.map_zero _ (map_zero _), zero_mulVec] at this
    exact (eval_map_algebraMap _ _).symm.trans ((smul_eq_zero.1 this.symm).resolve_right z)
  have r : ∀ μ ∈ w467740 (A.map (Int.castRingHom ℂ)), aeval μ (X * A.charpoly * (-A).charpoly) = 0 := by
    rintro μ (rfl | ⟨v, z, e | e⟩)
    · simp
    · simp [k A μ v z e]
    · simp [k (-A) μ v z (by rwa [Matrix.map_neg _ (map_neg _)])]
  have s : _ ⊆ rootSet _ ℂ := fun μ h => (mem_rootSet_of_ne m.ne_zero).2 (r μ h)
  refine ⟨(rootSet_finite _ _).subset s, (Set.ncard_le_ncard s (rootSet_finite _ _)).trans ((ncard_rootSet_le _ _).trans
    (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (by simp)) (by simp)))), fun μ h => ⟨⟨_, m, r μ h⟩, fun σ => ?_⟩⟩
  have t : ∀ v, A.map (Int.castRingHom ℂ) *ᵥ (σ ∘ v) = σ ∘ (A.map (Int.castRingHom ℂ) *ᵥ v) := fun v => funext fun i => by
    simp [mulVec, dotProduct]
  refine h.imp (fun e => by rw [e, map_zero]) fun ⟨v, z, e⟩ => ⟨σ ∘ v, fun w => z (funext fun i =>
    (map_eq_zero σ).1 (congrFun w i)), ?_⟩
  simp only [neg_mulVec, neg_eq_iff_eq_neg, t] at e ⊢
  refine e.imp (fun e => ?_) fun e => ?_ <;> rw [e] <;> exact funext fun i => by simp

section
variable (h : y ∈ D.X) {a : w295602 D.n ℚ} (H : w234091.w776185 D y a) {A : w427199 D.n ℂ} (hA : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = A)
include h H hA
theorem ex {M M' : w427199 D.n ℂ} (e : ∀ μ ∈ w467740 A, -μ ∈ w467740 A → ∀ v, A *ᵥ v = μ • v → M *ᵥ v = M' *ᵥ v) : M = M' := by
  refine w234091.w634216.w313531 (w396750 (w915505 h)) (v940888 h H) fun μ v k => ?_
  rw [w691207, show (w343542 (ad D.L ℚ a)).map Complex.ofReal = A from hA ▸ Matrix.ext fun _ _ => Complex.ofReal_ratCast _] at k
  obtain rfl | z := eq_or_ne v 0
  · rw [mulVec_zero, mulVec_zero]
  · exact e μ (.inr ⟨v, z, .inl k⟩) (.inr ⟨v, z, .inr (by rw [neg_mulVec, k, neg_smul])⟩) v k
theorem v939934 {P : ℚ[X]} (P0 : aeval (0 : ℂ) P = 1) (p : ∀ μ ∈ w467740 A, ∀ ν ∈ w467740 A, μ + ν ∈ w467740 A → aeval (μ + ν) P = aeval μ P * aeval ν P) :
    D.v463352 D (aeval (ad D.L ℚ a) P) ∧ aeval (ad D.L ℚ a) P * aeval (-ad D.L ℚ a) P = 1 ∧
      ∀ b, ad D.L ℚ a *ᵥ b = 0 → aeval (ad D.L ℚ a) P *ᵥ b = b := by
  have x := @ex D y h a H A hA
  subst hA
  have w220534 : ∀ B : w427199 D.n ℚ, (w343542 B).map Complex.ofReal = B.map (Rat.cast : ℚ → ℂ) := fun B =>
    Matrix.ext fun i j => Complex.ofReal_ratCast _
  have hr := w691207 (L := D.L) a
  have hc : ad D.L ℂ (v337716 (w729349 a)) = _ := (w108612 _).trans ((congrArg (·.map Complex.ofReal) hr).trans (w220534 _))
  generalize ad D.L ℚ a = A at *
  have hm : w954675 D.L ((aeval A P).map (Rat.cast : ℚ → ℂ)) := fun z => x fun μ m _ u e => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, w605519 z, w605519 (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (x fun ν m' _ w e' => ?_)
    have k : A.map (Rat.cast : ℚ → ℂ) *ᵥ ad D.L ℂ u *ᵥ w = (μ + ν) • ad D.L ℂ u *ᵥ w := by
      rw [← hc, v511422, hc, e, e', w758509, smul_mulVec, mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, w234091.w634216.ev e, w234091.w634216.ev e', w234091.w634216.ev k, w758509, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ u *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    · rw [p μ m ν m' (.inr ⟨_, z0, .inl k⟩)]
  have i : aeval A P * aeval (-A) P = 1 := map_injective (Rat.castHom ℂ).injective (Matrix.map_mul.trans ((x fun μ m m' v e => by
    have e' : (-A).map (Rat.cast : ℚ → ℂ) *ᵥ v = -μ • v := by rw [Matrix.map_neg _ Rat.cast_neg, neg_mulVec, e, neg_smul]
    rw [← mulVec_mulVec, Rat.coe_castHom, w234091.w634216.ev e', mulVec_smul, w234091.w634216.ev e, smul_smul, ← p _ m' μ m
      (.inl (neg_add_cancel μ)), neg_add_cancel, P0, one_smul, one_mulVec]).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  have fx : ∀ v, w343542 A *ᵥ v = 0 → w343542 (aeval A P) *ᵥ v = v := fun v k => by
    rw [w343542, w234091.w634216.ev (k.trans (zero_smul ℝ v).symm), show aeval (0 : ℝ) P = 1 from Complex.ofReal_injective
      ((aeval_algHom_apply (Complex.ofRealAm.restrictScalars ℚ) 0 P).symm.trans P0), one_smul]
  have j := (w932100 _ _).symm.trans ((congrArg w343542 i).trans w261683)
  have hm' : w954675 D.L (w343542 (aeval A P)) := w234091.w634216.w883293 Complex.ofRealHom ((w220534 _).symm ▸ hm :)
  exact ⟨w240050.w769822.w930330.2 ⟨⟨isUnit_det_of_right_inverse j, hm'⟩, fun _ => w240050.w620167.v959090 hm' j h
    ((fx y (by rw [← hr, w605519, H, neg_zero])).symm ▸ h)⟩, i, fun b k => funext fun l => Rat.cast_injective (α := ℝ)
      (congrFun ((w506176 _ b).symm.trans (fx _ ((w506176 A b).trans ((congrArg w729349 k).trans (funext fun _ => Rat.cast_zero))))) l)⟩
end

def w156992 (P : ℤ[X][X]) (q : ℤ[X]) (w : ℚ) : ℚ[X] := C (aeval w q)⁻¹ * P.map (eval₂RingHom (Int.castRingHom ℚ) w)
theorem w809962 (P : ℤ[X][X]) (q : ℤ[X]) (w : ℚ) (μ : ℂ) : aeval μ (w156992 P q w) = ((aeval w q : ℚ) : ℂ)⁻¹ * (ev P μ).eval (w : ℂ) ∧
    ((aeval w q : ℚ) : ℂ) = (q.map (Int.castRingHom ℂ)).eval (w : ℂ) := by
  refine ⟨?_, (aeval_algebraMap_apply ℂ w q).symm.trans (eval_map_algebraMap q _).symm⟩
  rw [w156992, map_mul, aeval_C, eq_ratCast, Rat.cast_inv]
  exact congrArg _ (RingHom.congr_fun (f := (aeval μ : ℚ[X] →ₐ[ℚ] ℂ).toRingHom.comp (mapRingHom _))
    (g := (evalRingHom (w : ℂ)).comp ((evalRingHom (C μ)).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ)))))
    (ringHom_ext' (ringHom_ext' (RingHom.ext_int _ _) (by simp)) (by simp)) P)
theorem w672347 (P : ℤ[X][X]) (q : ℤ[X]) (w : ℚ) (A : w427199 n ℤ) :
    aeval (w277309 A) (w156992 P q w) = (aeval w q)⁻¹ • (aeval (A.map C) P).map (aeval w) := by
  rw [w156992, map_mul, aeval_C, ← Algebra.smul_def]
  refine congrArg _ (.trans ?_ (w179757 (eval₂RingHom (Int.castRingHom ℚ) w) _ P).symm)
  exact congrArg (aeval · _) (Matrix.ext fun i j => (eval₂_C (Int.castRingHom ℚ) w).symm)
theorem w511571 (P : ℤ[X][X]) (l : ℕ) {A : w427199 n ℤ} {μ : ℂ} {v : w295602 n ℂ} (h : A.map (Int.castRingHom ℂ) *ᵥ v = μ • v) :
    ((aeval (A.map C) P).map (·.coeff l)).map (Int.castRingHom ℂ) *ᵥ v = (ev P μ).coeff l • v := by
  have := w376445 (M := (A.map C).map (mapRingHom (Int.castRingHom ℂ))) (μ := C μ) (v := C ∘ v) (funext fun i => by
    simpa [mulVec, dotProduct] using congrArg C (congrFun h i)) (P.map (mapRingHom (Int.castRingHom ℂ)))
  rw [← w179757] at this
  exact funext fun i => by simpa [mulVec, dotProduct, ev] using congrArg (·.coeff l) (congrFun this i)
theorem w312827 {P : ℤ[X][X]} {c B t : ℕ} (d : P.natDegree ≤ c) (s : ∀ k, w117227 c B (P.coeff k)) {A : w427199 n ℤ} (b : ∀ i j, |A i j| ≤ t)
    (i j : Fin n) : (aeval (A.map C) P i j).natDegree ≤ c ∧
      ∀ l, |(aeval (A.map C) P i j).coeff l| ≤ ((c + 1) * ((B + 2) ^ c * (n * t + 1) ^ c) : ℕ) := by
  have e : aeval (A.map C) P i j = ∑ k : Fin (c + 1), P.coeff k * C ((A ^ (k : ℕ)) i j) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le d), Finset.sum_range, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.smul_apply, smul_eq_mul, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, map_apply]
  rw [e]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_mul_C_le _ _).trans (s k).1, fun l => ?_⟩
  simp only [finsetSum_coeff, coeff_mul_C]
  exact w234091.w475849.w236842 (fun k => (s k).2 l) fun k => (w456807 b k i j).trans (Int.ofNat_le.2
    ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) k.is_le)))

theorem w777923 (a2 : w810138.F.w410957) : w220970 := by
  intro D
  obtain ⟨c, E⟩ := w937140 a2 (1 + D.n + D.n)
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  obtain ⟨c', b⟩ := w234091.w475849.v024928 (C (c + 1) * ((C D.n * (C D.n * (X * C s)) + 2) ^ c * (C D.n * (C D.n * (X * C s)) + 1) ^ c) +
    (C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b
  refine ⟨c', fun x hx a B H => ?_⟩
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
