import Mathlib

set_option autoImplicit false

noncomputable section
namespace w228282.w468798.Q
open Filter Topology Polynomial

variable {d : Type}

def w878349 (K : Subfield ℂ) (P : MvPolynomial d ℂ) : Prop := ∀ m, P.coeff m ∈ K
def w766353 (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, w878349 K (P.coeff n)
def ev (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ := (P.map (MvPolynomial.eval w)).eval y
def w788649 [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ w766353 K P ∧ ∀ᶠ w in 𝓝 a, ev P w (ψ w) = 0

variable {K : Subfield ℂ}
def up (d : Type) (K : Subfield ℂ) : MvPolynomial d K →+* MvPolynomial d ℂ := MvPolynomial.map K.subtype

theorem w143355 : Function.Injective (up d K) := MvPolynomial.map_injective _ K.subtype.injective

theorem w310772 {P : MvPolynomial d ℂ} : w878349 K P ↔ P ∈ Set.range (up d K) := by
  refine ⟨fun h => ⟨∑ m ∈ P.support, MvPolynomial.monomial m ⟨_, h m⟩, ?_⟩, ?_⟩
  · simp [up, MvPolynomial.map_monomial]
  · rintro ⟨P, rfl⟩ m
    rw [up, MvPolynomial.coeff_map]
    exact (P.coeff m).2

theorem w943487 {P : Polynomial (MvPolynomial d ℂ)} : w766353 K P ↔ ∃ P₀ : Polynomial (MvPolynomial d K), P₀.map (up d K) = P := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact forall_congr' fun n => w310772

theorem w904909 (w : d → ℂ) (p : MvPolynomial d K) : MvPolynomial.eval w (up d K p) = MvPolynomial.aeval w p := by
  rw [up, MvPolynomial.eval_map]
  rfl

theorem w813185 {R : Type} [CommRing R] [IsDomain R] [CharZero R] (P : R[X]) (hP : P ≠ 0) :
    ∃ (Q u v : R[X]) (h : R) (n : ℕ), h ≠ 0 ∧ Q ≠ 0 ∧ 0 < n ∧ P ∣ Q ^ n ∧ u * Q + v * derivative Q = C h := by
  let F := FractionRing R
  have inj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  haveI : CharZero F := charZero_of_injective_algebraMap inj
  have w506545 := Polynomial.map_injective _ inj
  have cl : ∀ p : F[X], ∃ (b : R) (q : R[X]), b ≠ 0 ∧ q.map (algebraMap R F) = C (algebraMap R F b) * p := fun p => by
    obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
    exact ⟨b, _, nonZeroDivisors.ne_zero hb, by rw [e, Algebra.smul_def]; rfl⟩
  obtain ⟨q, n, sq, -, s, hs⟩ := exists_squarefree_dvd_pow_of_ne_zero ((Polynomial.map_ne_zero_iff inj).2 hP)
  obtain ⟨x, y, hxy⟩ := (separable_def' q).1 (PerfectField.separable_iff_squarefree.2 sq)
  obtain ⟨b, Q, w277002, hQ⟩ := cl q
  obtain ⟨c, S, c0, hS⟩ := cl s
  obtain ⟨e, X', e0, hX⟩ := cl x
  obtain ⟨f, Y', w085608, hY⟩ := cl y
  refine ⟨C c * Q, C f * X', C e * Y', e * f * c * b, n + 1, by simp [*], mul_ne_zero (C_ne_zero.2 c0) fun k => ?_,
    n.succ_pos, ⟨S * Q * C (c ^ n * b ^ n), w506545 ?_⟩, w506545 ?_⟩
  · rw [k, Polynomial.map_zero] at hQ
    exact mul_ne_zero (C_ne_zero.2 ((map_ne_zero_iff _ inj).2 w277002)) sq.ne_zero hQ.symm
  · simp only [Polynomial.map_pow, Polynomial.map_mul, map_C, hQ, hS, map_mul, map_pow]
    linear_combination (C (algebraMap R F c) ^ (n + 1) * C (algebraMap R F b) ^ (n + 1) * q) * hs
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map, hQ, hX, hY, map_mul, derivative_C_mul]
    linear_combination (C (algebraMap R F e) * C (algebraMap R F f) * C (algebraMap R F c) *
      C (algebraMap R F b)) * hxy

theorem w815606 {ι : Type} [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)) (hP : ∀ j, P j ≠ 0 ∧ w766353 K (P j)) :
    ∃ (Q : ι → Polynomial (MvPolynomial d ℂ)) (h : MvPolynomial d ℂ), h ≠ 0 ∧ w878349 K h ∧ ∀ j, (Q j).leadingCoeff ∣ h ∧
      w766353 K (Q j) ∧ (∃ n, 0 < n ∧ P j ∣ Q j ^ n) ∧
      ∃ u v, w766353 K u ∧ w766353 K v ∧ u * Q j + v * derivative (Q j) = C h := by
  choose P₀ e using fun j => w943487.1 (hP j).2
  choose Q u v h n h0 w828684 n0 w269440 sp using fun j => w813185 (P₀ j) fun k => (hP j).1 (by rw [← e, k, Polynomial.map_zero])
  refine ⟨fun j => (Q j).map (up d K), up d K (∏ j, h j * (Q j).leadingCoeff), (map_ne_zero_iff _ w143355).2
    (Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (h0 j) (leadingCoeff_ne_zero.2 (w828684 j))),
    w310772.2 ⟨_, rfl⟩, fun j => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => h j * (Q j).leadingCoeff) (Finset.mem_univ j)
  refine ⟨?_, w943487.2 ⟨_, rfl⟩, ⟨n j, n0 j, ?_⟩, _, _, w943487.2 ⟨C ((Q j).leadingCoeff * c) * u j, rfl⟩,
    w943487.2 ⟨C ((Q j).leadingCoeff * c) * v j, rfl⟩, ?_⟩
  · rw [leadingCoeff_map_of_injective w143355, hc]
    exact map_dvd _ ((dvd_mul_left _ _).mul_right _)
  · rw [← e, ← Polynomial.map_pow]
    exact Polynomial.map_dvd _ (w269440 j)
  · rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, ← map_C, hc, mul_assoc (h j),
      C_mul (a := h j), ← sp j]
    congr 1
    ring

def w568829 (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ℂ :=
  P.eval₂ (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) y

theorem w051246 (P : Polynomial (MvPolynomial d K)) (w : d → ℂ) (y : ℂ) : ev (P.map (up d K)) w y = w568829 P w y := by
  rw [ev, w568829, Polynomial.map_map, eval_map]
  congr 1
  exact RingHom.ext (w904909 w)

variable [Fintype d] {a : d → ℂ}

def w656176 (K : Subfield ℂ) (a : d → ℂ) : MvPolynomial d K →+* Germ (𝓝 a) ℂ :=
  (Germ.coeRingHom _).comp (RingHom.pi fun w => (MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ))

theorem w929448 {ψ : (d → ℂ) → ℂ} : w788649 K a ψ ↔ AnalyticAt ℂ ψ a ∧ ∃ P : Polynomial (MvPolynomial d K), P ≠ 0 ∧
    ∀ᶠ w in 𝓝 a, w568829 P w (ψ w) = 0 := by
  refine and_congr_right fun _ => ⟨fun ⟨P, h0, h1, h2⟩ => ?_, fun ⟨P, h0, h2⟩ =>
    ⟨_, (Polynomial.map_ne_zero_iff w143355).2 h0, w943487.2 ⟨P, rfl⟩, by simpa only [w051246] using h2⟩⟩
  obtain ⟨P, rfl⟩ := w943487.1 h1
  exact ⟨P, fun k => h0 (by rw [k, Polynomial.map_zero]), by simpa only [w051246] using h2⟩

theorem w294463 {ψ : (d → ℂ) → ℂ} : w788649 K a ψ ↔ AnalyticAt ℂ ψ a ∧
    @IsAlgebraic (MvPolynomial d K) _ _ _ (w656176 K a).toAlgebra (ψ : Germ (𝓝 a) ℂ) := by
  rw [w929448]
  refine and_congr_right fun _ => exists_congr fun P => and_congr_right fun _ => ?_
  show _ ↔ P.eval₂ (w656176 K a) (Germ.coeRingHom _ ψ) = Germ.coeRingHom (𝓝 a) 0
  rw [w656176, ← hom_eval₂]
  refine Iff.trans ?_ Germ.coe_eq.symm
  refine eventually_congr (Eventually.of_forall fun w => Eq.congr_left ?_)
  exact (hom_eval₂ P (RingHom.pi fun w => ((MvPolynomial.aeval w : MvPolynomial d K →ₐ[K] ℂ) : MvPolynomial d K →+* ℂ))
    (Pi.evalRingHom (fun _ => ℂ) w) ψ).symm

theorem w007236 (p : MvPolynomial d K) (w : d → ℂ) : AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) w := by
  simp only [← w904909]
  exact AnalyticOnNhd.eval_mvPolynomial _ w trivial

def w105562 (K : Subfield ℂ) (a : d → ℂ) : Subring ((d → ℂ) → ℂ) where
  carrier := {ψ | w788649 K a ψ}
  mul_mem' h k := by
    letI := (w656176 K a).toAlgebra
    exact w294463.2 ⟨h.1.mul k.1, (w294463.1 h).2.mul (w294463.1 k).2⟩
  add_mem' h k := by
    letI := (w656176 K a).toAlgebra
    exact w294463.2 ⟨h.1.add k.1, (w294463.1 h).2.add (w294463.1 k).2⟩
  neg_mem' h := by
    letI := (w656176 K a).toAlgebra
    exact w294463.2 ⟨h.1.neg, (w294463.1 h).2.neg⟩
  one_mem' := by
    letI := (w656176 K a).toAlgebra
    exact w294463.2 ⟨analyticAt_const, isAlgebraic_one⟩
  zero_mem' := by
    letI := (w656176 K a).toAlgebra
    exact w294463.2 ⟨analyticAt_const, isAlgebraic_zero⟩

theorem w074074 (p : MvPolynomial d K) : (fun w => MvPolynomial.aeval w p) ∈ w105562 K a := by
  letI := (w656176 K a).toAlgebra
  exact w294463.2 ⟨w007236 p a, isAlgebraic_algebraMap p⟩

theorem w462877 {φ ψ : (d → ℂ) → ℂ} (h : φ ∈ w105562 K a) (e : φ =ᶠ[𝓝 a] ψ) : ψ ∈ w105562 K a :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ k => k.2 ▸ k.1⟩

theorem w860669 {ψ : (d → ℂ) → ℂ} (h : ψ ∈ w105562 K a) (h0 : ψ a ≠ 0) : (fun w => (ψ w)⁻¹) ∈ w105562 K a := by
  obtain ⟨h1, P, h2, h3⟩ := w929448.1 h
  refine w929448.2 ⟨h1.inv h0, P.reverse, by simpa using h2, ?_⟩
  filter_upwards [h3, h1.continuousAt.eventually_ne h0] with w w456038 w475049
  letI := invertibleOfNonzero w475049
  exact (eval₂_reverse_eq_zero_iff _ (ψ w) P).2 w456038

theorem w078609 {ψ : (d → ℂ) → ℂ} (h : ψ ∈ w105562 K a) (P : Polynomial (MvPolynomial d K)) :
    (fun w => w568829 P w (ψ w)) ∈ w105562 K a := by
  have := sum_mem (S := w105562 K a) (t := P.support) fun n _ => mul_mem (w074074 (P.coeff n)) (pow_mem h n)
  convert this using 1
  funext w
  simp [w568829, eval₂_eq_sum, Polynomial.sum]

theorem w987080 (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ w105562 K a) (h0 : ψ a = 0) :
    ∀ᶠ w in 𝓝 a, ψ w = 0 := by
  obtain ⟨-, P, h2, h3⟩ := w929448.1 h
  obtain ⟨R, e, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h2 0
  rw [C_0, sub_zero] at e hR
  have : w568829 R a (ψ a) ≠ 0 := by
    rw [h0, w568829, eval₂_at_zero]
    exact fun k => hR (X_dvd_iff.2 (ha.eq_zero_of_aeval_eq_zero _ k))
  filter_upwards [h3, (w078609 h R).1.continuousAt.eventually_ne this] with w w456038 w475049
  rw [e, w568829, eval₂_mul, eval₂_X_pow] at w456038
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 w456038).resolve_right w475049)

theorem w082347 (p : MvPolynomial d K) (z : d → ℂ) (D : Derivation ℚ ℂ ℂ) (hD : ∀ t ∈ K, D t = 0) :
    D (MvPolynomial.aeval z p) = fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z fun i => D (z i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : D (algebraMap K ℂ c) = 0 := hD c c.2
    simp [this]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rw [fderiv_fun_add (w007236 p z).differentiableAt (w007236 q z).differentiableAt]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp]
    rw [fderiv_fun_mul (w007236 p z).differentiableAt (differentiableAt_apply i z), (hasFDerivAt_apply i z).fderiv]
    rfl

theorem w787818 [DecidableEq d] (p : MvPolynomial d K) (i : d) :
    (fun z => fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w p) z (Pi.single i 1)) ∈ w105562 K a := by
  induction p using MvPolynomial.induction_on with
  | C c => exact w462877 (zero_mem (w105562 K a)) (Eventually.of_forall fun z => by simp)
  | add p q hp hq =>
    refine w462877 (add_mem hp hq) (Eventually.of_forall fun z => ?_)
    simp only [map_add]
    rw [fderiv_fun_add (w007236 p z).differentiableAt (w007236 q z).differentiableAt]
    rfl
  | mul_X p j hp =>
    refine w462877 (add_mem (w074074 (if j = i then p else 0)) (mul_mem (w074074 (.X j)) hp))
      (Eventually.of_forall fun z => ?_)
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [fderiv_fun_mul (w007236 p z).differentiableAt (differentiableAt_apply j z), (hasFDerivAt_apply j z).fderiv]
    by_cases h : j = i <;> simp [h]

theorem v113546 (P : Polynomial (MvPolynomial d K)) {ψ : (d → ℂ) → ℂ} {z : d → ℂ} (h : DifferentiableAt ℂ ψ z)
    (t : d → ℂ) : fderiv ℂ (fun w => w568829 P w (ψ w)) z t = w568829 (derivative P) z (ψ z) * fderiv ℂ ψ z t +
      ∑ n ∈ P.support, ψ z ^ n * fderiv ℂ (fun w : d → ℂ => MvPolynomial.aeval w (P.coeff n)) z t := by
  have e : (fun w => w568829 P w (ψ w)) = fun w => ∑ n ∈ P.support, MvPolynomial.aeval w (P.coeff n) * ψ w ^ n := by
    funext w
    simp [w568829, eval₂_eq_sum, Polynomial.sum]
  rw [e, (HasFDerivAt.fun_sum fun n _ => (w007236 (P.coeff n) z).differentiableAt.hasFDerivAt.fun_mul
    (h.hasFDerivAt.pow n)).fderiv]
  simp [w568829, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem w194554 (P : Polynomial (MvPolynomial d K)) (z : d → ℂ) (y : ℂ) (D : Derivation ℚ ℂ ℂ) :
    D (w568829 P z y) = w568829 (derivative P) z y * D y + ∑ n ∈ P.support, y ^ n * D (MvPolynomial.aeval z (P.coeff n)) := by
  have e : w568829 P z y = ∑ n ∈ P.support, MvPolynomial.aeval z (P.coeff n) * y ^ n := by
    simp [w568829, eval₂_eq_sum, Polynomial.sum]
  rw [e]
  simp [w568829, derivative_apply, Polynomial.sum, eval₂_finsetSum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc]

theorem w801504 (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ w105562 K a) :
    ∃ Q : Polynomial (MvPolynomial d K), w568829 (derivative Q) a (ψ a) ≠ 0 ∧ ∀ᶠ w in 𝓝 a, w568829 Q w (ψ w) = 0 := by
  obtain ⟨-, P, h2, h3⟩ := w929448.1 h
  obtain ⟨Q, u, v, c, n, c0, -, -, ⟨s, hs⟩, e⟩ := w813185 P h2
  have k : ∀ᶠ w in 𝓝 a, w568829 Q w (ψ w) = 0 := h3.mono fun w k => by
    have := congrArg (fun R => w568829 R w (ψ w)) hs
    simp only [w568829, eval₂_mul, eval₂_pow] at this k ⊢
    rw [k, zero_mul] at this
    exact eq_zero_of_pow_eq_zero this
  refine ⟨Q, fun w450000 => c0 (ha.eq_zero_of_aeval_eq_zero _ ?_), k⟩
  have w456038 := k.self_of_nhds
  have := congrArg (fun R => w568829 R a (ψ a)) e
  simp only [w568829, eval₂_mul, eval₂_add, eval₂_C] at this w450000 w456038
  rw [w450000, w456038, mul_zero, mul_zero, add_zero] at this
  exact this.symm

theorem w685805 [DecidableEq d] (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ w105562 K a) (i : d) :
    (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ w105562 K a := by
  obtain ⟨Q, q0, w087246⟩ := w801504 ha h
  refine w462877 (mul_mem (neg_mem (w860669 (w078609 h (derivative Q)) q0)) (sum_mem (t := Q.support) fun n _ =>
    mul_mem (pow_mem h n) (w787818 (Q.coeff n) i))) ?_
  filter_upwards [w087246.eventually_nhds, h.1.eventually_analyticAt, (w078609 h _).1.continuousAt.eventually_ne q0]
    with w w456038 w475049 w303567
  have := v113546 Q w475049.differentiableAt (Pi.single i 1)
  rw [(show (fun w => w568829 Q w (ψ w)) =ᶠ[𝓝 w] fun _ => 0 from w456038).fderiv_eq] at this
  simp only [Pi.mul_apply, Pi.neg_apply, Finset.sum_apply, Pi.pow_apply]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply] at this
  field_simp
  linear_combination this

theorem w140827 (ha : AlgebraicIndependent K a) {ψ : (d → ℂ) → ℂ} (h : ψ ∈ w105562 K a) (D : Derivation ℚ ℂ ℂ)
    (hD : ∀ t ∈ K, D t = 0) : D (ψ a) = fderiv ℂ ψ a fun i => D (a i) := by
  obtain ⟨Q, q0, w087246⟩ := w801504 ha h
  have e1 := v113546 Q h.1.differentiableAt fun i => D (a i)
  have e2 := w194554 Q a (ψ a) D
  rw [(show (fun w => w568829 Q w (ψ w)) =ᶠ[𝓝 a] fun _ => 0 from w087246).fderiv_eq] at e1
  rw [w087246.self_of_nhds, map_zero] at e2
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, ← w082347 _ a D hD] at e1
  exact mul_left_cancel₀ q0 (by linear_combination e1 - e2)

theorem w251619 {t : ℂ} (h : t ∈ K) : (fun _ => t) ∈ w105562 K a := by
  exact w462877 (w074074 (MvPolynomial.C (⟨t, h⟩ : K))) (Eventually.of_forall fun z => MvPolynomial.aeval_C _ _)

theorem w307625 (i : d) : (fun w => w i) ∈ w105562 K a := by simpa using w074074 (K := K) (a := a) (MvPolynomial.X i)

end w228282.w468798.Q
