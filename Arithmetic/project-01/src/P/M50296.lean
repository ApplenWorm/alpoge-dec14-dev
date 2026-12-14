import P.M70514
import P.M33616
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial IntermediateField E291425 Matrix
open w955610 (v343061 v159054 w001567 Over w082618)
noncomputable section
open w955610.v855993 (v023688 w249703 w734810)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {O : ValuationSubring Ω} {a a' : Ω} {c c' : κ}

def w625294 (O : ValuationSubring Ω) (a : Ω) (c : κ) : Prop := O.valuation (a - algebraMap κ Ω c) < 1

theorem w251619 (O : ValuationSubring Ω) (c : κ) : w625294 O (algebraMap κ Ω c) c := by simp [w625294]
theorem w987080 : w625294 O a (0 : κ) ↔ O.valuation a < 1 := by simp [w625294]
theorem w625294.add (h : w625294 O a c) (h' : w625294 O a' c') : w625294 O (a + a') (c + c') := by
  rw [w625294, map_add (algebraMap κ Ω), add_sub_add_comm]; exact O.valuation.map_add_lt h h'
theorem w625294.v121055 (h : w625294 O a c) (h' : w625294 O a' c') : w625294 O (a - a') (c - c') := by
  rw [w625294, map_sub (algebraMap κ Ω), sub_sub_sub_comm]; exact O.valuation.map_sub_lt h h'
theorem w625294.mul (hO : Over κ O) (h : w625294 O a c) (h' : w625294 O a' c') : w625294 O (a * a') (c * c') := by
  have h1 := fun c => (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation a ≤ 1 := by simpa using O.valuation.map_add_le h.le (h1 c)
  rw [w625294, map_mul (algebraMap κ Ω), show a * a' - algebraMap κ Ω c * algebraMap κ Ω c' =
    a * (a' - algebraMap κ Ω c') + algebraMap κ Ω c' * (a - algebraMap κ Ω c) by ring]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' h2).trans_lt h', (mul_le_of_le_one_left' (h1 c')).trans_lt h]
theorem w625294.v791575 (hO : Over κ O) (h : w625294 O a c) (hc : c ≠ 0) : O.valuation a = 1 := by
  have h1 : O.valuation (algebraMap κ Ω c) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (hO c)) (by
    have := (O.valuation_le_one_iff _).2 (hO c⁻¹)
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 hc)))] at this)
  exact (O.valuation.map_eq_of_sub_lt (lt_of_lt_of_eq h h1.symm)).trans h1
theorem w503480 {σ : Type} (hO : Over κ O) {Y : σ → Ω} {y : σ → κ} (h : ∀ i, w625294 O (Y i) (y i)) (P : MvPolynomial σ κ) :
    w625294 O (aeval Y P) (aeval y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact w251619 O c
  | add P Q hP hQ => rw [map_add, map_add]; exact hP.add hQ
  | mul_X P i hP => rw [map_mul, map_mul, aeval_X, aeval_X]; exact hP.mul hO (h i)
theorem w098405 {σ : Type} [Fintype σ] (hO : Over κ O) {Y Y' : σ → Ω} {y : σ → κ} (h : ∀ i, w625294 O (Y i) (y i))
    (h' : ∀ i, w625294 O (Y' i) (y i)) (P : MvPolynomial σ κ) : ∃ g : σ → Ω, aeval Y' P - aeval Y P = ∑ j, g j * (Y' j - Y j) ∧
      ∀ j, w625294 O (g j) (aeval y (pderiv j P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, fun j => by simp [w625294]⟩
  | add P Q hP hQ =>
    obtain ⟨g, e, n⟩ := hP
    obtain ⟨g', e', n'⟩ := hQ
    refine ⟨g + g', ?_, fun j => by rw [map_add, map_add]; exact (n j).add (n' j)⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← e, ← e']
    ring
  | mul_X P i hP =>
    obtain ⟨g, e, n⟩ := hP
    refine ⟨fun j => aeval Y P * aeval Y (pderiv j (X i : MvPolynomial σ κ)) + Y' i * g j, ?_, fun j => ?_⟩
    · simp only [map_mul, aeval_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← e]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne hj.symm, map_zero, zero_mul]) (by simp),
        pderiv_X_self, map_one]
      ring
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      exact ((w503480 hO h P).mul hO (w503480 hO h _)).add ((h' i).mul hO (n j))

theorem w701904 [IsAlgClosed Ω] (h : Polynomial Ω) {ζ : Ω} (hζ : O.valuation ζ ≤ 1)
    (h0 : O.valuation (h.eval 0) < O.valuation (h.eval ζ)) : ∃ z, O.valuation z < 1 ∧ h.eval z = 0 := by
  by_contra hn
  refine h0.not_ge ?_
  rw [(IsAlgClosed.splits h).eval_eq_prod_roots, (IsAlgClosed.splits h).eval_eq_prod_roots, map_mul, map_mul,
    map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine mul_le_mul_right (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun z hz => ?_) _
  have : 1 ≤ O.valuation z := not_lt.1 fun h' => hn ⟨z, h', Polynomial.isRoot_of_mem_roots hz⟩
  simpa using O.valuation.map_sub_le (hζ.trans this) le_rfl

theorem w245479 {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem w861179 (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra κ Ω) (_ : IsAlgClosed Ω)
    (O : ValuationSubring Ω) (ε : Ω), Over κ O ∧ O.valuation ε < 1 ∧ Transcendental κ ε := by
  have hi := (algebraicIndependent_X Unit κ).map' (f := (IsScalarTower.toAlgHom κ (FractionRing (MvPolynomial Unit κ))
    (AlgebraicClosure (FractionRing (MvPolynomial Unit κ)))).comp (IsScalarTower.toAlgHom κ (MvPolynomial Unit κ) _))
    ((RingHom.injective (algebraMap (FractionRing (MvPolynomial Unit κ)) _)).comp (IsFractionRing.injective _ _))
  obtain ⟨y, hi⟩ : ∃ y : Unit → AlgebraicClosure (FractionRing (MvPolynomial Unit κ)), AlgebraicIndependent κ y :=
    ⟨_, hi⟩
  obtain ⟨O, hO⟩ := w955610.D.w219048 y (RingHom.ker_isPrime (eval (0 : Unit → κ)))
    fun P hP => hi.eq_zero_of_aeval_eq_zero P hP ▸ zero_mem _
  exact ⟨_, _, _, inferInstance, O, y (), hO.1, by simpa using (hO.2.2 (X ())).1 (by simp), hi.transcendental ()⟩

variable [IsAlgClosed κ] {m : ℕ} {ι : Fin 3 → w704041 κ 1} {q : w704041 κ 2}

theorem w832695 [IsAlgClosed Ω] (hO : Over κ O) (f : v838904 κ 2) {Y Y' : Fin 3 → Ω} {y : Fin 3 → κ} (h : ∀ i, w625294 O (Y i) (y i))
    (h' : ∀ i, w625294 O (Y' i) (y i)) (w253539 : y ≠ 0) (hj : eval y f.v511422 ≠ 0) {l : Ω} (hl : f.v987712 Y' = l • f.v987712 Y) :
    ∃ μ : Ω, μ ≠ 0 ∧ Y' = μ • Y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (f.w585018 w253539)
  have h1 := (w503480 hO h' (f.F i)).v121055 (w503480 hO h (f.F i))
  rw [sub_self, w987080, show aeval Y' (f.F i) = l * aeval Y (f.F i) from congrFun hl i, ← sub_one_mul, map_mul,
    (w503480 hO h (f.F i)).v791575 hO hi, mul_one] at h1
  have h2 : O.valuation l = 1 := w625294.v791575 (c := 1) hO (by rwa [w625294, map_one]) one_ne_zero
  obtain ⟨z, w617143, w020316⟩ := w701904 (O := O) ((1 + Polynomial.X) ^ f.d - Polynomial.C l) (ζ := -1) (by simp) (by
    simpa [zero_pow f.d_pos.ne', h2, O.valuation.map_sub_swap 1 l] using h1)
  have h3 : w625294 O (1 + z) (1 : κ) := by simpa [w625294] using w617143
  have h4 : f.v987712 ((1 + z) • Y) = f.v987712 Y' := by
    rw [f.v501751, hl, show (1 + z) ^ f.d = l by simpa [sub_eq_zero] using w020316]
  choose g e n using fun i => w098405 hO (Y := (1 + z) • Y) (fun i => by simpa using h3.mul hO (h i)) h' (f.F i)
  have h5 : w625294 O (Matrix.of g).det (eval y f.v511422) := by
    rw [v838904.v511422, RingHom.map_det, Matrix.det_fin_three, Matrix.det_fin_three]
    have w894543 := fun i j k => ((n 0 i).mul hO (n 1 j)).mul hO (n 2 k)
    exact (((((w894543 0 1 2).v121055 (w894543 0 2 1)).v121055 (w894543 1 0 2)).add (w894543 1 2 0)).add (w894543 2 0 1)).v121055 (w894543 2 1 0)
  exact ⟨1 + z, fun e => by simpa [e] using h3.v791575 hO one_ne_zero, sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero
    (show (Matrix.of g).det ≠ 0 from fun e => by simpa [e] using h5.v791575 hO hj) (funext fun i => (e i).symm.trans (sub_eq_zero.2 (congrFun h4 i).symm)))⟩

theorem w682678.v248312 (h : w682678 m ι q) (f : v838904 κ 2) (φ : v838904 κ 1) (ι' : Fin 3 → w704041 κ 1) (m' : ℕ) (c : κ)
    (hι : ∀ i, (ι' i).IsHomogeneous m') (hc : c ≠ 0) (hs : ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) (t t' : Fin 2 → κ)
    (a a' : κ) (h1 : φ.v987712 t' = a • φ.v987712 t) (h2 : v749107 ι t' = a' • v749107 ι t) (hj : eval (v749107 ι t) f.v511422 ≠ 0) :
    ∃ a'' : κ, t' = a'' • t := by
  by_contra hn
  have p0 : v749107 ι t' ≠ 0 := fun e => hn ⟨0, (h.nz t' (congrFun e)).trans (zero_smul _ _).symm⟩
  obtain ⟨a0, w253539⟩ := smul_ne_zero_iff.1 (h2.symm.trans_ne p0)
  have t0 : t ≠ 0 := fun e => w253539 (funext fun j => by
    have := w399216 (h.hom.1 j) (0 : κ) t
    rwa [zero_smul, zero_pow h.v585129.ne', zero_mul, ← e] at this)
  have hD : t' 0 * t 1 - t' 1 * t 0 ≠ 0 := fun e => hn (w245479 t0 e)
  obtain ⟨Ω, _, _, _, O, ε, hO, e1, e2⟩ := w861179 κ
  have w962180 : ∀ (u v : Fin 2 → κ) (z : Ω) (ζ : κ), w625294 O z ζ → ∀ i, w625294 O (algebraMap κ Ω (u i) + algebraMap κ Ω (v i) * z)
      (u i + v i * ζ) := fun u v z ζ hz i => (w251619 O _).add ((w251619 O _).mul hO hz)
  obtain ⟨T, w905124, hT⟩ : ∃ T : Fin 2 → Ω, (∀ i, w625294 O (T i) (t i)) ∧ ∀ (H : w704041 κ 1) e, H.IsHomogeneous e → aeval T H = 0 →
      H = 0 := ⟨_, fun i => by simpa using w962180 t t' ε 0 (w987080.2 e1) i, fun H e hH h0 => by_contra fun w152520 =>
    e2 ⟨v023688 t t' H, fun e => w152520 (w824027 hH (fun e => hD (by linear_combination -e)) e), (w249703 t t' ε H).trans h0⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial Ω, ∀ z, p.eval z =
      φ.v987712 (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 0 * φ.v987712 T 1 -
        φ.v987712 (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) 1 * φ.v987712 T 0 :=
    ⟨(v023688 t' t (φ.F 0)).map (algebraMap κ Ω) * Polynomial.C (φ.v987712 T 1) -
      (v023688 t' t (φ.F 1)).map (algebraMap κ Ω) * Polynomial.C (φ.v987712 T 0), fun z => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, w249703]
        rfl⟩
  have w951349 : ∀ ζ : κ, w625294 O (p.eval (algebraMap κ Ω ζ)) (φ.v987712 (fun i => t' i + t i * ζ) 0 * φ.v987712 t 1 -
      φ.v987712 (fun i => t' i + t i * ζ) 1 * φ.v987712 t 0) := fun ζ => by
    have := fun i j => (w503480 hO (w962180 t' t _ ζ (w251619 O ζ)) (φ.F i)).mul hO (w503480 hO w905124 (φ.F j))
    rw [hp]
    exact (this 0 1).v121055 (this 1 0)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : κ, φ.v987712 (fun i => t' i + t i * ζ) 0 * φ.v987712 t 1 -
      φ.v987712 (fun i => t' i + t i * ζ) 1 * φ.v987712 t 0 ≠ 0 := by
    by_contra hc
    have h3 := w824027 (φ.w295335 (((isHomogeneous_X κ 0).C_mul (φ.v987712 t 1)).sub
      ((isHomogeneous_X κ 1).C_mul (φ.v987712 t 0)))) hD (Polynomial.funext fun ζ => by
        refine (w249703 t' t ζ _).trans ((φ.w506261 _ _).trans ?_)
        simpa [mul_comm] using not_not.1 fun h => hc ⟨ζ, h⟩)
    rw [map_eq_zero_iff _ φ.w338841] at h3
    exact φ.w585018 t0 (funext (Fin.forall_fin_two.2 ⟨by simpa using congrArg (eval ![0, 1]) h3,
      by simpa using congrArg (eval ![1, 0]) h3⟩))
  obtain ⟨z, w617143, w020316⟩ := w701904 (O := O) p ((O.valuation_le_one_iff _).2 (hO ζ)) (by
    have := w951349 0
    simp only [mul_zero, add_zero, map_zero, h1, Pi.smul_apply, smul_eq_mul] at this
    rw [(w951349 ζ).v791575 hO hζ, ← w987080 (κ := κ)]
    convert this using 1
    ring)
  have w269297 : ∀ i, w625294 O (algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) (t' i) := fun i => by
    simpa using w962180 t' t z 0 (w987080.2 w617143) i
  rw [hp] at w020316
  replace w269297 : ∀ i, w625294 O ((fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) i) (t' i) := w269297
  generalize (fun i => algebraMap κ Ω (t' i) + algebraMap κ Ω (t i) * z) = T' at w020316 w269297
  obtain ⟨ν, hν⟩ := w245479 (φ.w585018 fun e : T = 0 => X_ne_zero _ (hT (X 0) 1 (isHomogeneous_X κ 0) (by simp [e]))) w020316
  have h4 : ∀ (U : Fin 2 → Ω) i, aeval (φ.v987712 U) (ι' i) = algebraMap κ Ω c * f.v987712 (v749107 ι U) i := fun U i => by
    rw [← φ.w506261, hs, map_mul, aeval_C, aeval_bind₁]
    rfl
  obtain ⟨μ, w310890, hμ⟩ := w832695 hO f (Y := v749107 ι T) (Y' := algebraMap κ Ω a'⁻¹ • v749107 ι T') (fun i => w503480 hO w905124 (ι i))
    (fun i => by
      have := (w251619 O a'⁻¹).mul hO (w503480 hO w269297 (ι i))
      rwa [show aeval t' (ι i) = a' * v749107 ι t i from congrFun h2 i, inv_mul_cancel_left₀ a0] at this) w253539 hj
    (l := algebraMap κ Ω a'⁻¹ ^ f.d * ν ^ m') (by
      rw [f.v501751, mul_smul]
      refine congrArg _ (funext fun i => mul_left_cancel₀ ((map_ne_zero (algebraMap κ Ω)).2 hc) ?_)
      rw [← h4, hν, w399216 (hι i), h4]
      exact mul_left_comm _ _ _)
  rw [map_inv₀, inv_smul_eq_iff₀ ((map_ne_zero _).2 a0), smul_smul] at hμ
  obtain ⟨A, B, n, hA, hB, h5, w911673⟩ := h.v308409
  have h7 : ∀ U : Fin 2 → Ω, U 0 * aeval (v749107 ι U) A = U 1 * aeval (v749107 ι U) B := fun U => by
    have := congrArg (aeval U) w911673
    rwa [map_mul, map_mul, aeval_X, aeval_X, aeval_bind₁, aeval_bind₁] at this
  have w376869 := h7 T'
  rw [hμ, w399216 hA, w399216 hB] at w376869
  have w004267 : aeval (v749107 ι T) A ≠ 0 := fun e => h5 ((h.v375454 hA).1 (hT _ _ (hA.aeval ι h.hom.1) ((aeval_bind₁ T ι A).trans e)))
  have := (((w269297 0).mul hO (w905124 1)).v121055 ((w269297 1).mul hO (w905124 0))).v791575 hO hD
  rw [show T' 0 * T 1 - T' 1 * T 0 = 0 from mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n (mul_ne_zero
    ((map_ne_zero (algebraMap κ Ω)).2 a0) w310890)) w004267) (by
      linear_combination T 1 * w376869 - T' 1 * (algebraMap κ Ω a' * μ) ^ n * h7 T), map_zero] at this
  exact zero_ne_one this

theorem w682678.map (h : w682678 m ι q) (Ω : Type) [Field Ω] [Algebra κ Ω] :
    w682678 m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q) := by
  refine ⟨⟨fun i => (h.hom.1 i).map _, h.hom.2.map _⟩, fun t ht => funext fun s => ?_,
    (w955610.w288298.w143776 h.prime.irreducible).prime, by rw [← map_bind₁, h.on, map_zero]⟩
  obtain ⟨N, r, -, hr⟩ := v560693 ι m h.hom.1 h.nz
  have := congrArg (fun P => eval t (MvPolynomial.map (algebraMap κ Ω) P)) (hr s)
  simp only [map_sum, map_mul, ht, mul_zero, Finset.sum_const_zero, map_pow, map_X, eval_X] at this
  exact (pow_eq_zero_iff'.1 this.symm).1

theorem w448229 : w157879 := fun _ _ _ _ _ _ _ h => ⟨fun _ hG => h.v375454 hG.2, fun _ _ _ _ ht => h.w448229 ht, fun _ h' => h.v584265 h',
  fun Ω _ _ _ => h.map Ω, h.v248312⟩

end
end w901613.w546555
