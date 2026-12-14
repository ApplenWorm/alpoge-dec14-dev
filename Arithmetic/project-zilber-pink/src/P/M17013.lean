import P.M08029
import P.M63759

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w994896 Topology
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w628094 {κ : Type} (t : κ → ℝ) {O : Set (κ → ℝ)} (h : O ∈ 𝓝 t) : ∃ φ : ℝ →ₗ[ℚ] ℚ, (fun k => (φ (t k) : ℝ)) ∈ O := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let F : (Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ) → κ → ℝ := fun c k => (B.repr (t k)).sum fun j q => q • c j
  have c : Continuous F := continuous_pi fun k => continuous_finset_sum _ fun j _ => by fun_prop
  have e : F B = t := funext fun k => B.linearCombination_repr (t k)
  obtain ⟨q, a⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (c.continuousAt.preimage_mem_nhds (e ▸ h))
  refine ⟨B.constr ℚ q, ?_⟩
  convert a using 2 with k
  simp [F, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
omit [DecidableEq ι] in
theorem w457362 {H : Matrix ι ι ℝ} (h : H.PosDef) : ∀ᶠ A in 𝓝 H, Aᵀ = A → A.PosDef := by
  have := (isCompact_sphere (0 : ι → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := H)
    (P := fun A x => 0 < x ⬝ᵥ A *ᵥ x) fun x hx => (continuous_const.continuousAt.eventually_lt
      (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).continuousAt
      (by simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))
  refine this.mono fun A a s => PosDef.of_dotProduct_mulVec_pos s fun x n => ?_
  have p := norm_pos_iff.2 n
  have := a (‖x‖⁻¹ • x) (by simp [norm_smul, p.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
theorem v749107 {g : ℕ} {X : v460876 g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ w499241 g, w040329 τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have w694113 : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : w300491 g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at w694113; exact congrFun (congrFun w694113 k) l
  rw [w040329, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp

def w608582 {R a b : Type} [CommRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (Q : Matrix a b R)
    (Q' : Matrix b a R) (h1 : Q * Q' = 1) (h2 : Q' * Q = 1) : Matrix a a R →ₐ[R] Matrix b b R :=
  AlgHom.ofLinearMap
    { toFun x := Q' * x * Q
      map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' c x := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    (by change Q' * (1 : Matrix a a R) * Q = 1; rw [Matrix.mul_one, h2]) fun x y => by
      change Q' * (x * y) * Q = Q' * x * Q * (Q' * y * Q)
      rw [Matrix.mul_assoc _ Q, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, h1, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
abbrev w693447 {a b : Type} (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) : Matrix a b R := A.map Rat.cast
theorem w700150 {a b c : Type} [Fintype b] (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) (B : Matrix b c ℚ) :
    w693447 R (A * B) = w693447 R A * w693447 R B := Matrix.map_mul (f := Rat.castHom R)
theorem w035830 {a : Type} [DecidableEq a] (R : Type) [Field R] [CharZero R] : w693447 R (1 : Matrix a a ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem w818643 {a b : Type} (A : Matrix a b ℚ) : w693447 ℚ A = A := rfl
structure w725258 (S : Matrix ι ι ℚ) (G : ℕ) where
  Ψ : ∀ (R : Type) [Field R] [CharZero R], Matrix ι ι R →ₐ[R] v460876 G R
  map : ∀ (R : Type) [Field R] [CharZero R] x, w693447 R (Ψ ℚ x) = Ψ R (w693447 R x)
  inj : ∀ (R : Type) [Field R] [CharZero R], Function.Injective (Ψ R)
  sp : ∀ x, xᵀ * S + S * x = 0 → w238469 (Ψ ℚ x)
  pos : ∀ x, (-(w693447 ℝ S * x)).PosDef → (-(J (Fin G) ℝ * Ψ ℝ x)).PosDef
theorem w287765 {K : Type} [Field K] [CharZero K] {P : Matrix ι ι K → Prop} (add : ∀ x y, P x → P y → P (x + y))
    (h : ∀ (c : K) x, P (c • w693447 K x)) (x : Matrix ι ι K) : P x :=
  Matrix.induction_on' x (by simpa using h 0 0) add fun i j c => by
    convert h c (single i j 1); ext a b; simp [single_apply, apply_ite (Rat.cast : ℚ → K)]
theorem w914793.v509008 {a b K : Type} [Field K] [CharZero K] {x : Matrix a b ℚ} (h : w914793 x) (Γ : Subring K) (i : a) (j : b) :
    w693447 K x i j ∈ Γ := by
  obtain ⟨n, e⟩ := h i j
  change ((x i j : ℚ) : K) ∈ Γ
  rw [← e, eq_intCast, Rat.cast_intCast]; exact intCast_mem Γ n
theorem v602423 (S S' : Matrix ι ι ℚ) (z : w914793 S) (h : Sᵀ = -S) (hi : S' * S = 1) : ∃ E : w725258 S (4 * Fintype.card ι),
    ∀ (K : Type) [Field K] [CharZero K] (Γ : Subring K), ∀ x ∈ Γ.matrix, w693447 K S * x * w693447 K S' ∈ Γ.matrix → E.Ψ K x ∈ Γ.matrix := by
  obtain ⟨G, Q, Q', w087246, w105579, w358612, -, -, -, -, -, -, T, T', u, v, ⟨w617143, w020316, w209388, w574720⟩, w343697⟩ := w362200 S S' z h hi
  obtain rfl : G = 4 * Fintype.card ι := by
    have t1 := trace_mul_comm Q Q'
    rw [w087246, w105579, trace_one, trace_one, Nat.cast_inj] at t1
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1
    omega
  have r1 : ∀ (R : Type) [Field R] [CharZero R], w693447 R Q * w693447 R Q' = 1 := fun R _ _ => by rw [← w700150, w087246, w035830]
  let e := Equiv.refl (ι × w135023)
  have j : ∀ (R : Type) [Field R] [CharZero R] x, J _ R * (w693447 R Q' * v231836 e R x * w693447 R Q) =
      (w693447 R Q)ᵀ * v231836 e R (w693447 R S * x) * w693447 R Q := fun R _ _ x => by
    rw [← Matrix.map_J _ (Rat.castHom R), ← w358612, map_mul, ← w148581 e _ Rat.cast_zero]
    change w693447 R (Qᵀ * v231836 e ℚ S * Q) * _ = _
    rw [w700150, w700150, Matrix.mul_assoc _ (w693447 R Q), ← Matrix.mul_assoc (w693447 R Q), ← Matrix.mul_assoc (w693447 R Q), r1,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]; rfl
  refine ⟨⟨fun R _ _ => (w608582 (w693447 R Q) (w693447 R Q') (r1 R) (by rw [← w700150, w105579, w035830])).comp (v231836 e R), fun R _ _ x => ?_,
    fun R _ _ x y a => w560171 e (fun _ => .inl 0) ?_, fun x a => ?_, fun x a => ?_⟩, fun K _ _ Γ x a b => ?_⟩
  · change w693447 R (Q' * v231836 e ℚ x * Q) = w693447 R Q' * v231836 e R (w693447 R x) * w693447 R Q
    rw [w700150, w700150, ← w148581 e _ Rat.cast_zero]
  · have := congrArg (w693447 R Q * · * w693447 R Q') (show w693447 R Q' * v231836 e R x * w693447 R Q = w693447 R Q' * v231836 e R y * w693447 R Q from a)
    simpa only [← Matrix.mul_assoc, r1, Matrix.one_mul, Matrix.mul_assoc _ (w693447 R Q), Matrix.mul_one] using this
  · change (w693447 ℚ Q' * v231836 e ℚ x * w693447 ℚ Q)ᵀ * _ + _ * (w693447 ℚ Q' * v231836 e ℚ x * w693447 ℚ Q) = 0
    have : (S * x)ᵀ = S * x := by rw [transpose_mul, h, mul_neg, neg_eq_of_add_eq_zero_right a]
    rw [add_eq_zero_iff_neg_eq, ← mul_neg, ← J_transpose, ← transpose_mul, j, transpose_mul, transpose_mul, w731821, w818643 S, this,
      transpose_transpose, Matrix.mul_assoc]
  · change (-(_ * (w693447 ℝ Q' * v231836 e ℝ x * w693447 ℝ Q))).PosDef
    rw [j, ← Matrix.neg_mul, ← Matrix.mul_neg, ← map_neg]
    exact (w004121 e a).conjTranspose_mul_mul_same (Function.LeftInverse.injective (g := (w693447 ℝ Q').mulVec) fun v =>
      (mulVec_mulVec v _ (w693447 ℝ Q)).trans (by rw [← w700150, w105579, w035830, one_mulVec]))
  · have : w693447 K Q' * v231836 e K x * w693447 K Q = w693447 K T' * ((w693447 K S * x * w693447 K S') ⊗ₖ w693447 K u + x ⊗ₖ w693447 K v) * w693447 K T := by
      clear a b
      induction x using w287765 with
      | add x y p q =>
        rw [map_add, Matrix.mul_add, Matrix.add_mul, p, q, ← Matrix.add_mul, ← Matrix.mul_add, mul_add, add_mul, add_kronecker,
          add_kronecker, add_add_add_comm]
      | h c x =>
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, ← smul_add]
        rw [← w148581 e _ Rat.cast_zero, ← w700150, ← w700150, show Q' * v231836 e ℚ x * Q = _ from w343697 x, w700150, w700150, ← w700150 K S,
          ← w700150 K (S * x)]
        congr 3; ext; simp
    change w693447 K Q' * v231836 e K x * w693447 K Q ∈ _
    rw [this]
    exact fun i j => Γ.sum_mem fun k _ => Γ.mul_mem (Γ.sum_mem fun l _ => Γ.mul_mem (w020316.v509008 Γ _ _) (Γ.add_mem
      (Γ.mul_mem (b _ _) (w209388.v509008 Γ _ _)) (Γ.mul_mem (a _ _) (w574720.v509008 Γ _ _)))) (w617143.v509008 Γ _ _)

end w581521.w418758
