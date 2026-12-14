import P.M70514
import P.M70985
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w736679
open MvPolynomial IntermediateField E291425 Matrix w901613.w546555 w901613.W
open w955610 (v343061 v159054 w001567)
open w901613.w885523 (w231743 w366016 w219229 Lift w703009 w854589 w028416)
noncomputable section
variable {κ Ω W : Type} [Field κ] [Field Ω] [Field W] {N : ℕ}

theorem v477196 {u v : Fin 2 → Ω} (hu : u ≠ 0) (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ ν : Ω, v = ν • u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  refine ⟨v k / u k, _root_.funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  clear hk
  revert k i
  exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, (sub_eq_zero.1 h).symm⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 h, rfl⟩⟩

theorem w201548 {σ : Type} (e : Ω →+* W) (y : σ → Ω) (A : MvPolynomial σ Ω) : eval (e ∘ y) (map e A) = e (eval y A) :=
  (map_eval e y A).symm

def v957874 (M : Matrix (Fin 2) (Fin 2) Ω) (h : M.det ≠ 0) : v838904 Ω 1 where
  F i := ∑ j, C (M i j) * X j
  d := 1
  d_pos := one_pos
  hom _ := .sum _ _ _ fun j _ => (isHomogeneous_X _ j).C_mul _
  w721993 y e := eq_zero_of_mulVec_eq_zero h (_root_.funext fun i => by simpa [mulVec, dotProduct] using e i)
theorem w036717 [Algebra Ω W] {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → W) :
    (v957874 M h).v987712 t = M.map (algebraMap Ω W) *ᵥ t := _root_.funext fun i => by simp [v957874, v838904.v987712, mulVec, dotProduct]
theorem w733088 {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : (v957874 M h).v987712 t = M *ᵥ t := w036717 h t
theorem w378054 (f : v838904 Ω N) (y : Fin (N + 1) → Ω) (A : w704041 Ω N) : eval y (f.pull A) = eval (f.v987712 y) A := f.w506261 y A

def v558972 {R : Type} [CommRing R] (a b c : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![b 1 * (a 0 * c 1 - a 1 * c 0), -b 0 * (a 0 * c 1 - a 1 * c 0);
    -a 1 * (c 0 * b 1 - c 1 * b 0), a 0 * (c 0 * b 1 - c 1 * b 0)]
theorem w219274 (e : Ω →+* W) (a b c : Fin 2 → Ω) : (v558972 a b c).map e = v558972 (e ∘ a) (e ∘ b) (e ∘ c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v558972]
theorem w185835 {M : Matrix (Fin 2) (Fin 2) W} (hM : M.det ≠ 0) {a b c : Fin 2 → W} {α β γ : W}
    (h1 : M *ᵥ ![1, 0] = α • a) (h2 : M *ᵥ ![0, 1] = β • b) (h3 : M *ᵥ ![1, 1] = γ • c) : ∃ ν : W, ν • (v558972 a b c * M) = 1 := by
  have a0 : M 0 0 = α * a 0 := by simpa [mulVec, dotProduct] using congrFun h1 0
  have a1 : M 1 0 = α * a 1 := by simpa [mulVec, dotProduct] using congrFun h1 1
  have w277002 : M 0 1 = β * b 0 := by simpa [mulVec, dotProduct] using congrFun h2 0
  have w747348 : M 1 1 = β * b 1 := by simpa [mulVec, dotProduct] using congrFun h2 1
  have c0 : M 0 0 + M 0 1 = γ * c 0 := by simpa [mulVec, dotProduct] using congrFun h3 0
  have c1 : M 1 0 + M 1 1 = γ * c 1 := by simpa [mulVec, dotProduct] using congrFun h3 1
  have D : M.det = α * β * (a 0 * b 1 - a 1 * b 0) := by rw [det_fin_two, a0, a1, w277002, w747348]; ring
  have k : γ • (v558972 a b c * M) = (M.det * (a 0 * b 1 - a 1 * b 0)) • (1 : Matrix (Fin 2) (Fin 2) W) := by
    rw [a0, w277002] at c0
    rw [a1, w747348] at c1
    rw [D, eta_fin_two M, a0, a1, w277002, w747348, v558972, mul_fin_two, one_fin_two]
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    · linear_combination α * (a 0 * b 1 - a 1 * b 0) * (a 1 * c0 - a 0 * c1)
    · ring
    · ring
    · linear_combination β * (a 0 * b 1 - a 1 * b 0) * (b 0 * c1 - b 1 * c0)
  exact ⟨_, by rw [mul_smul, k, inv_smul_smul₀ (mul_ne_zero hM (right_ne_zero_of_mul (D ▸ hM)))]⟩

variable [IsAlgClosed Ω]

def v817012 (e : Ω →+* W) (f : v838904 Ω N) : v838904 W N := letI := e.toAlgebra; w910061 W f
theorem w407848 (e : Ω →+* W) (f : v838904 Ω N) (i) : (v817012 e f).F i = map e (f.F i) := rfl
theorem w301755 [Algebra Ω W] (f : v838904 Ω N) (y : Fin (N + 1) → W) : (v817012 (algebraMap Ω W) f).v987712 y = f.v987712 y :=
  _root_.funext fun i => aeval_map_algebraMap W y (f.F i)
theorem w961281 (e : Ω →+* W) (f : v838904 Ω N) : (v817012 e f).v511422 = map e f.v511422 := by
  rw [v838904.v511422, v838904.v511422, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem w728732 (e : Ω →+* W) (f g : v838904 Ω N) : v817012 e (f.v115946 g) = (v817012 e f).v115946 (v817012 e g) :=
  v838904.w877949 (_root_.funext fun _ => map_bind₁ _ _ _) rfl
theorem w853507 (e : Ω →+* W) (φ : ℕ → v838904 Ω 1) : ∀ n, comp (fun j => v817012 e (φ j)) n = v817012 e (comp φ n)
  | 0 => v838904.w877949 (_root_.funext fun _ => (map_X _ _).symm) rfl
  | n + 1 => (congrArg (v838904.v115946 · _) (w853507 e φ n)).trans (w728732 e _ _).symm
theorem w437624 [Algebra Ω W] (f : v838904 Ω N) {w : Fin (N + 1) → W} (h : AlgebraicIndependent Ω w) :
    AlgebraicIndependent Ω (f.v987712 w) := algebraicIndependent_iff.2 fun A e =>
  (map_eq_zero_iff _ f.w338841).1 (h.eq_zero_of_aeval_eq_zero _ ((f.w506261 w A).trans e))
theorem w905617 (f : v838904 Ω N) (i) : f.F i ≠ 0 := f.w081641 i ▸ (map_ne_zero_iff _ f.w338841).2 (X_ne_zero i)

theorem v870094 (Θ : v838904 Ω 1) {G : Fin 2 → w704041 Ω 1} (hG : (G 0).IsHomogeneous Θ.d) (h : G 0 * Θ.F 1 = G 1 * Θ.F 0) :
    ∃ c, ∀ i, G i = C c * Θ.F i := by
  have w073250 := w819797 Θ.pull.toRingHom Θ.w338841 Θ.w979025
    ((X_prime (i := (0 : Fin 2)) (R := Ω)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 zero_ne_one))
  obtain ⟨g, e⟩ : Θ.F 0 ∣ G 0 := (show IsRelPrime (Θ.F 0) (Θ.F 1) from Θ.w081641 0 ▸ Θ.w081641 1 ▸ w073250
    ).dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by
    by_cases z : g = 0
    · rw [z, totalDegree_zero]
    have := hG.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain (w905617 Θ 0) z, (Θ.hom 0).totalDegree (w905617 Θ 0)] at this
    omega)⟩
  refine ⟨c, Fin.forall_fin_two.2 ⟨e.trans (mul_comm _ _), mul_right_cancel₀ (w905617 Θ 0) ?_⟩⟩
  rw [← h, e]; ring

theorem v852754 (g : Ω →+* W) {J : w704041 Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) : ∃ Z : Set (Fin 2 → Ω), Z.Finite ∧
    ∀ s : Fin 2 → W, eval s (map g J) = 0 → ∃ z ∈ Z, ∃ a : W, s = a • g ∘ z := by
  letI := g.toAlgebra
  have p : w955610.v855993.v023688 (![0, 1] : Fin 2 → Ω) ![1, 0] J ≠ 0 := fun e => h0 (w824027 h (by simp) e)
  refine ⟨_, ((Polynomial.finite_setOf_isRoot p).image fun r => ![r, 1]).insert ![1, 0], fun s hs => ?_⟩
  replace hs : aeval s J = 0 := (eval_map g s J).symm.trans hs
  by_cases z : s 1 = 0
  · exact ⟨_, .inl rfl, s 0, _root_.funext (Fin.forall_fin_two.2 ⟨by simp, by simp [z]⟩)⟩
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one Ω _ (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible (not_not.1 fun n => w954070 h h0 n hs : IsAlgebraic Ω (s 0 / s 1)).isIntegral))
  have e : s = s 1 • g ∘ ![r, 1] := _root_.funext (Fin.forall_fin_two.2
    ⟨(mul_div_cancel₀ _ z).symm.trans (congrArg (s 1 * ·) hr.symm), by simp⟩)
  refine ⟨_, .inr ⟨r, ?_, rfl⟩, _, e⟩
  rw [e, w399216 h] at hs
  refine (w955610.v855993.w249703 _ _ r J).trans (Eq.trans (congrArg (eval · J) (_root_.funext ?_)) ((map_eq_zero g).1
    (((w201548 g ![r, 1] J).symm.trans (eval_map _ _ _)).trans ((mul_eq_zero.1 hs).resolve_left (pow_ne_zero _ z)))))
  exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩

theorem norm (g : Ω →+* W) {J : w704041 Ω 1} {e : ℕ} (h : J.IsHomogeneous e) (h0 : J ≠ 0) :
    ∃ 𝓝 : Set (Matrix (Fin 2) (Fin 2) Ω), 𝓝.Finite ∧ ∀ M : Matrix (Fin 2) (Fin 2) W, M.det ≠ 0 →
      (∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → W)), eval (M *ᵥ v) (map g J) = 0) →
      ∃ L ∈ 𝓝, L.det ≠ 0 ∧ ∃ ν : W, ν • (L.map g * M) = 1 := by
  obtain ⟨Z, f, w512847⟩ := v852754 g h h0
  refine ⟨_, (f.prod (f.prod f)).image fun p => v558972 p.1 p.2.1 p.2.2, fun M hM r => ?_⟩
  obtain ⟨a, a1, α, a2⟩ := w512847 _ (r _ (.inl rfl))
  obtain ⟨b, w747348, β, w583709⟩ := w512847 _ (r _ (.inr (.inl rfl)))
  obtain ⟨c, c1, γ, c2⟩ := w512847 _ (r _ (.inr (.inr rfl)))
  obtain ⟨ν, hν⟩ := w185835 hM a2 w583709 c2
  rw [← w219274] at hν
  refine ⟨v558972 a b c, ⟨(a, b, c), ⟨a1, w747348, c1⟩, rfl⟩, fun z => ?_, ν, hν⟩
  have := congrArg det hν
  rw [det_smul, det_mul, ← g.mapMatrix_apply, ← g.map_det, z, map_zero, zero_mul, mul_zero, det_one] at this
  exact zero_ne_one this

variable {m m' : ℕ} {ι ι' : Fin 3 → w704041 Ω 1} {q q' r : w704041 Ω 2}

omit [IsAlgClosed Ω] in
theorem w795709 [Algebra Ω W] (t : Fin 2 → W) (r : w704041 Ω 2) : aeval t (bind₁ ι r) = aeval (v749107 ι t) r := aeval_bind₁ _ _ _
omit [IsAlgClosed Ω] in
theorem w199244 [Algebra Ω W] (h : w682678 m ι q) (c : W) (t : Fin 2 → W) : v749107 ι (c • t) = c ^ m • v749107 ι t :=
  _root_.funext fun i => w399216 (h.hom.1 i) c t
omit [IsAlgClosed Ω] in
theorem v489398 (h : w682678 m ι q) : w042895 q ∧ q.totalDegree = m := w042895.w647353 h.hom.2 h.prime.ne_zero
omit [IsAlgClosed Ω] in
theorem on (h : w682678 m ι q) (d : q ∣ r) (t : Fin 2 → Ω) : eval (v749107 ι t) r = 0 :=
  d.elim fun c e => (w795709 t r).symm.trans (by rw [e, map_mul, h.on, zero_mul, map_zero])

theorem w377413 (h : w682678 m ι q) (e : bind₁ ι r = 0) : q ∣ r := by
  rw [← sum_homogeneousComponent r]
  refine Finset.dvd_sum fun k hk => (h.v375454 (homogeneousComponent_isHomogeneous k r)).1 ?_
  have g : ∀ k, bind₁ ι (homogeneousComponent k r) ∈ homogeneousSubmodule _ Ω (m * k) := fun k =>
    (homogeneousComponent_isHomogeneous k r).aeval ι h.hom.1
  have := congrArg (homogeneousComponent (m * k)) ((congrArg (bind₁ ι) (sum_homogeneousComponent r)).trans e)
  rwa [map_sum, map_sum, map_zero, Finset.sum_eq_single_of_mem k hk fun j _ n => (homogeneousComponent_of_mem (g j)).trans
    (if_neg fun c => n (Nat.eq_of_mul_eq_mul_left h.v585129 c).symm), homogeneousComponent_of_mem (g k), if_pos rfl] at this

theorem inj (h : w682678 m ι q) : ∃ D : w704041 Ω 1, D ≠ 0 ∧ ∀ (W : Type) [Field W] [Algebra Ω W] (s s' : Fin 2 → W) (a : W),
    a ≠ 0 → v749107 ι s' = a • v749107 ι s → aeval s D * (s' 0 * s 1 - s' 1 * s 0) = 0 := by
  obtain ⟨A, B, n, hA, hB, h1, h2⟩ := h.v308409
  refine ⟨_, mt (h.v375454 hA).1 h1, fun W _ _ s s' a a0 e => mul_left_cancel₀ (pow_ne_zero n a0) ?_⟩
  have k := congrArg (aeval s) h2
  have k' := congrArg (aeval s') h2
  simp only [map_mul, aeval_X, w795709] at k k' ⊢
  rw [e, w399216 hA, w399216 hB] at k'
  linear_combination s 1 * k' - a ^ n * s' 1 * k

variable [CharZero Ω]

theorem w612454 {M : Matrix (Fin 2) (Fin 2) Ω} (h : M.det ≠ 0) (t : Fin 2 → Ω) : eval t (v957874 M h).v511422 ≠ 0 := by
  have e := totalDegree_eq_zero_iff_eq_C.1 ((v957874 M h).w854214.totalDegree (v957874 M h).w258796)
  rw [e, eval_C]
  exact fun z => (v957874 M h).w258796 (e.trans (by rw [z, map_zero]))

theorem w118672 (w448229 : w157879) (h : w682678 m ι q) (h' : w682678 m' ι' q') (d : q ∣ q') :
    m = m' ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ ∀ t : Fin 2 → Ω, v749107 ι' t = v749107 ι (M *ᵥ t) := by
  have d' := (h.prime.associated_of_dvd h'.prime d).symm.dvd
  obtain rfl : m = m' := by
    rw [← (v489398 h).2, ← (v489398 h').2]
    exact (totalDegree_le_of_dvd_of_isDomain d h'.prime.ne_zero).antisymm (totalDegree_le_of_dvd_of_isDomain d' h.prime.ne_zero)
  exact ⟨rfl, (w448229 Ω m ι q h).2.2.1 ι' ⟨⟨h'.hom.1, h.hom.2⟩, h'.nz, h.prime, (h'.v375454 h.hom.2).2 d'⟩⟩

theorem w853860 (w448229 : w157879) [IsAlgClosed W] (e : Ω →+* W) (h : w682678 m ι q) : w682678 m (fun i => map e (ι i)) (map e q) :=
  letI := e.toAlgebra; (w448229 Ω m ι q h).2.2.2.1 W

end
end w901613.w736679
