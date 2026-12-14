import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.S
open Matrix MvPolynomial Filter Topology

theorem w387345 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h (mem_support_iff.1 m), Finsupp.weight_apply, mul_left_comm]
  simp [Finsupp.sum]

theorem v738330 {A κ : Type} [Finite κ] (P : A → MvPolynomial κ ℂ) :
    ∃ T : Set A, T.Finite ∧ ∀ x a, eval x (P a) ≠ 0 → ∃ a ∈ T, eval x (P a) ≠ 0 := by
  obtain ⟨s, a, b⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span (Set.range P)))
  obtain ⟨T, -, c, d⟩ := s.finite_toSet.exists_subset_finite_image_eq (Set.image_univ.symm ▸ a : _ ⊆ P '' Set.univ)
  refine ⟨T, c, fun x u h => by_contra fun n => h ((b.le.trans (Ideal.span_le.2 ?_ : _ ≤ RingHom.ker (eval x)))
    (Ideal.subset_span ⟨u, rfl⟩))⟩
  rw [← d]
  rintro _ ⟨v, m, rfl⟩
  exact by_contra fun k => n ⟨v, m, k⟩

theorem w605494 {Z κ : Type} [Fintype κ] [DecidableEq κ] {𝓡 : Subalgebra ℂ (Z → ℂ)} {F : Z → Matrix κ κ ℂ}
    (h : ∀ i j, (F · i j) ∈ 𝓡) : (fun z => (F z).det) ∈ 𝓡 ∧ ∀ i j, (fun z => (F z).adjugate i j) ∈ 𝓡 := by
  let M : Matrix κ κ 𝓡 := of fun i j => ⟨_, h i j⟩
  let φ := fun z => (Pi.evalRingHom (fun _ => ℂ) z).comp 𝓡.val.toRingHom
  exact ⟨(congrArg (· ∈ 𝓡) (funext fun z => (φ z).map_det M)).mp M.det.2, fun i j =>
    (congrArg (· ∈ 𝓡) (funext fun z => congrFun (congrFun ((φ z).map_adjugate M) i) j)).mp (M.adjugate i j).2⟩

section
variable {E κ : Type} {𝒮 : Subring ((E → ℂ) × (E → ℂ))} {σ : ℂ →+* ℂ} (c : ∀ a : ℂ, (fun _ => a, fun _ => σ a) ∈ 𝒮)
include c
theorem w132371 {U U' : κ → E → ℂ} (h : ∀ j, (U j, U' j) ∈ 𝒮) (R : MvPolynomial κ ℂ) :
    (fun q => eval₂ (.id ℂ) (U · q) R, fun q => eval₂ σ (U' · q) R) ∈ 𝒮 := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact c a
  | add P Q a b => simp only [eval₂_add]; exact add_mem a b
  | mul_X P i a => simp only [eval₂_mul, eval₂_X]; exact mul_mem a (h i)
theorem w376406 {n N : ℕ} {F F' : E → Matrix (Fin n) (Fin N) ℂ} (h : ∀ i a, ((F · i a), (F' · i a)) ∈ 𝒮)
    (L : Matrix (Fin N) (Fin n) ℂ) : (fun q => (L * F q).det, fun q => (L.map σ * F' q).det) ∈ 𝒮 := by
  have e : ∀ (τ : ℂ →+* ℂ) (M : Matrix (Fin n) (Fin N) ℂ), eval₂ τ (fun j : Fin n × Fin N => M j.1 j.2)
      (of fun i a => ∑ l, C (L i l) * X (l, a)).det = (L.map τ * M).det := fun τ M =>
    ((eval₂Hom τ _).map_det _).trans (congrArg det (Matrix.ext fun i j => by simp [mul_apply]))
  have := w132371 c (fun j : Fin n × Fin N => h j.1 j.2) (of fun i a => ∑ l, C (L i l) * X (l, a)).det
  simp only [e] at this
  exact this
end

structure w704041 (n r : ℕ) where
  w047994 : MvPolynomial (Fin r) ℂ
  w260135 : MvPolynomial (Fin r) ℂ
  w645496 : Fin n → Fin r → MvPolynomial (Fin r) ℂ
  w239012 : Fin n → Fin n → Fin n → MvPolynomial (Fin r) ℂ
  w210908 : Fin n → Fin n → Fin n → MvPolynomial (Fin r) ℂ
variable {n r N : ℕ} (Q : w704041 n r) (α : Fin n → Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin N) ℂ) (k : ℕ)
def w338194 {R : Type} [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R := ∑ i, x i • (α i).map (Int.cast : ℤ → R)
structure w911996 (σ : ℂ →+* ℂ) (t : Fin r → ℂ) (g : Matrix (Fin n) (Fin n) ℂ) (dt : Fin n → Fin r → ℂ)
    (dg : Fin n → Fin n → Fin n → ℂ) (ω : Matrix (Fin N) (Fin n) ℂ → ℂ) : Prop where
  e1 : g.det = eval₂ σ t Q.w047994
  e2 : ∀ L, (L.map σ * g * B.map σ).det ^ k = eval₂ σ t Q.w260135 * ω L ^ k
  w694113 : ∀ a i, ∑ l, g l a * dt l i = eval₂ σ t (Q.w645496 a i)
  w033666 : ∀ a i j, (g.adjugate * of fun i j => ∑ l, g l a * dg l i j) i j = eval₂ σ t (Q.w239012 a i j)
  w574061 : ∀ a i j, (g.adjugate * w338194 α (g · a) * g) i j = eval₂ σ t (Q.w210908 a i j)
variable {Q α B k}

theorem w112052 {R Z : Type} [CommRing R] (c : ℂ →+* R) (φ : Z → R →+* ℂ) (ψ : R →+* ℂ)
    (T : ∀ a b, (∀ q, φ q a = φ q b) → ψ a = ψ b) (t : Fin r → R) (g : Matrix (Fin n) (Fin n) R) (dt : Fin n → Fin r → R)
    (dg : Fin n → Fin n → Fin n → R) (ω : Matrix (Fin N) (Fin n) ℂ → R) (h : ∀ q, w911996 Q α B k ((φ q).comp c) (φ q ∘ t)
      (g.map (φ q)) (fun l i => φ q (dt l i)) (fun l i j => φ q (dg l i j)) (φ q ∘ ω)) :
    w911996 Q α B k (ψ.comp c) (ψ ∘ t) (g.map ψ) (fun l i => ψ (dt l i)) (fun l i j => ψ (dg l i j)) (ψ ∘ ω) := by
  have K : ∀ {a b : R} {a' b' : (R →+* ℂ) → ℂ}, (∀ χ : R →+* ℂ, χ a = a' χ) → (∀ χ : R →+* ℂ, χ b = b' χ) →
      (∀ q, a' (φ q) = b' (φ q)) → a' ψ = b' ψ := fun u v w =>
    (u ψ).symm.trans ((T _ _ fun q => (u _).trans ((w q).trans (v _).symm)).trans (v ψ))
  have n0 := fun P (χ : R →+* ℂ) => eval₂_comp_left χ c t P
  have n1 : ∀ χ : R →+* ℂ, ∀ i j, χ (g.adjugate i j) = (g.map χ).adjugate i j := fun χ i j =>
    congrFun (congrFun (χ.map_adjugate g) i) j
  have w570428 : ∀ (L : Matrix (Fin N) (Fin n) ℂ) (χ : R →+* ℂ), χ ((L.map c * g * B.map c).det ^ k) =
      (L.map (χ.comp c) * g.map χ * B.map (χ.comp c)).det ^ k := fun L χ => by
    rw [map_pow, χ.map_det, χ.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
    rfl
  have w780395 : ∀ L (χ : R →+* ℂ), χ (eval₂ c t Q.w260135 * ω L ^ k) = eval₂ (χ.comp c) (χ ∘ t) Q.w260135 * χ (ω L) ^ k := fun L χ => by
    rw [map_mul, map_pow, n0]
  have w074350 : ∀ a i (χ : R →+* ℂ), χ (∑ l, g l a * dt l i) = ∑ l, g.map χ l a * χ (dt l i) := by simp
  have w809400 : ∀ a i j (χ : R →+* ℂ), χ ((g.adjugate * of fun i j => ∑ l, g l a * dg l i j) i j) =
      ((g.map χ).adjugate * of fun i j => ∑ l, g.map χ l a * χ (dg l i j)) i j := by simp [mul_apply, n1]
  have w888237 : ∀ a i j (χ : R →+* ℂ), χ ((g.adjugate * w338194 α (g · a) * g) i j) =
      ((g.map χ).adjugate * w338194 α (g.map χ · a) * g.map χ) i j := by simp [mul_apply, n1, w338194, Matrix.sum_apply]
  exact ⟨K (fun χ => χ.map_det g) (n0 _) fun q => (h q).e1, fun L => K (w570428 L) (w780395 L) fun q => (h q).e2 L,
    fun a i => K (w074350 a i) (n0 _) fun q => (h q).w694113 a i, fun a i j => K (w809400 a i j) (n0 _) fun q => (h q).w033666 a i j,
    fun a i j => K (w888237 a i j) (n0 _) fun q => (h q).w574061 a i j⟩

theorem v159054 {E : Type} {𝒮 : Subring ((E → ℂ) × (E → ℂ))} {σ : ℂ →+* ℂ} (c : ∀ a : ℂ, (fun _ => a, fun _ => σ a) ∈ 𝒮)
    {X : Set E} {q' : E} (T : ∀ a ∈ 𝒮, (∀ q ∈ X, a.1 q = 0) → a.2 q' = 0) {t t' : Fin r → E → ℂ}
    {g g' : Fin n → Fin n → E → ℂ} {dt w092209 : Fin n → Fin r → E → ℂ} {dg w102650 : Fin n → Fin n → Fin n → E → ℂ}
    {ω ω' : Matrix (Fin N) (Fin n) ℂ → E → ℂ} (h1 : ∀ i, (t i, t' i) ∈ 𝒮) (h2 : ∀ i j, (g i j, g' i j) ∈ 𝒮)
    (h3 : ∀ l i, (dt l i, w092209 l i) ∈ 𝒮) (h4 : ∀ l i j, (dg l i j, w102650 l i j) ∈ 𝒮) (h5 : ∀ L, (ω L, ω' L) ∈ 𝒮)
    (h : ∀ q ∈ X, w911996 Q α B k (.id ℂ) (t · q) (of (g · · q)) (dt · · q) (dg · · · q) (ω · q)) :
    w911996 Q α B k σ (t' · q') (of (g' · · q')) (w092209 · · q') (w102650 · · · q') (ω' · q') :=
  w112052 (R := 𝒮) (((Pi.constRingHom E ℂ).prod ((Pi.constRingHom E ℂ).comp σ)).codRestrict 𝒮 c)
    (fun q : X => (Pi.evalRingHom (fun _ => ℂ) q.1).comp ((RingHom.fst _ _).comp 𝒮.subtype))
    ((Pi.evalRingHom (fun _ => ℂ) q').comp ((RingHom.snd _ _).comp 𝒮.subtype))
    (fun a b e => sub_eq_zero.1 (T _ (a - b).2 fun q m => sub_eq_zero.2 (e ⟨q, m⟩))) (fun i => ⟨_, h1 i⟩)
    (of fun i j => ⟨_, h2 i j⟩) (fun l i => ⟨_, h3 l i⟩) (fun l i j => ⟨_, h4 l i j⟩) (fun L => ⟨_, h5 L⟩) fun q => h q q.2

variable {t : Fin r → ℂ} {g g' : Matrix (Fin n) (Fin n) ℂ} {dt w092209 : Fin n → Fin r → ℂ} {dg w102650 : Fin n → Fin n → Fin n → ℂ}
  {ω ω' : Matrix (Fin N) (Fin n) ℂ → ℂ}
theorem w911996.smul {m : ℕ} (h : w911996 Q α B k (.id ℂ) t g dt dg ω) (h1 : Q.w047994.IsHomogeneous (m * n))
    (h2 : Q.w260135.IsHomogeneous (k * m * N + 1)) (h3 : ∀ a i, (Q.w645496 a i).IsHomogeneous (m + 1))
    (h4 : ∀ a i j, (Q.w239012 a i j).IsHomogeneous (m * (n + 1))) (h5 : ∀ a i j, (Q.w210908 a i j).IsHomogeneous (m * (n + 1)))
    {s : ℂ} (s0 : s ≠ 0) : w911996 Q α B k (.id ℂ) (s ^ k • t) (s ^ (k * m) • g) (s ^ k • dt) (s ^ (k * m) • dg) (s⁻¹ • ω) := by
  obtain ⟨e1, e2, w694113, w033666, w574061⟩ := h
  simp only [eval₂_id] at e1 e2 w694113 w033666 w574061
  refine ⟨?_, fun L => ?_, fun a i => ?_, fun a i j => ?_, fun a i j => ?_⟩ <;> rw [eval₂_id]
  · rw [w387345 h1, ← e1, det_smul, Fintype.card_fin]
    ring
  · rw [w387345 h2, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin, mul_pow, e2, Pi.smul_apply, smul_eq_mul,
      mul_pow, inv_pow]
    field_simp
    ring
  · rw [w387345 (h3 a i), ← w694113, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  all_goals obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.pos.ne'
  · rw [w387345 (h4 a i j), ← w033666, adjugate_smul]
    simp only [mul_apply, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Fintype.card_fin,
      Nat.succ_sub_one, Nat.succ_eq_add_one]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l _ => by ring
  · rw [w387345 (h5 a i j), ← w574061, adjugate_smul, show w338194 α (fun l => (s ^ (k * m) • g) l a) = s ^ (k * m) • w338194 α (g · a) by
      simp only [w338194, Finset.smul_sum, Matrix.smul_apply, smul_assoc]]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin, Nat.succ_sub_one,
      Nat.succ_eq_add_one]
    ring

theorem v779970 (σ : ℂ ≃+* ℂ) (w450000 : 0 < k) (S : w911996 Q α B k (.id ℂ) t g dt dg ω) (S' : w911996 Q α B k σ (σ ∘ t) g' w092209 w102650 ω')
    (d : g'.det ≠ 0) {A : Matrix (Fin N) (Fin n) ℂ} {F F' : Matrix (Fin n) (Fin N) ℂ} {h : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (w310890 : μ ≠ 0) (u : IsUnit h.det) (a0 : A * B = 1) (a1 : ω A = 1) (a2 : A * F' = 1) (a3 : g * B = F * (A * g * B))
    (w560602 : ∀ L, ω' L = μ * (L.map σ * h⁻¹ * F').det) : ∃ w : Matrix (Fin n) (Fin n) ℂ, w.det = 1 ∧ w * g.map σ = g' ∧
      (∀ x, w * w338194 α x = w338194 α (w *ᵥ x) * w) ∧ h * w * F.map σ = F' * (A * (h * w * F.map σ)) ∧
      (A * (h * w) * F.map σ).det ^ k = μ ^ k := by
  have S1 : w911996 Q α B k σ (σ ∘ t) (g.map σ) _ _ _ :=
    w112052 (.id ℂ) (fun _ : Unit => .id ℂ) σ (fun a b e => congrArg σ (e ())) t g dt dg ω fun _ => S
  have e := S1.e1.trans S'.e1.symm
  have d1 := (e.trans_ne d).isUnit
  have w277002 := congrArg (·.map (σ : ℂ →+* ℂ)) a0
  have w462446 := congrArg (·.map (σ : ℂ →+* ℂ)) a3
  have w747348 := S1.e2 A
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), RingHom.coe_coe, Function.comp_apply, a1, map_one,
    one_pow, mul_one] at w277002 w462446 w747348
  have w574061 := fun a => Matrix.ext fun i j => (S1.w574061 a i j).trans (S'.w574061 a i j).symm
  generalize g.map σ = G at *
  obtain ⟨w, rfl⟩ : ∃ w, g' = w * G := ⟨g' * G⁻¹, (nonsing_inv_mul_cancel_right _ _ d1).symm⟩
  have w247127 : w.det = 1 := mul_right_cancel₀ d1.ne_zero (by rw [← det_mul, ← e, one_mul])
  have m0 : (A.map σ * G * B.map σ).det ≠ 0 := (isUnit_det_of_left_inverse (B := A.map σ * G⁻¹ * F.map σ) (by
    rw [Matrix.mul_assoc _ (F.map σ), ← w462446, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ d1, w277002])).ne_zero
  have key : ∀ L : Matrix (Fin N) (Fin n) ℂ, (L * (h * w * F.map σ)).det ^ k = μ ^ k * (L * F').det ^ k := fun L => by
    have := S'.e2 ((L * h).map σ.symm)
    rw [w560602, ← w747348] at this
    simp only [Matrix.map_map, RingHom.coe_coe, Function.comp_def, RingEquiv.apply_symm_apply, Matrix.map_id'] at this
    rw [Matrix.mul_assoc _ (w * G), Matrix.mul_assoc w, w462446, mul_nonsing_inv_cancel_right _ _ u, ← Matrix.mul_assoc w,
      ← Matrix.mul_assoc (L * h), det_mul, mul_pow, mul_comm, mul_pow] at this
    simpa only [Matrix.mul_assoc] using mul_left_cancel₀ (pow_ne_zero k m0) this
  have w456038 := key A
  rw [a2, det_one, one_pow, mul_one] at w456038
  refine ⟨w, w247127, rfl, fun x => ?_, ?_, by rwa [Matrix.mul_assoc]⟩
  · have : ∀ a, w * w338194 α (G · a) = w338194 α ((w * G) · a) * w := fun a => by
      have := congrArg (w * G * · * G⁻¹) (w574061 a)
      simp only [← mul_assoc, mul_adjugate, mul_assoc w G G.adjugate, ← e, Matrix.smul_mul, Matrix.mul_smul, one_mul,
        mul_one, mul_nonsing_inv_cancel_right _ _ d1] at this
      exact smul_right_injective _ d1.ne_zero this
    have l : ∀ (M : Matrix (Fin n) (Fin n) ℂ) b, w338194 α (M *ᵥ b) = ∑ a, b a • w338194 α (M · a) := fun M b => by
      simp only [w338194, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm]
      exact Finset.sum_comm
    obtain ⟨b, rfl⟩ : ∃ b, x = G *ᵥ b := ⟨G⁻¹ *ᵥ x, by rw [mulVec_mulVec, mul_nonsing_inv _ d1, one_mulVec]⟩
    simp only [mulVec_mulVec, l, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, this]
  generalize h * w * F.map σ = W at *
  have m1 : (A * W).det ≠ 0 := fun z => pow_ne_zero k w310890 (by rw [← w456038, z, zero_pow w450000.ne'])
  rw [← Matrix.mul_assoc, ← sub_eq_zero, ← Matrix.one_mul W, ← Matrix.mul_assoc, Matrix.mul_one, ← Matrix.sub_mul]
  have w531508 : (1 - F' * A) * F' = 0 := by rw [Matrix.sub_mul, Matrix.mul_assoc, a2, Matrix.one_mul, Matrix.mul_one, sub_self]
  generalize 1 - F' * A = Y at w531508
  funext i
  have : cramer (A * W)ᵀ (Y i ᵥ* W) = 0 := funext fun j => by
    have := key (A.updateRow j (Y i))
    rw [updateRow_mul, updateRow_mul, det_eq_zero_of_row_eq_zero (A := (A * F').updateRow _ _) j fun l => by
      rw [updateRow_self]
      exact congrFun (congrFun w531508 i) l, zero_pow w450000.ne', mul_zero] at this
    exact (cramer_transpose_apply _ _ j).trans (eq_zero_of_pow_eq_zero this)
  have z := mulVec_cramer (A * W)ᵀ (Y i ᵥ* W)
  rw [this, mulVec_zero, det_transpose] at z
  exact (smul_eq_zero.1 z.symm).resolve_left m1

end w581521.w240050.S
