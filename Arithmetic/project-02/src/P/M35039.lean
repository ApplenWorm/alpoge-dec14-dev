import P.M31453

namespace w439130.v240138.w192637
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem w422261 {R : Subring K} {φ x : L} (h : x ∈ gen R {φ}) : x ∈ w163803 R φ :=
  isIntegral_algebraMap (R := gen R {φ}) (x := ⟨x, h⟩)

theorem w264471 {R : Subring K} {φ : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ w163803 R φ :=
  w422261 (w394308 h)

theorem w116410 {R R' : Subring K} (h : R ≤ R') {φ : L} : w163803 R φ ≤ w163803 R' φ := fun _ hx =>
  w832222.2 <| IsIntegral.map_of_comp_eq (T := gen R' {φ}) (Subring.inclusion (w095858 h subset_rfl))
    (RingHom.id L) rfl (w832222.1 hx)

theorem w528226 {W : ValuationSubring K} {U : ValuationSubring L} (h : w652623 W U) {φ x : L} (hφ : φ ∈ U)
    (hx : x ∈ w163803 W.toSubring φ) : x ∈ U := by
  have le : gen W.toSubring {φ} ≤ U.toSubring := w199476.2 ⟨fun a ha => (h a).2 ha, Set.singleton_subset_iff.2 hφ⟩
  have : IsIntegral U x := IsIntegral.map_of_comp_eq (T := U) (Subring.inclusion le) (RingHom.id L) rfl (w832222.1 hx)
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := U) (K := L)).1 this
  exact y.2

theorem w713358 {R : Subring K} {C : Subring L} (h : ∀ a ∈ R, algebraMap K L a ∈ C) {φ : L} (hφ : φ ∈ C) {p : K[X]}
    (hp : ∀ n, p.coeff n ∈ R) : aeval φ p ∈ C := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun n _ => by rw [Algebra.smul_def]; exact mul_mem (h _ (hp n)) (pow_mem hφ n)

theorem w510790 {R : Subring K} {C : Subring L} (h : ∀ a ∈ R, algebraMap K L a ∈ C) {φ z : L} (hφ : φ ∈ C) (hz : z ∈ C)
    {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) : aevalAeval φ z p ∈ C := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun n _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  exact mul_mem (w713358 h hφ (hp n)) (pow_mem hz n)

theorem w991419 (G : K[X][Y]) (n : ℕ) : (v608009 G).coeff n = derivative (G.coeff n) := by
  rw [v608009, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

theorem w039688 {R : Subring K} {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) (i j : ℕ) :
    ((v608009 p).coeff i).coeff j ∈ R := by
  rw [w991419, coeff_derivative]
  exact mul_mem (hp _ _) (add_mem (natCast_mem _ _) (one_mem _))

theorem w928994 {R : Subring K} {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) (i j : ℕ) :
    ((derivative p).coeff i).coeff j ∈ R := by
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast]
  exact mul_mem (hp _ _) (natCast_mem _ _)

theorem w678513 (G : K[X][Y]) : derivative (v608009 G) = v608009 (derivative G) := by
  ext1 n
  rw [coeff_derivative, w991419, w991419, coeff_derivative, derivative_mul]
  simp

theorem v113546 (d : Derivation K L L) (φ z : L) (G : K[X][Y]) :
    d (aevalAeval φ z G) = aevalAeval φ z (v608009 G) * d φ + aevalAeval φ z (derivative G) * d z := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : v608009 (p + q) = v608009 p + v608009 q := by ext1 n; simp [w991419]
    simp only [this, map_add, hp, hq]; ring
  | monomial n a =>
    have : v608009 (monomial n a) = monomial n (derivative a) := by
      ext1 i; rw [w991419, coeff_monomial, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial]
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval, smul_eq_mul, nsmul_eq_mul]
    ring

theorem w758081 (U : ValuationSubring L) {A B a b c s t μ : L} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hs : s ∈ U)
    (ht : t ∈ U) (h0 : a * c - b ^ 2 ≠ 0) (hH : (a * c - b ^ 2)⁻¹ ∈ U) (hB : B ≠ 0)
    (h1 : μ * (a * B - b * A) = s * A) (h2 : μ * (b * B - c * A) = t * B) : μ ∈ U := by
  by_cases h : A / B ∈ U
  · have : μ = (a * c - b ^ 2)⁻¹ * (c * s * (A / B) - b * t) := by
      field_simp
      linear_combination c * h1 - b * h2
    exact this ▸ mul_mem hH (sub_mem (mul_mem (mul_mem hc hs) h) (mul_mem hb ht))
  · have h' := (U.mem_or_inv_mem _).resolve_left h
    have hA : A ≠ 0 := fun e => h (by rw [e, zero_div]; exact zero_mem _)
    have : μ = (a * c - b ^ 2)⁻¹ * (b * s - a * t * (A / B)⁻¹) := by
      field_simp
      linear_combination b * h1 - a * h2
    exact this ▸ mul_mem hH (sub_mem (mul_mem hb hs) (mul_mem (mul_mem ha ht) h'))

theorem w802055 {φ y : L} (h : Transcendental K φ) {p q : K[X]} (hp : w388255 φ y p) (hq : w388255 φ y q) :
    p = q := transcendental_iff_injective.1 h (hp.symm.trans hq)

theorem w739073 {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (C : Subring A) (M : Matrix ι ι A)
    (v : ι → A) (hM : ∀ i j, M i j ∈ C) (w573381 : ∀ i, M.mulVec v i ∈ C) (i : ι) : M.det * v i ∈ C := by
  let N : Matrix ι ι C := fun i j => ⟨M i j, hM i j⟩
  have e : M = C.subtype.mapMatrix N := rfl
  have : M.det * v i = M.adjugate.mulVec (M.mulVec v) i := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  rw [this]
  refine sum_mem fun j _ => mul_mem ?_ (w573381 j)
  rw [e, ← RingHom.map_adjugate]
  exact (N.adjugate i j).2

theorem w835024 {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (C : Subring A) (M : Matrix ι ι A)
    (hM : ∀ i j, M i j ∈ C) : M.det ∈ C := by
  let N : Matrix ι ι C := fun i j => ⟨M i j, hM i j⟩
  have e : M = C.subtype.mapMatrix N := rfl
  rw [e, ← RingHom.map_det]
  exact N.det.2

theorem w375386 {φ : L} (h : Transcendental K φ) [FiniteDimensional K⟮φ⟯ L] (C : Subring L)
    (β : Fin (finrank K⟮φ⟯ L) → L) (p : Matrix _ _ K[X]) (hβ : ∀ a, β a ∈ C)
    (hp : ∀ a a', w388255 φ (β a * β a') (p a a')) (h0 : p.det ≠ 0) (hC : ∀ a a', aeval φ (p a a') ∈ C) (y : L)
    (hy : ∀ a, (Algebra.trace K⟮φ⟯ L (y * β a) : L) ∈ C) : aeval φ p.det * y ∈ C := by
  have e : (algebraMap K⟮φ⟯ L).mapMatrix (Algebra.traceMatrix K⟮φ⟯ β) = (aeval φ : K[X] →ₐ[K] L).mapMatrix p := by
    ext a a'; exact hp a a'
  have e' : algebraMap K⟮φ⟯ L (Algebra.traceMatrix K⟮φ⟯ β).det = aeval φ p.det := by
    rw [RingHom.map_det, AlgHom.map_det, e]
  have li : LinearIndependent K⟮φ⟯ β := by
    by_contra c
    have := Algebra.discr_zero_of_not_linearIndependent K⟮φ⟯ c
    rw [Algebra.discr_def] at this
    apply h0 (transcendental_iff_injective.1 h _)
    rw [← e', map_zero]
    convert map_zero (algebraMap K⟮φ⟯ L)
  have : Nonempty (Fin (finrank K⟮φ⟯ L)) := ⟨⟨0, finrank_pos⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank li (Fintype.card_fin _)
  have hb : (b : _ → L) = β := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have t := Algebra.traceMatrix_of_basis_mulVec b y
  rw [hb] at t
  rw [← b.sum_equivFun y, Finset.mul_sum, hb]
  refine sum_mem fun a _ => ?_
  rw [Algebra.smul_def, ← mul_assoc, ← e', ← map_mul]
  refine mul_mem ?_ (hβ a)
  have := w739073 (C.comap (algebraMap K⟮φ⟯ L)) (Algebra.traceMatrix K⟮φ⟯ β) (b.equivFun y)
    (fun i j => by have := hC i j; rwa [← hp i j] at this) (fun i => by rw [t]; exact hy i) a
  convert Subring.mem_comap.1 this

theorem w953023 (W : ValuationSubring K) {s : Set L} {y : L} (h : y ∈ gen (⊤ : Subring K) s) :
    ∃ a ∈ W, a ≠ 0 ∧ algebraMap K L a * y ∈ gen W.toSubring s := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | hx
    · by_cases h : a ∈ W
      · exact ⟨1, one_mem _, one_ne_zero, by simpa using w394308 h⟩
      · have a0 : a ≠ 0 := fun e => h (e ▸ zero_mem _)
        exact ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left h, inv_ne_zero a0, by
          rw [← map_mul, inv_mul_cancel₀ a0, map_one]; exact one_mem _⟩
    · exact ⟨1, one_mem _, one_ne_zero, by simpa using w551681 hx⟩
  | zero => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | one => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, a0, hx⟩ := hx
    obtain ⟨b, hb, w277002, hy⟩ := hy
    refine ⟨a * b, mul_mem ha hb, mul_ne_zero a0 w277002, ?_⟩
    convert add_mem (mul_mem (w394308 (R := W.toSubring) hb) hx) (mul_mem (w394308 ha) hy) using 1
    rw [map_mul]; ring
  | neg x _ hx =>
    obtain ⟨a, ha, a0, hx⟩ := hx
    exact ⟨a, ha, a0, by rw [mul_neg]; exact neg_mem hx⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, a0, hx⟩ := hx
    obtain ⟨b, hb, w277002, hy⟩ := hy
    refine ⟨a * b, mul_mem ha hb, mul_ne_zero a0 w277002, ?_⟩
    convert mul_mem hx hy using 1
    rw [map_mul]; ring

theorem w404061 {ι : Type} (C : Subring L) (s : Finset ι) (β h : ι → L) (hβ : ∀ i, β i ∈ C)
    (hh : ∀ i ∈ s, h i ∈ C) (e : ∑ i ∈ s, β i * h i = 1) {y : L} (hy : ∀ i ∈ s, ∃ n : ℕ, h i ^ n * y ∈ C) : y ∈ C := by
  let I : Ideal C :=
    { carrier := {r | r * y ∈ C}
      add_mem' := fun {a b} ha hb => by
        have := add_mem (show _ ∈ C from ha) (show _ ∈ C from hb)
        rwa [← add_mul] at this
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        have := mul_mem c.2 (show _ ∈ C from hx)
        rwa [← mul_assoc] at this }
  have e' : ∑ i : s, (⟨β i, hβ i⟩ : C) * ⟨h i, hh i i.2⟩ = 1 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_coe_sort s]
    rfl
  have : (1 : C) ∈ I.radical := e' ▸ sum_mem fun i _ => Ideal.mul_mem_left _ _ (hy i i.2)
  obtain ⟨n, hn⟩ := this
  have : ((1 ^ n : C) : L) * y ∈ C := hn
  simpa using this

end w439130.v240138.w192637
