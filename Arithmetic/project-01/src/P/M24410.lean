import P.M79517
import P.M51295

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

theorem w859289 (Y : v827334 k K) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ φ : Y.w667821 b →ₐ[k] ℂ, ∀ (P : MvPolynomial (Fin (Y.M + 1)) k) (w : Y.w667821 b),
      (w : K) = aeval (fun i => Y.x i / Y.x b) P → φ w = aeval (fun i => y i / y b) P := by
  let π : MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.w667821 b :=
    aeval fun i => ⟨Y.x i / Y.x b, w834210 Y b i⟩
  have w285844 : ∀ p, ((π p : Y.w667821 b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro p
    change (Y.w667821 b).val (π p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : Function.Surjective π := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((w285844 p).trans hp)⟩
  set z : Fin (Y.M + 1) → ℂ := fun i => y i / y b with hz
  have hzy : z = (y b)⁻¹ • y := by
    funext i
    simp [z, div_eq_inv_mul]
  have hle : RingHom.ker π ≤ RingHom.ker (aeval (R := k) z) := by
    have h1 : RingHom.ker π = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← w285844]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, w554757.w665100 _ _ (Y.x_ne b), Ideal.span_le]
    rintro G hG
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hG with rfl | ⟨⟨e, hG⟩, hx0⟩
    · simp [z, div_self hb]
    · rw [hzy, w554757.w465852 hG, hy G e hG hx0, mul_zero]
  let χ : Y.w667821 b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  have hχ : ∀ p, χ (π p) = aeval z p := by
    intro p
    have : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p) = Ideal.Quotient.mk _ p := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change Ideal.Quotient.liftₐ _ (aeval z) hle
      ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p)) = _
    rw [this]
    rfl
  refine ⟨χ, fun P w hw => ?_⟩
  have : w = π P := Subtype.ext (hw.trans (w285844 P).symm)
  rw [this, hχ]

theorem w808958 (Y : v827334 k K) {y : Fin (Y.M + 1) → ℂ} {b : Fin (Y.M + 1)}
    (hb : y b ≠ 0) {φ : Y.w667821 b →ₐ[k] ℂ}
    (hφ : ∀ (P : MvPolynomial (Fin (Y.M + 1)) k) (w : Y.w667821 b),
      (w : K) = aeval (fun i => Y.x i / Y.x b) P → φ w = aeval (fun i => y i / y b) P)
    {F : MvPolynomial (Fin (Y.M + 1)) k} {e : ℕ} (hF : F.IsHomogeneous e) (w : Y.w667821 b)
    (hw : (w : K) = aeval Y.x F / Y.x b ^ e) : aeval y F = y b ^ e * φ w := by
  have w157548 : ∀ {L : Type} [Field L] [Algebra k L] (v : Fin (Y.M + 1) → L),
      aeval (fun i => v i / v b) F = (v b)⁻¹ ^ e * aeval v F := by
    intro L _ _ v
    have : (fun i => v i / v b) = (v b)⁻¹ • v := by
      funext i
      simp [div_eq_inv_mul]
    rw [this, w554757.w465852 hF]
  have hw' : (w : K) = aeval (fun i => Y.x i / Y.x b) F := by
    rw [hw, w157548, inv_pow, div_eq_inv_mul]
  rw [hφ F w hw', w157548, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]

theorem w933586 (Y : v827334 k K) {b : Fin (Y.M + 1)} (φ : Y.w667821 b →ₐ[k] ℂ)
    (q : PrimeSpectrum (Y.w667821 b)) (hq : RingHom.ker φ ≤ q.asIdeal) :
    ∃ ψ : w852357 Y b q →+* ℂ, ∀ w : Y.w667821 b,
      ψ ⟨w, w175805 Y b q w.2⟩ = φ w := by
  classical
  have w713276 : ∀ s : Y.w667821 b, s ∉ q.asIdeal → φ s ≠ 0 := fun s hs h0 =>
    hs (hq ((RingHom.mem_ker).2 h0))
  have key : ∀ (v : K) (s s' a a' : Y.w667821 b), s ∉ q.asIdeal → s' ∉ q.asIdeal →
      (s : K) * v = a → (s' : K) * v = a' → φ a / φ s = φ a' / φ s' := by
    intro v s s' a a' hs hs' ha ha'
    have h : a * s' = a' * s := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, ← ha, ← ha']
      ring
    rw [div_eq_div_iff (w713276 s hs) (w713276 s' hs'), ← map_mul, ← map_mul, h]
  have hmem : ∀ v : w852357 Y b q, ∃ s : Y.w667821 b, s ∉ q.asIdeal ∧ (s : K) * v ∈ Y.w667821 b :=
    fun v => v.2
  choose s hs ha using hmem
  have w107972 : ∀ (v : w852357 Y b q) (t c : Y.w667821 b), t ∉ q.asIdeal → (t : K) * v = c →
      φ ⟨_, ha v⟩ / φ (s v) = φ c / φ t := fun v t c ht hc =>
    key v (s v) t ⟨_, ha v⟩ c (hs v) ht rfl hc
  have h1 : (1 : Y.w667821 b) ∉ q.asIdeal := q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top
  refine ⟨{ toFun := fun v => φ ⟨_, ha v⟩ / φ (s v)
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, ?_⟩
  · rw [w107972 1 1 1 h1 (by simp), map_one, div_one]
  · intro v u
    have w905690 : s v * s u ∉ q.asIdeal := fun h =>
      (q.isPrime.mem_or_mem h).elim (hs v) (hs u)
    rw [w107972 (v * u) (s v * s u) (⟨_, ha v⟩ * ⟨_, ha u⟩) w905690 (by
      simp only [Subalgebra.coe_mul, Subring.coe_mul]; ring)]
    rw [map_mul, map_mul, mul_div_mul_comm]
  · rw [w107972 0 1 0 h1 (by simp), map_zero, zero_div]
  · intro v u
    have w905690 : s v * s u ∉ q.asIdeal := fun h =>
      (q.isPrime.mem_or_mem h).elim (hs v) (hs u)
    rw [w107972 (v + u) (s v * s u) (s u * ⟨_, ha v⟩ + s v * ⟨_, ha u⟩) w905690 (by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subring.coe_add]; ring)]
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (w713276 _ (hs v)) (w713276 _ (hs u))]
    ring
  · intro w
    change φ ⟨_, ha _⟩ / φ (s _) = φ w
    rw [w107972 _ 1 w h1 (by simp), map_one, div_one]

end w439130.w772194.v795747.w337283
