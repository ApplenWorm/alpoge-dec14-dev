import P.M93033
import P.M71337
import P.M40647

noncomputable section

namespace w439130.w893729.w122520

open CategoryTheory w285463 AlgebraicGeometry Polynomial IntermediateField v287062 IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def w615533 (O : ValuationSubring F) (x : K) (n : ℕ) : Prop := ∃ δ : Derivation O (v911682 O x) (v911682 O x),
  δ ≠ 0 ∧ w251316 δ ∧ w300133 δ ∧ ∀ q : PrimeSpectrum (v911682 O x), (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
    ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

theorem w835200 {x : K} {a : O[X]} (h : w627415 O x a) (hc : IsCoprime a a.derivative) (n : ℕ) :
    w615533 O x n := by
  obtain ⟨δ, h0, hD, hN, hk⟩ := h.w107538
  refine ⟨δ, h0, hD, hN, fun q hq => ?_⟩
  obtain ⟨E⟩ := hk q.asIdeal.ResidueField
  obtain ⟨c, c1, c2⟩ := E ⟨IsScalarTower.toAlgHom O _ _, fun b => Ideal.algebraMap_residueField_eq_zero.mpr (hq b)⟩
  obtain ⟨u, v, huv⟩ := hc
  simpa [c1, c2] using congrArg (aeval c) huv

open w446475 in
theorem w061679 (w513829 : v861911.w062785) (hR : w726295) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : w341705 x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (hX : .X ∈ Ideal.span {a, a.derivative}) (a0 : a.coeff 0 ≠ 0) (a1 : a.coeff 0 ∈ maximalIdeal O ^ n)
    (a2 : a.coeff 1 = 0) : w615533 O x n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := w513829 O (v911682 O x) 1 (w063158 hrep hx hy hy2)
  have hs := v735193 (a := a) hrep hδ h2
  have w223984 : v225910 hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (w902835 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, ?_, ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · rintro rfl
    have : Ideal.span (Set.range (0 : Derivation O (v911682 O x) (v911682 O x))) ≤ ⊥ :=
      Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; rfl)
    have h0 : y = 0 := congrArg Subtype.val (this w223984)
    exact hy (h0 ▸ zero_mem _)
  · unfold w300133
    rw [hs]
    exact v597120 hrep hx hy hy2 hU
  have le : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hq b)
  have w087246 : aeval (w902835 hrep) a ∈ q.asIdeal := w676828 hrep hy2 ▸ Ideal.pow_mem_of_mem _ (le w223984) 2 two_pos
  have w105579 : w902835 hrep ∈ q.asIdeal := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hX
    rw [← aeval_X (R := O) (w902835 hrep), ← e, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ w087246) (Ideal.mul_mem_left _ _ (le y2))
  have w358612 (p : O[X]) : aeval (w902835 hrep) p ∈ q.asIdeal ↔ p.coeff 0 ∈ q.asIdeal.comap (algebraMap O _) := by
    conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ w105579)
  have w862949 : q.asIdeal.comap (algebraMap O _) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun h => a0 (h.le ((w358612 a).mp w087246)))
  have hφ : (MvPolynomial.aeval 0 : MvPolynomial (Fin 2) O →ₐ[O] O ⧸ maximalIdeal O ^ n) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← aeval_algHom_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.zero_apply,
      Pi.zero_apply, ← coeff_zero_eq_aeval_zero', Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr a1]
    simp
  have w143137 : w530200 hrep hx hy hy2 _ hφ (v225910 hrep) = 0 := by rw [w508152 hrep, w134696, MvPolynomial.aeval_X]; rfl
  have w864767 : w530200 hrep hx hy hy2 _ hφ (w902835 hrep) = 0 := by rw [w204878 hrep, w134696, MvPolynomial.aeval_X]; rfl
  generalize w530200 hrep hx hy hy2 _ hφ = φ at w143137 w864767
  have w431529 (p : O[X]) : φ (aeval (w902835 hrep) p) = algebraMap O _ (p.coeff 0) := by
    rw [← aeval_algHom_apply, w864767, coeff_zero_eq_aeval_zero']
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (hs ▸ hc)
  obtain ⟨p, p', rfl⟩ := rep hrep s
  have p0 : IsUnit (p.coeff 0) := by
    by_contra h
    exact hsq (add_mem ((w358612 p).mpr (w862949.ge h)) (Ideal.mul_mem_left _ _ (le w223984)))
  have := congrArg φ e
  simp only [map_add, map_mul, w143137, w431529, coeff_derivative, zero_add, a2, map_zero, mul_zero, zero_mul, add_zero,
    AlgHom.commutes] at this
  rw [← map_mul, eq_comm, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  exact (Ideal.unit_mul_mem_iff_mem _ p0).mp this

open Classical in
theorem w481707 (hS : w838211) (hC : v861911.w199437) {x : K} {n : ℕ} (h : w615533 O x n) {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of (v911682 O x)) ⟶ 𝒳) [IsOpenImmersion j]
    (hj : j ≫ t = spec (algebraMap O _)) : ∃ θ, w290935 t j.opensRange θ ∧ ∀ z ∈ j.opensRange,
      w449557 t j.opensRange θ z (if (t.stalkMap z).hom.FormallySmooth then 1 else n) := by
  obtain ⟨δ, h0, hD, hN, h⟩ := h
  obtain ⟨θ, h1, h2⟩ := w189907 hC t j δ hj h0 hD hN
  refine ⟨θ, h1, ?_⟩
  rintro _ ⟨q : PrimeSpectrum (v911682 O x), rfl⟩
  split_ifs with h3
  · exact .inl rfl
  rw [w549434.w791993 t j hj q, hS _ _ δ hD h0 q.asIdeal] at h3
  refine .inr fun a ha => ?_
  obtain ⟨s, hs, h4⟩ := h2 q a ha
  exact h q (by simpa using h3) s hs a h4

theorem v847804 (hB : w625153) (hS : w838211) (hC : v861911.w199437) [PerfectField F] {x : K} {a a' : O[X]} {n : ℕ}
    (hn : 0 < n) (hK : w199692 F K) (hx : Transcendental F x) (h1 : w627415 O x a)
    (h2 : w627415 O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : w615533 O x n)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : w285463 F, Nonempty (C.field ≃ₐ[F] K) ∧ w111095 C O (1 / n) := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.w113344 O K x hx0
  obtain ⟨G', i, hi⟩ := hB.w996662 F K O x G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.w567347 F K x G' hK hx
  have hI := w549434.v950772 O K x G
  have w031074 : IsProper G.t := (hB.w387956 O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.fin, h2.fin])
  have w418967 : GeometricallyReduced G.t := w549434.w468206 O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.red k, h2.red k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom O.subtype)) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have hM : w521055 C O 1 G.t (e.hom ≫ i) := by
    refine ⟨w031074, w418967, hpb, w549434.w961102 F K O x a a' (w680973 hC) h1 h2 G, fun k _ s => ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    exact (w549434.v655071 F K O x a a' hS h1 h2 hc G k).trans_le (H k)
  refine ⟨C, ⟨eK⟩, 1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
    fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
  · have := G.w745998
    have := G.w666647
    rcases (G.cover.ge (Set.mem_univ y)) with hy | hy
    · obtain ⟨θ, hθ⟩ := w481707 hS hC h3 G.t G.a G.w375495
      exact ⟨_, θ, hy, hθ⟩
    · obtain ⟨θ, hθ⟩ := w481707 hS hC (w835200 h2 hc n) G.t G.b G.w771102
      exact ⟨_, θ, hy, hθ⟩
  · have h4 : (T.card : ℝ) ≤ 1 := by
      have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
        le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
      rw [Set.encard_coe_eq_coe_finsetCard] at this
      exact_mod_cast this
    dsimp only
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) h4

end w439130.w893729.w122520
