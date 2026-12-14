module
public import P.M52837

@[expose] public section

noncomputable section
namespace w439130.V.v801307.w962366
open NumberField Module Polynomial

variable {F : Type} [Field F] [NumberField F]

def w478021 (f : ℤ[X]) (θ : 𝓞 F) (a : ℕ) : 𝓞 F :=
  ∑ i ∈ Finset.range (f.natDegree - a), f.coeff (a + 1 + i) • θ ^ i

theorem w111853 (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : a < f.natDegree) :
    w478021 f θ a = w478021 f θ (a + 1) * θ + (f.coeff (a + 1) : 𝓞 F) := by
  unfold w478021
  have e : f.natDegree - a = (f.natDegree - (a + 1)) + 1 := by omega
  rw [e, Finset.sum_range_succ', Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show a + 1 + (i + 1) = a + 1 + 1 + i by ring, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    ring
  · simp [zsmul_eq_mul]

theorem w996643 (f : ℤ[X]) (θ : 𝓞 F) {a : ℕ} (ha : f.natDegree ≤ a) :
    w478021 f θ a = 0 := by
  simp [w478021, Nat.sub_eq_zero_of_le ha]

theorem w204273 {θ : 𝓞 F} {f : ℤ[X]} (hf : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ)) (a : ℕ) :
    (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (w478021 f θ a) := by
  have hint : IsIntegral ℚ (θ : F) := IsIntegral.of_finite ℚ _
  have w795580 : (minpolyDiv ℚ (θ : F)).natDegree + 1 = f.natDegree := by
    rw [natDegree_minpolyDiv_succ hint, hf, natDegree_map_eq_of_injective (RingHom.injective_int _)]
  have top : ∀ a, f.natDegree ≤ a →
      (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (w478021 f θ a) := by
    intro a ha
    rw [w996643 f θ ha, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have step : ∀ k a, a + k = f.natDegree →
      (minpolyDiv ℚ (θ : F)).coeff a = algebraMap (𝓞 F) F (w478021 f θ a) := by
    intro k
    induction k with
    | zero => intro a ha; exact top a (by omega)
    | succ k ih =>
      intro a ha
      rw [coeff_minpolyDiv, ih (a + 1) (by omega), w111853 f θ (by omega : a < f.natDegree), hf,
        coeff_map]
      simp only [map_add, map_mul, map_intCast, eq_intCast, RingOfIntegers.coe_eq_algebraMap]
      ring
  rcases le_or_gt f.natDegree a with ha | ha
  · exact top a ha
  · exact step (f.natDegree - a) a (by omega)

theorem w367354 {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : w942775 F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (l : μ × Fin d → ℤ)
    (h : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0) :
    ∑ i, (∑ a : Fin d, l (i, a) • w478021 f θ a) * y i = 0 ∧
      (l ≠ 0 → (fun i => ∑ a : Fin d, l (i, a) • w478021 f θ a) ≠ 0) := by
  classical
  have w350140 : 0 < d := hT.rank ▸ Module.finrank_pos
  have hind := w872479.w074824 d θ hT.indep
  have w432456 : aeval (θ : F) f = 0 := by rw [← w872479.w219833, hT.root]; rfl
  have w159613 : minpoly ℚ (θ : F) = f.map (algebraMap ℤ ℚ) :=
    w872479.v980292 d (θ : F) hind f hT.monic hT.w351132 w432456
  set pb := w872479.w933931 d (θ : F) hind hT.rank w350140 with hpb
  let b : Basis (Fin d) ℚ F := pb.basis
  have hb : ∀ a, b a = algebraMap (𝓞 F) F θ ^ (a : ℕ) :=
    w872479.w641612 d (θ : F) hind hT.rank w350140
  set δ : F := aeval (θ : F) (derivative (minpoly ℚ (θ : F))) with hδ
  have w522544 : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ (θ : F)).aeval_derivative_ne_zero (minpoly.aeval ℚ _)
  have hτ : ∀ a, δ * b.traceDual a = algebraMap (𝓞 F) F (w478021 f θ a) := by
    intro a
    have e : b.traceDual a = (minpolyDiv ℚ (θ : F)).coeff a / δ := Module.Basis.traceDual_powerBasis_eq pb a
    rw [e, w204273 w159613]
    field_simp
  have w430188 : ∀ x a, b.repr x a = Algebra.trace ℚ F (x * b.traceDual a) := by
    intro x a
    have e := Module.Basis.traceDual_repr_apply (b.traceDual) x a
    rw [Module.Basis.traceDual_traceDual] at e
    rw [e, Algebra.traceForm_apply]
  have w074095 : (Δ : F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have w734129 : ∀ (x : 𝓞 F) a, b.repr (algebraMap (𝓞 F) F x) a = (co x a : ℚ) / Δ := by
    intro x a
    have hc : (Δ : F) * algebraMap (𝓞 F) F x = ∑ a : Fin d, (co x a : F) * algebraMap (𝓞 F) F θ ^ (a : ℕ) := by
      have e := congrArg (algebraMap (𝓞 F) F) (hT.coord x)
      simpa [map_sum, zsmul_eq_mul] using e
    have e : algebraMap (𝓞 F) F x = ∑ a : Fin d, ((co x a : ℚ) / Δ) • b a := by
      simp only [hb, Rat.smul_def, Rat.cast_div, Rat.cast_intCast]
      rw [← mul_right_inj' w074095, hc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      field_simp
    rw [e, b.repr_sum_self]
  set c : μ → F := fun i => ∑ a : Fin d, (l (i, a) : ℚ) • b.traceDual a with hc
  have hz : ∑ i, c i * algebraMap (𝓞 F) F (y i) = 0 := by
    apply (traceForm_nondegenerate ℚ F).1 _
    intro x
    rw [Algebra.traceForm_apply, ← b.sum_repr x, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [mul_smul_comm, map_smul, hb]
    have key : Algebra.trace ℚ F ((∑ i, c i * algebraMap (𝓞 F) F (y i)) * algebraMap (𝓞 F) F θ ^ (j : ℕ)) =
        (∑ p : μ × Fin d, (l p : ℚ) * (co (θ ^ (j : ℕ) * y p.1) p.2 : ℚ)) / Δ := by
      rw [Finset.sum_mul, map_sum, Fintype.sum_prod_type, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_div, hc]
      simp only [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have e : (l (i, a) : ℚ) • b.traceDual a * algebraMap (𝓞 F) F (y i) * algebraMap (𝓞 F) F θ ^ (j : ℕ) =
          (l (i, a) : ℚ) • (algebraMap (𝓞 F) F (θ ^ (j : ℕ) * y i) * b.traceDual a) := by
        rw [smul_mul_assoc, smul_mul_assoc, map_mul, map_pow]
        ring_nf
      rw [e, map_smul, ← w430188, w734129, smul_eq_mul]
      ring
    have h0 : (∑ p : μ × Fin d, (l p : ℚ) * (co (θ ^ (j : ℕ) * y p.1) p.2 : ℚ)) = 0 := by
      exact_mod_cast h j
    rw [key, h0, zero_div, smul_zero]
  have hcast : ∀ i, algebraMap (𝓞 F) F (∑ a : Fin d, l (i, a) • w478021 f θ a) = δ * c i := by
    intro i
    rw [hc, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_zsmul, mul_smul_comm, hτ, Int.cast_smul_eq_zsmul]
  refine ⟨?_, ?_⟩
  · apply RingOfIntegers.coe_injective
    rw [map_sum, map_zero]
    simp only [map_mul, hcast]
    rw [← mul_zero δ, ← hz, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  · intro hl hc0
    apply hl
    funext p
    obtain ⟨i, a⟩ := p
    have hci : c i = 0 := by
      have e := congrArg (fun g => algebraMap (𝓞 F) F (g i)) hc0
      simp only [Pi.zero_apply, map_zero] at e
      rw [hcast] at e
      exact (mul_eq_zero.mp e).resolve_left w522544
    have hli := (Fintype.linearIndependent_iff.mp b.traceDual.linearIndependent) (fun a => (l (i, a) : ℚ)) hci a
    exact_mod_cast hli

end w439130.V.v801307.w962366
