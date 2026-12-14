module
public import P.M01925

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F] {i : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}

private def w063899 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ i (fun c => w304546 M τ z c) P

private theorem w428754 (P : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    w029429 i τ (Equiv.refl _) (fun _ => 1) P z = w063899 i τ P z := by
  simp [w029429, w063899]

private theorem w414151 {P : MvPolynomial (w935068 g M) L}
    (hP : P ∈ w798904 L i τ M) (z : Fin g → ℂ) : w063899 i τ P z = 0 := by
  have key : ∀ Q : MvPolynomial (w935068 g M) L,
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => w304546 M τ z c) Q) z = w063899 i τ Q z := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [w063899]
    | add p q hp hq => simp_all [w063899]
    | mul_X p c hp => simp_all [w063899]
  rw [w798904, RingHom.mem_ker] at hP
  rw [← key, hP]
  rfl

private theorem w460183 (w115381 : w590119) (hτ : w137641 τ)
    (hρ : w099430 L i τ M F ρ) {Q : MvPolynomial (w935068 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, w063899 i τ Q z ≠ 0 := by
  have hQ' : Q ∉ w798904 L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact hQ
  exact w115381 g M τ hτ L i Q hQ'

private theorem w656967 (w115381 : w590119) (hτ : w137641 τ)
    (hρ : w099430 L i τ M F ρ) {P Q : MvPolynomial (w935068 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      w063899 i τ P z / w063899 i τ Q z := by
  have hex : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  have w799057 : ∀ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      w063899 i τ hex.choose.1 z / w063899 i τ hex.choose.2 z := by
    intro z
    rw [w692027]
    split_ifs
    rw [w428754, w428754]
  obtain ⟨hQ', hx⟩ := hex.choose_spec
  have hrel : hex.choose.1 * Q - P * hex.choose.2 ∈ w798904 L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    rw [div_eq_div_iff hQ hQ'] at hx
    exact hx.symm
  filter_upwards [w460183 w115381 hτ hρ hQ,
    w460183 w115381 hτ hρ hQ'] with z hz hz'
  have h0 := w414151 hrel z
  rw [w799057, div_eq_div_iff hz' hz]
  simp only [w063899, eval₂_sub, eval₂_mul] at h0 ⊢
  linear_combination h0

private theorem w326092 (hM : 0 < M) {x : F} (hx : x ∈ w508860 hM ρ) :
    ∃ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨X c, _, h0, rfl⟩
  | algebraMap a => exact ⟨C a, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    refine ⟨P * S + R * Q, Q * S, by simp [hQ, hS], ?_⟩
    rw [div_add_div _ _ hQ hS]
    simp only [map_add, map_mul]
    ring
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    exact ⟨P * R, Q * S, by simp [hQ, hS], by rw [div_mul_div_comm]; simp⟩

private theorem w904391 (w115381 : w590119) (hτ : w137641 τ)
    (hρ : w099430 L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (x * y) z =
      w692027 i τ (Equiv.refl _) (fun _ => 1) ρ x z *
        w692027 i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have w403273 : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q * (ρ R / ρ S) = ρ (P * R) / ρ (Q * S) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  filter_upwards [w656967 (P := P) w115381 hτ hρ hQ, w656967 (P := R) w115381 hτ hρ hS,
    w656967 (P := P * R) w115381 hτ hρ w403273] with z h1 h2 h3
  rw [e, h1, h2, h3]
  simp only [w063899, eval₂_mul]
  rw [div_mul_div_comm]

private theorem w291068 (w115381 : w590119) (hτ : w137641 τ)
    (hρ : w099430 L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (x + y) z =
      w692027 i τ (Equiv.refl _) (fun _ => 1) ρ x z +
        w692027 i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have w403273 : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q + ρ R / ρ S = ρ (P * S + R * Q) / ρ (Q * S) := by
    rw [div_add_div _ _ hQ hS]; simp only [map_add, map_mul]; ring
  filter_upwards [w656967 (P := P) w115381 hτ hρ hQ, w656967 (P := R) w115381 hτ hρ hS,
    w656967 (P := P * S + R * Q) w115381 hτ hρ w403273, w460183 w115381 hτ hρ hQ,
    w460183 w115381 hτ hρ hS] with z h1 h2 h3 hq hs
  rw [e, h1, h2, h3, div_add_div _ _ hq hs]
  simp only [w063899, eval₂_mul, eval₂_add]
  ring

private theorem w246402 (w115381 : w590119) (hτ : w137641 τ)
    (hρ : w099430 L i τ M F ρ) (a : L) :
    ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (algebraMap L F a) z = i a := by
  have h : algebraMap L F a = ρ (C a) / ρ 1 := by simp
  filter_upwards [w656967 (P := C a) (Q := 1) w115381 hτ hρ (by simp)] with z hz
  rw [h, hz]
  simp [w063899]

private theorem w661673 (hAn : w944295) (hτ : w137641 τ)
    (P : MvPolynomial (w935068 g M) L) :
    AnalyticOnNhd ℂ (w063899 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : w063899 i τ (C a : MvPolynomial (w935068 g M) L) = fun _ => i a := by
      funext z; simp [w063899]
    rw [e]; exact analyticOnNhd_const
  | add p q hp hq =>
    have e : w063899 i τ (p + q) = fun z => w063899 i τ p z +
        w063899 i τ q z := by
      funext z; simp [w063899]
    rw [e]; exact hp.add hq
  | mul_X p c hp =>
    have e : w063899 i τ (p * X c) = fun z => w063899 i τ p z *
        w304546 M τ z c := by
      funext z; simp [w063899]
    rw [e]; exact hp.mul (hAn g M τ hτ c)

private theorem w234243 {f h : (Fin g → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hh : AnalyticOnNhd ℂ h Set.univ)
    (hfh : ∀ z, f z * h z = 0) (z₀ : Fin g → ℂ) (hz₀ : f z₀ ≠ 0) : ∀ z, h z = 0 := by
  have w000881 : h =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(hf z₀ (Set.mem_univ _)).continuousAt.eventually_ne hz₀] with z hz
    exact (mul_eq_zero.1 (hfh z)).resolve_left hz
  intro z
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z₀)
    w000881 (Set.mem_univ z)

private theorem w972260 {ι : Type} (S : Finset ι)
    (u : ι → (Fin g → ℂ) → ℂ) (hu : ∀ r, AnalyticOnNhd ℂ (u r) Set.univ)
    (h : ∀ z, ∏ r ∈ S, u r z = 0) : ∃ r ∈ S, ∀ z, u r z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd (h 0) (by simp)
  | @insert a s ha ih =>
    by_cases h0 : ∀ z, u a z = 0
    · exact ⟨a, Finset.mem_insert_self a s, h0⟩
    push Not at h0
    obtain ⟨z₀, hz₀⟩ := h0
    have w728137 : AnalyticOnNhd ℂ (fun z => ∏ r ∈ s, u r z) Set.univ := by
      have := Finset.analyticOnNhd_prod (𝕜 := ℂ) s (fun r _ => hu r)
      convert this using 1
      funext z
      simp [Finset.prod_apply]
    obtain ⟨r, hr, hr0⟩ := ih (w234243 (hu a) w728137
      (fun z => by rw [← Finset.prod_insert (f := fun r => u r z) ha]; exact h z) z₀ hz₀)
    exact ⟨r, Finset.mem_insert_of_mem hr, hr0⟩

private theorem w600407 (hAn : w944295) (w115381 : w590119)
    (hτ : w137641 τ) (hρ : w099430 L i τ M F ρ) {x : F}
    (hx : ∃ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (halg : IsAlgebraic L x) :
    ∃ r : ℂ, ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ x z = r := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨p, hp0, hpx⟩ := halg
  set d := p.natDegree
  set R : MvPolynomial (w935068 g M) L :=
    ∑ n ∈ Finset.range (d + 1), C (p.coeff n) * P ^ n * Q ^ (d - n) with hR
  have w332497 : ρ R = 0 := by
    have key : ρ R = ρ Q ^ d * Polynomial.aeval (ρ P / ρ Q) p := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, hR, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.algHom_C, Algebra.smul_def, div_pow,
        ← pow_mul_pow_sub (ρ Q) hn']
      field_simp
    rw [key, hpx, mul_zero]
  have hmem : R ∈ w798904 L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact w332497
  have w264725 : ∀ z, ∑ n ∈ Finset.range (d + 1), i (p.coeff n) * w063899 i τ P z ^ n *
      w063899 i τ Q z ^ (d - n) = 0 := by
    intro z
    have h0 := w414151 hmem z
    simpa [hR, w063899, MvPolynomial.eval₂_sum] using h0
  have hp' : p.map i ≠ 0 := Polynomial.map_ne_zero hp0
  have w432456 : ∀ z, w063899 i τ Q z ≠ 0 →
      (p.map i).eval (w063899 i τ P z / w063899 i τ Q z) = 0 := by
    intro z hz
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective i.injective]
    have e : ∑ n ∈ Finset.range (d + 1), (p.map i).coeff n *
        (w063899 i τ P z / w063899 i τ Q z) ^ n =
        (w063899 i τ Q z ^ d)⁻¹ * ∑ n ∈ Finset.range (d + 1), i (p.coeff n) *
          w063899 i τ P z ^ n * w063899 i τ Q z ^ (d - n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [Polynomial.coeff_map, div_pow, ← pow_mul_pow_sub (w063899 i τ Q z) hn']
      field_simp
    rw [e, w264725 z, mul_zero]
  have hPa := w661673 (i := i) hAn hτ P
  have hQa := w661673 (i := i) hAn hτ Q
  have hPc : Continuous (w063899 i τ P) := continuousOn_univ.1 hPa.continuousOn
  have w894379 : Continuous (w063899 i τ Q) := continuousOn_univ.1 hQa.continuousOn
  set S := (p.map i).roots.toFinset
  have hG : ∀ z, ∏ r ∈ S, (w063899 i τ P z - r * w063899 i τ Q z) = 0 := by
    have hcont : Continuous fun z =>
        ∏ r ∈ S, (w063899 i τ P z - r * w063899 i τ Q z) :=
      continuous_finsetProd _ fun r _ => hPc.sub (continuous_const.mul w894379)
    have hae : (fun z => ∏ r ∈ S, (w063899 i τ P z - r * w063899 i τ Q z))
        =ᵐ[volume] fun _ => 0 := by
      filter_upwards [w460183 w115381 hτ hρ hQ] with z hz
      apply Finset.prod_eq_zero (i := w063899 i τ P z / w063899 i τ Q z)
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp']
        exact w432456 z hz
      · rw [div_mul_cancel₀ _ hz, sub_self]
    intro z
    exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume) hcont continuous_const).1 hae) z
  obtain ⟨r, -, hr⟩ := w972260 S
    (fun r z => w063899 i τ P z - r * w063899 i τ Q z)
    (fun r => hPa.sub (analyticOnNhd_const.mul hQa)) hG
  refine ⟨r, ?_⟩
  filter_upwards [w656967 (P := P) w115381 hτ hρ hQ,
    w460183 w115381 hτ hρ hQ] with z h1 hz
  rw [h1, div_eq_iff hz]
  linear_combination hr z

private theorem w316698 (hAn : w944295) (w115381 : w590119)
    (hτ : w137641 τ) (hρ : w099430 L i τ M F ρ) (hM : 0 < M) :
    ∃ ψ : algebraicClosure L (w508860 hM ρ) →+* ℂ,
      (∀ x : algebraicClosure L (w508860 hM ρ), ∀ᵐ z,
        w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
          (((x : w508860 hM ρ)) : F) z = ψ x) ∧
      ∀ a : L, ψ (algebraMap L _ a) = i a := by
  have hrep : ∀ x : w508860 hM ρ, ∃ P Q : MvPolynomial (w935068 g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => w326092 hM x.2
  have hconst : ∀ x : algebraicClosure L (w508860 hM ρ), ∃ r : ℂ, ∀ᵐ z,
      w692027 i τ (Equiv.refl _) (fun _ => 1) ρ (((x : w508860 hM ρ)) : F) z =
        r := by
    intro x
    have h1 : IsAlgebraic L (x : w508860 hM ρ) := mem_algebraicClosure_iff.1 x.2
    have h2 : IsAlgebraic L ((x : w508860 hM ρ) : F) :=
      IntermediateField.isAlgebraic_iff.1 h1
    exact w600407 hAn w115381 hτ hρ (hrep x) h2
  choose w717434 w167712 using hconst
  have w713276 : (ae (volume : Measure (Fin g → ℂ))).NeBot :=
    ae_neBot.2 (NeZero.ne _)
  have eqc : ∀ r s : ℂ, (∀ᵐ _z : Fin g → ℂ, r = s) → r = s := fun r s h => h.exists.choose_spec
  refine ⟨{ toFun := w717434, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    w167712, ?_⟩
  · apply eqc
    filter_upwards [w167712 1, w246402 w115381 hτ hρ (1 : L)] with z h1 h2
    rw [← h1, show (((1 : algebraicClosure L (w508860 hM ρ)) :
      w508860 hM ρ) : F) = algebraMap L F 1 by simp, h2, map_one]
  · intro x y
    show w717434 (x * y) = w717434 x * w717434 y
    apply eqc
    filter_upwards [w167712 (x * y), w167712 x, w167712 y, w904391 w115381 hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · show w717434 0 = 0
    apply eqc
    filter_upwards [w167712 0, w246402 w115381 hτ hρ (0 : L)] with z h1 h2
    rw [← h1, show (((0 : algebraicClosure L (w508860 hM ρ)) :
      w508860 hM ρ) : F) = algebraMap L F 0 by simp, h2, map_zero]
  · intro x y
    show w717434 (x + y) = w717434 x + w717434 y
    apply eqc
    filter_upwards [w167712 (x + y), w167712 x, w167712 y, w291068 w115381 hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · intro a
    show w717434 (algebraMap L _ a) = i a
    apply eqc
    filter_upwards [w167712 (algebraMap L _ a), w246402 w115381 hτ hρ a] with z h1 h2
    rw [← h1, ← h2]
    rfl

private theorem w839068 {C A : Type} [Field C] [CommRing A] [Algebra C A]
    [Algebra.FiniteType C A] (m : Ideal A) [m.IsMaximal] (ψ : C →+* ℂ) :
    ∃ φ : A →+* ℂ, (∀ x, φ (algebraMap C A x) = ψ x) ∧ ∀ k ∈ m, φ k = 0 := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType C (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C m)
      (Ideal.Quotient.mkₐ_surjective C m)
  have : Module.Finite C (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  let _ : Algebra C ℂ := ψ.toAlgebra
  let lift : (A ⧸ m) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨lift.toRingHom.comp (Ideal.Quotient.mk m), fun x => ?_, fun k hk => ?_⟩
  · show lift (Ideal.Quotient.mk m (algebraMap C A x)) = ψ x
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact lift.commutes x
  · show lift (Ideal.Quotient.mk m k) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hk, map_zero]

private theorem w698460 (hAn : w944295) (w115381 : w590119)
    (hτ : w137641 τ) (hρ : w099430 L i τ M F ρ) (hM : 0 < M) (b : w935068 g M)
    (m : Ideal (w837537 hM ρ b)) [m.IsMaximal] :
    ∃ φ : w837537 hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (w837537 hM ρ b) a) = i a) ∧
      (∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
        ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
          (((k : w508860 hM ρ)) : F) z = φ k) ∧
      ∀ k ∈ m, φ k = 0 := by
  classical
  obtain ⟨ψ, hψ, w226897⟩ := w316698 hAn w115381 hτ hρ hM
  have hCA : ∀ x : algebraicClosure L (w508860 hM ρ),
      (x : w508860 hM ρ) ∈ w837537 hM ρ b := fun x =>
    Algebra.subset_adjoin (Set.mem_union_left _ (mem_algebraicClosure_iff.1 x.2))
  let ι : algebraicClosure L (w508860 hM ρ) →+* w837537 hM ρ b :=
    { toFun := fun x => ⟨x, hCA x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra (algebraicClosure L (w508860 hM ρ)) (w837537 hM ρ b) :=
    ι.toAlgebra
  have : Algebra.FiniteType (algebraicClosure L (w508860 hM ρ))
      (w837537 hM ρ b) := by
    refine ⟨⟨Finset.univ.image fun c =>
      (⟨_, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ : w837537 hM ρ b), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨c, rfl⟩
      · change algebraMap (algebraicClosure L (w508860 hM ρ)) _
          ⟨x, mem_algebraicClosure_iff.2 hx⟩ ∈ _
        exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩))
    | algebraMap a =>
      change algebraMap (algebraicClosure L (w508860 hM ρ)) _
        ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap a)⟩ ∈ _
      exact Subalgebra.algebraMap_mem _ _
    | add x y hx hy ihx ihy =>
      change (⟨x, hx⟩ + ⟨y, hy⟩ : w837537 hM ρ b) ∈ _
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      change (⟨x, hx⟩ * ⟨y, hy⟩ : w837537 hM ρ b) ∈ _
      exact mul_mem ihx ihy
  obtain ⟨φ, w028548, w584886⟩ := w839068 m ψ
  refine ⟨φ, fun a => (w028548 _).trans (w226897 a), fun k hk => ?_, w584886⟩
  filter_upwards [hψ ⟨(k : w508860 hM ρ), mem_algebraicClosure_iff.2 hk⟩] with z hz
  rw [hz]
  exact (w028548 _).symm

private theorem w159829 (hAn : w944295) (w115381 : w590119)
    (hτ : w137641 τ) (hρ : w099430 L i τ M F ρ) (hM : 0 < M) {b : w935068 g M}
    (φ : w837537 hM ρ b →+* ℂ)
    (w139710 : ∀ k : w837537 hM ρ b, IsAlgebraic L (k : w508860 hM ρ) →
      ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : w508860 hM ρ)) : F) z = φ k)
    {z₀ : Fin g → ℂ} (hz₀ : w304546 M τ z₀ b ≠ 0)
    (w836293 : ∀ c, φ ⟨w944897 hM ρ c / w944897 hM ρ b,
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
        w304546 M τ z₀ c / w304546 M τ z₀ b)
    (k : w837537 hM ρ b) :
    ∃ G : (Fin g → ℂ) → ℂ, ContinuousOn G {z | w304546 M τ z b ≠ 0} ∧ G z₀ = φ k ∧
      ∀ᵐ z, w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : w508860 hM ρ)) : F) z = G z := by
  have hrep : ∀ x : w508860 hM ρ, ∃ P Q : MvPolynomial (w935068 g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => w326092 hM x.2
  have hθ : ∀ c, Continuous fun z => w304546 M τ z c := fun c =>
    continuousOn_univ.1 (hAn g M τ hτ c).continuousOn
  have hb : w944897 hM ρ b ≠ 0 := by
    intro h0
    have e : (⟨w944897 hM ρ b / w944897 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : w837537 hM ρ b) = 0 :=
      Subtype.ext (by simp [h0])
    have := w836293 b
    rw [e, map_zero, div_self hz₀] at this
    exact zero_ne_one this
  have hbF : ρ (X b) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ≠ 0 := by
    intro h0
    apply hb
    exact Subtype.ext h0
  obtain ⟨w755456, w966046⟩ := div_ne_zero_iff.1 hbF
  obtain ⟨x, hx⟩ := k
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, rfl⟩
    · exact ⟨fun _ => φ ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩,
        continuousOn_const, rfl, w139710 ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩ hx⟩
    · refine ⟨fun z => w304546 M τ z c / w304546 M τ z b,
        (hθ c).continuousOn.div (hθ b).continuousOn fun z hz => hz, (w836293 c).symm, ?_⟩
      have e : (((w944897 hM ρ c / w944897 hM ρ b : w508860 hM ρ)) :
          F) = ρ (X c) / ρ (X b) := by
        rw [IntermediateField.coe_div]
        exact div_div_div_cancel_right₀ w966046 _ _
      filter_upwards [w656967 (P := X c) w115381 hτ hρ w755456] with z hz
      rw [e, hz]
      simp [w063899]
  | algebraMap a =>
    exact ⟨fun _ => φ ⟨_, Subalgebra.algebraMap_mem _ a⟩, continuousOn_const, rfl,
      w139710 _ (isAlgebraic_algebraMap a)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z + G₂ z, hc₁.add hc₂, ?_, ?_⟩
    · show G₁ z₀ + G₂ z₀ = φ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, w291068 w115381 hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl
  | mul x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z * G₂ z, hc₁.mul hc₂, ?_, ?_⟩
    · show G₁ z₀ * G₂ z₀ = φ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, w904391 w115381 hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl

private theorem w884475 (hAn : w944295) (hτ : w137641 τ)
    (b : w935068 g M) (I : Fin g → w935068 g M) :
    ContinuousOn (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b) z
        (Pi.single k 1)).det) {z | w304546 M τ z b ≠ 0} := by
  have w502249 : ∀ j, AnalyticOnNhd ℂ
      (fun z => w304546 M τ z (I j) / w304546 M τ z b)
      {z | w304546 M τ z b ≠ 0} := fun j =>
    ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
      ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun z hz => hz
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.matrix_det (continuous_matrix fun j k => ?_)
  exact continuousOn_iff_continuous_domRestrict.1
    (((w502249 j).fderiv.continuousOn).clm_apply continuousOn_const)

theorem w000078 : w352135 := by
  intro hAn w115381 w016013 w228464 w758730 g
  obtain ⟨M₁, hM₁, w150825⟩ := w016013 g
  obtain ⟨M₂, hM₂, w961109⟩ := w228464 g
  obtain ⟨M₃, w188905, w333747⟩ := w758730 g
  refine ⟨M₁ * M₂ * M₃, by positivity, ?_⟩
  intro M hM w157548 τ hτ L _ _ i y hy F _ _ ρ hρ m hm b
  have d₁ : M₁ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_right M₁ M₂) M₃).trans w157548
  have d₂ : M₂ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_left M₂ M₁) M₃).trans w157548
  have d₃ : M₃ ∣ M := (dvd_mul_left M₃ _).trans w157548
  obtain ⟨c, hc0, w531709⟩ := w333747 M hM d₃ τ hτ L i y hy F ρ hρ m hm
  choose w353905 w817069 w607588 w635618 using w531709 b
  let w990159 : (Fin g → w935068 g M) → w837537 hM ρ b := fun I => ⟨w353905 I, w817069 I⟩
  have hunit : Ideal.span (Set.range w990159) = ⊤ := by
    by_contra w713276
    obtain ⟨m', hm', hle⟩ := Ideal.exists_le_maximal _ w713276
    obtain ⟨φ, w330347, w139710, w584886⟩ := w698460 hAn w115381 hτ hρ hM b m'
    obtain ⟨z₀, hz₀, w836293⟩ := w961109 M hM d₂ τ hτ L i y hy F ρ hρ b φ w330347 w139710
    obtain ⟨I, w557112⟩ := w150825 M hM d₁ τ hτ b z₀ hz₀
    obtain ⟨G, w568790, w137131, w073696⟩ :=
      w159829 hAn w115381 hτ hρ hM φ w139710 hz₀ w836293 (w990159 I)
    have hU : IsOpen {z | w304546 M τ z b ≠ 0} :=
      isOpen_ne_fun (continuousOn_univ.1 (hAn g M τ hτ b).continuousOn) continuous_const
    have hae : (fun z => c * G z) =ᵐ[volume.restrict {z | w304546 M τ z b ≠ 0}]
        fun z => (Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun z => w304546 M τ z (I j) / w304546 M τ z b) z
            (Pi.single k 1)).det := by
      refine ae_restrict_of_ae ?_
      filter_upwards [w073696, w635618 I] with z h₁ h₂
      rw [← h₁]
      exact h₂
    have w344235 : ContinuousOn (fun z => c * G z) {z | w304546 M τ z b ≠ 0} :=
      continuousOn_const.mul w568790
    have heq : c * G z₀ = _ := Measure.eqOn_open_of_ae_eq hae hU w344235
      (w884475 hAn hτ b I) hz₀
    have w579418 : φ (w990159 I) = 0 := w584886 _ (hle (Ideal.subset_span ⟨I, rfl⟩))
    rw [w137131, w579418, mul_zero] at heq
    exact w557112 heq.symm
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hunit
  obtain ⟨a, ha⟩ := hunit
  let e := Fintype.equivFin (Fin g → w935068 g M)
  refine ⟨Fintype.card (Fin g → w935068 g M), fun k => (a (e.symm k) : _),
    fun k => w353905 (e.symm k), fun k => e.symm k, fun k => ⟨(a (e.symm k)).2, w817069 _, w607588 _⟩, ?_⟩
  have h1 := congrArg (fun x : w837537 hM ρ b => (x : w508860 hM ρ)) ha
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, OneMemClass.coe_one] at h1
  rw [← h1]
  exact Equiv.sum_comp e.symm (fun I => (a I : w508860 hM ρ) * w353905 I)

end w439130.w611278
