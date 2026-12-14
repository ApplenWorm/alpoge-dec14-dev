module
public import P.M54826
import P.M59562

public section

noncomputable section

namespace w439130.w611278.w314809

open MeasureTheory MvPolynomial w429382

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : w935068 g M ≃ w935068 g M}
  {ε : w935068 g M → ℂ}

private theorem w239710 (P : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * w304546 M τ z (σ c)) P z = w029429 s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * w304546 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem w811725 (P Q : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    w029429 s τ σ ε (P * Q) z =
      w029429 s τ σ ε P z * w029429 s τ σ ε Q z := by
  simp [w029429, MvPolynomial.eval₂_mul]

private theorem w765334 (P Q : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    w029429 s τ σ ε (P + Q) z =
      w029429 s τ σ ε P z + w029429 s τ σ ε Q z := by
  simp [w029429, MvPolynomial.eval₂_add]

private theorem w185521
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P : MvPolynomial (w935068 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    w029429 s τ σ ε P z = 0 := by
  have hP : P ∈ w669031 L s τ M σ ε := by
    rw [← w441061]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← w239710]
  exact h1

private theorem w314803 (hτ : w137641 τ)
    (P : MvPolynomial (w935068 g M) L) :
    Differentiable ℂ (w029429 s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : w029429 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [w029429]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : w029429 s τ σ ε (p + q) =
        fun z => w029429 s τ σ ε p z + w029429 s τ σ ε q z :=
      funext fun z => w765334 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : w029429 s τ σ ε (p * MvPolynomial.X c) =
        fun z => w029429 s τ σ ε p z * (ε c * w304546 M τ z (σ c)) := by
      funext z
      rw [w811725]
      simp [w029429]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (w093723 hτ.2 (σ c)))

private theorem w742571
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P Q : MvPolynomial (w935068 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    w029429 s τ σ ε P z = w029429 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := w185521 w441061 h0 z
  simp only [w029429, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

private theorem w748866 (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P : MvPolynomial (w935068 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, w029429 s τ σ ε P z ≠ 0 := by
  refine w803608 (w314803 hτ P) ?_
  by_contra w264725
  push Not at w264725
  apply h
  have hP : P ∈ w669031 L s τ M σ ε := by
    rw [w669031, RingHom.mem_ker]
    funext z
    rw [w239710]
    exact w264725 z
  rw [← w441061] at hP
  exact hP

private theorem w791377 (hM : 0 < M) (k : w508860 hM ρ) :
    ∃ P Q : MvPolynomial (w935068 g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

private theorem w147944 (hM : 0 < M) (k : w508860 hM ρ) :
    ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  obtain ⟨P, Q, hQ, hk⟩ := w791377 hM k
  exact ⟨(P, Q), hQ, hk⟩

private theorem w157272 (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε) {k : F}
    {P Q : MvPolynomial (w935068 g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᵐ z, w692027 s τ σ ε ρ k z =
        w029429 s τ σ ε P z / w029429 s τ σ ε Q z ∧
      DifferentiableAt ℂ (w692027 s τ σ ε ρ k) z := by
  have hex : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  obtain ⟨w045476, w307765, w532320, w990265⟩ : ∃ w045476 : MvPolynomial (w935068 g M) L ×
      MvPolynomial (w935068 g M) L, ρ w045476.2 ≠ 0 ∧ k = ρ w045476.1 / ρ w045476.2 ∧
      w692027 s τ σ ε ρ k = fun z =>
        w029429 s τ σ ε w045476.1 z / w029429 s τ σ ε w045476.2 z :=
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by
      funext z
      rw [w692027, dite_eq_left_of_eq_true (eq_true hex)]⟩
  have w168253 : ρ (w045476.1 * Q) = ρ (P * w045476.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff w307765 hQ).1 (w532320.symm.trans hk)
  have hP0 := w314803 (s := s) (σ := σ) (ε := ε) hτ w045476.1
  have w085620 := w314803 (s := s) (σ := σ) (ε := ε) hτ w045476.2
  filter_upwards [w748866 hτ w441061 w307765,
    w748866 hτ w441061 hQ] with z w333658 hz
  rw [w990265]
  refine ⟨?_, ?_⟩
  · have h1 := w742571 w441061 w168253 z
    rw [w811725, w811725] at h1
    rw [div_eq_div_iff w333658 hz]
    exact h1
  · simp only [div_eq_mul_inv]
    exact (hP0 z).fun_mul ((w085620 z).fun_inv w333658)

private theorem w140110 [NumberField L] {K : Type} [Field K] [Algebra L K]
    (R : Subalgebra L K) (hR : R.FG) : Countable R := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  obtain ⟨t, rfl⟩ := hR
  rw [Algebra.adjoin_eq_range]
  exact (MvPolynomial.aeval _).rangeRestrict_surjective.countable

private theorem w882790 [NumberField L] (hM : 0 < M) (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    (R : Subalgebra L (w508860 hM ρ)) (hR : R.FG) :
    ∀ᵐ z, (∀ a b : R, w692027 s τ σ ε ρ (((a * b : R) : w508860 hM ρ) : F) z =
        w692027 s τ σ ε ρ ((a : w508860 hM ρ) : F) z *
          w692027 s τ σ ε ρ ((b : w508860 hM ρ) : F) z) ∧
      (∀ a b : R, w692027 s τ σ ε ρ (((a + b : R) : w508860 hM ρ) : F) z =
        w692027 s τ σ ε ρ ((a : w508860 hM ρ) : F) z +
          w692027 s τ σ ε ρ ((b : w508860 hM ρ) : F) z) ∧
      (∀ a : L, w692027 s τ σ ε ρ
        (((algebraMap L R a : R) : w508860 hM ρ) : F) z = s a) ∧
      (∀ a : R, a ≠ 0 → w692027 s τ σ ε ρ ((a : w508860 hM ρ) : F) z ≠ 0) ∧
      (∀ a : R, DifferentiableAt ℂ
        (w692027 s τ σ ε ρ ((a : w508860 hM ρ) : F)) z) := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  have : Countable R := w140110 R hR
  choose PQ w508568 hPQ using fun a : R => w147944 hM (a : w508860 hM ρ)
  have h1 : ∀ᵐ z, ∀ a : R, (w692027 s τ σ ε ρ ((a : w508860 hM ρ) : F) z =
        w029429 s τ σ ε (PQ a).1 z / w029429 s τ σ ε (PQ a).2 z ∧
      DifferentiableAt ℂ (w692027 s τ σ ε ρ ((a : w508860 hM ρ) : F)) z) ∧
      w029429 s τ σ ε (PQ a).2 z ≠ 0 ∧
      (ρ (PQ a).1 ≠ 0 → w029429 s τ σ ε (PQ a).1 z ≠ 0) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases hP : ρ (PQ a).1 = 0
    · filter_upwards [w157272 hτ w441061 (w508568 a) (hPQ a),
        w748866 hτ w441061 (w508568 a)] with z hz hz'
      exact ⟨hz, hz', fun h => absurd hP h⟩
    · filter_upwards [w157272 hτ w441061 (w508568 a) (hPQ a),
        w748866 hτ w441061 (w508568 a),
        w748866 hτ w441061 hP] with z hz hz' w489167
      exact ⟨hz, hz', fun _ => w489167⟩
  have h2 : ∀ᵐ z, ∀ a b : R,
      w692027 s τ σ ε ρ (((a * b : R) : w508860 hM ρ) : F) z =
        w029429 s τ σ ε ((PQ a).1 * (PQ b).1) z /
          w029429 s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (w157272 hτ w441061 (P := (PQ a).1 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (w508568 a) (w508568 b)
    · rw [map_mul, map_mul, ← div_mul_div_comm, ← hPQ a, ← hPQ b]
      rfl
  have h3 : ∀ᵐ z, ∀ a b : R,
      w692027 s τ σ ε ρ (((a + b : R) : w508860 hM ρ) : F) z =
        w029429 s τ σ ε ((PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) z /
          w029429 s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (w157272 hτ w441061
      (P := (PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (w508568 a) (w508568 b)
    · rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ (w508568 a) (w508568 b), ← hPQ a,
        ← hPQ b]
      rfl
  have h4 : ∀ᵐ z, ∀ a : L, w692027 s τ σ ε ρ
      (((algebraMap L R a : R) : w508860 hM ρ) : F) z = s a := by
    refine ae_all_iff.2 fun a => ?_
    have hC : ρ (MvPolynomial.C a) = algebraMap L F a := ρ.commutes a
    refine (w157272 hτ w441061
      (k := (((algebraMap L R a : R) : w508860 hM ρ) : F)) (P := MvPolynomial.C a)
      (Q := 1) (by simp) ?_).mono
      fun z hz => ?_
    · rw [hC, map_one, div_one]
      rfl
    · rw [hz.1]
      simp [w029429]
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  refine ⟨fun a b => ?_, fun a b => ?_, h4, fun a ha => ?_, fun a => (h1 a).1.2⟩
  · rw [h2 a b, (h1 a).1.1, (h1 b).1.1, w811725, w811725,
      div_mul_div_comm]
  · rw [h3 a b, (h1 a).1.1, (h1 b).1.1, w765334, w811725,
      w811725, w811725, div_add_div _ _ (h1 a).2.1 (h1 b).2.1]
  · rw [(h1 a).1.1]
    refine div_ne_zero ((h1 a).2.2 fun h0 => ha ?_) (h1 a).2.1
    have h5 : ((a : w508860 hM ρ) : F) = 0 := by rw [hPQ a, h0, zero_div]
    apply Subtype.ext
    apply Subtype.ext
    exact h5

private theorem w974469 (hM : 0 < M) (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε) (a b : w508860 hM ρ) :
    ∀ᵐ z, w692027 s τ σ ε ρ ((a / b : w508860 hM ρ) : F) z =
      w692027 s τ σ ε ρ (a : F) z / w692027 s τ σ ε ρ (b : F) z := by
  obtain ⟨⟨w563048, w535769⟩, hQa, ha⟩ := w147944 hM a
  obtain ⟨⟨w497977, w340002⟩, hQb, hb⟩ := w147944 hM b
  dsimp only at hQa ha hQb hb
  by_cases hPb : ρ w497977 = 0
  · have w055743 : (b : F) = 0 := by rw [hb, hPb, zero_div]
    have hab : ((a / b : w508860      hM ρ) : F) = ρ 0 / ρ 1 := by
      rw [IntermediateField.coe_div,  w055743, div_zero, map_zero, zero_div]
    filter_upwards [w157272           hτ w441061 (by simp) hab,
      w157272 hτ w441061 hQb          hb] with z hz hzb
    rw [hz.1, hzb.1, w185521          w441061 hPb z]
    simp [w029429]
  · have hab : ((a / b : w508860 hM ρ) : F) = ρ (w563048 * w340002) / ρ (w535769 * w497977) := by
      rw [IntermediateField.coe_div, ha, hb, map_mul, map_mul, div_div_div_eq]
    filter_upwards [w157272 hτ w441061 (by rw [map_mul]; exact mul_ne_zero hQa hPb) hab,
      w157272 hτ w441061 hQa ha, w157272 hτ w441061 hQb hb]
      with z hz hza hzb
    rw [hz.1, hza.1, hzb.1, w811725, w811725, div_div_div_eq]

end Realize

theorem w542314 {g M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    [NumberField L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : w935068 g M ≃ w935068 g M}
    {ε : w935068 g M → ℂ} (m : w219925 L (w508860 hM ρ) g) (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    (hsep : w483532 hM ρ s τ σ ε) :
    ∫⁻ z in w997552 τ M, (‖w248793 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 ≤ m.w484065 s := by
  have := m.isFractionRing
  choose p q _ hpq using fun c' : w935068 g M =>
    IsFractionRing.div_surjective (A := m.ring) (w944897 hM ρ c')
  have w157548 : ∀ c', ∀ᵐ z, w692027 s τ σ ε ρ (ρ (X c') / ρ (X (w450659 hM))) z =
      w692027 s τ σ ε ρ ((p c' : w508860 hM ρ) : F) z /
        w692027 s τ σ ε ρ ((q c' : w508860 hM ρ) : F) z := by
    intro c'
    filter_upwards [w974469 hM hτ w441061 (p c' : w508860 hM ρ) (q c')] with z hz
    have e : ρ (X c') / ρ (X (w450659 hM)) =
        (((p c' : w508860 hM ρ) / (q c' : w508860 hM ρ) :
          w508860 hM ρ) : F) := by
      rw [← (show ((w944897 hM ρ c' : w508860 hM ρ) : F) =
        ρ (X c') / ρ (X (w450659 hM)) from rfl), ← hpq c']
      rfl
    rw [e]
    exact hz
  have w264725 := (w882790 hM hτ w441061 m.ring m.w045900).and (ae_all_iff.2 w157548)
  obtain ⟨v, w573381, w403388⟩ := w264725.exists_mem
  obtain ⟨Z, w512847, w581691⟩ := hsep
  have w404670 : volume (toMeasurable volume vᶜ ∪ toMeasurable volume Z) = 0 := by
    rw [measure_union_null_iff, measure_toMeasurable, measure_toMeasurable]
    exact ⟨mem_ae_iff.1 w573381, w512847⟩
  set w160042 := w997552 τ M \ (toMeasurable volume vᶜ ∪ toMeasurable volume Z) with w671926
  have w139276 : MeasurableSet w160042 := (w109628 hτ M).diff
    ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _))
  let x : (Fin g → ℂ) → (Fin g → ℂ) := fun z j =>
    w692027 s τ σ ε ρ ((m.coord j : w508860 hM ρ) : F) z
  let w835966 : (Fin g → ℂ) → ℂ := fun z =>
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => x w j) z (Pi.single k 1)).det
  have w662327 : Measurable w835966 := by
    have he : ∀ j k : Fin g, Measurable fun z => fderiv ℂ (fun w => x w j) z (Pi.single k 1) :=
      fun j k => measurable_fderiv_apply_const ℂ _ _
    have w557112 : w835966 = fun z => ∑ π : Equiv.Perm (Fin g), (Equiv.Perm.sign π : ℤ) •
        ∏ i, fderiv ℂ (fun w => x w (π i)) z (Pi.single i 1) := by
      funext z
      simp only [w835966, Matrix.det_apply, Matrix.of_apply, Units.smul_def]
    rw [w557112]
    refine Finset.measurable_sum _ fun π _ => ?_
    exact (Finset.measurable_prod _ fun i _ => he (π i) i).const_smul _
  set A := w160042 ∩ w835966 ⁻¹' {0}ᶜ with hA
  have w106705 : MeasurableSet A := w139276.inter (w662327 (measurableSet_singleton 0).compl)
  have w643013 : ∀ z ∈ w160042, z ∈ v := fun z hz => by
    by_contra h
    exact hz.2 (Or.inl (subset_toMeasurable _ _ h))
  have w239323 : ∀ z ∈ A, z ∈ v := fun z hz => w643013 z hz.1
  have w571516 : ∀ z ∈ A, z ∈ w997552 τ M \ Z := fun z hz =>
    ⟨hz.1.1, fun h => hz.1.2 (Or.inr (subset_toMeasurable _ _ h))⟩
  let φ : ∀ z, z ∈ A → (m.ring →+* ℂ) := fun z hz =>
    { toFun := fun a => w692027 s τ σ ε ρ ((a : w508860 hM ρ) : F) z
      map_one' := by simpa using (w403388 z (w239323 z hz)).1.2.2.1 1
      map_mul' := (w403388 z (w239323 z hz)).1.1
      map_zero' := by simpa using (w403388 z (w239323 z hz)).1.2.2.1 0
      map_add' := (w403388 z (w239323 z hz)).1.2.1 }
  let emb : ∀ X : Fin g → ℂ, {z // z ∈ A ∧ x z = X} →
      {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = X j} :=
    fun X z => ⟨φ z.1 z.2.1, RingHom.ext fun a => (w403388 _ (w239323 _ z.2.1)).1.2.2.1 a,
      fun j => congrFun z.2.2 j⟩
  have hinj : ∀ X, Function.Injective (emb X) := by
    intro X z z' h
    have hφ : φ z.1 z.2.1 = φ z'.1 z'.2.1 := congrArg Subtype.val h
    by_contra w713276
    obtain ⟨c', hc'⟩ := w581691 z.1 (w571516 _ z.2.1) z'.1 (w571516 _ z'.2.1)
      (fun e => w713276 (Subtype.ext e))
    apply hc'
    rw [(w403388 _ (w239323 _ z.2.1)).2 c', (w403388 _ (w239323 _ z'.2.1)).2 c']
    exact congrArg₂ (· / ·) (RingHom.congr_fun hφ (p c')) (RingHom.congr_fun hφ (q c'))
  have hdx : ∀ z ∈ A, ∀ j, DifferentiableAt ℂ (fun w => x w j) z := fun z hz j =>
    (w403388 _ (w239323 _ hz)).1.2.2.2.2 (m.coord j)
  have hfd : ∀ z ∈ A, HasFDerivWithinAt x ((fderiv ℂ x z).restrictScalars ℝ) A z :=
    fun z hz => ((differentiableAt_pi.2 (hdx z hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have w152692 : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det = Complex.normSq (w835966 z) := by
    intro z hz
    have w929662 : fderiv ℂ x z = ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => x w j) z :=
      fderiv_pi (hdx z hz)
    rw [w920111, w929662]
    rfl
  have w365541 : ∀ z, w248793 hM m s τ σ ε z =
      w692027 s τ σ ε ρ ((m.coeff : w508860 hM ρ) : F) z * w835966 z :=
    fun z => rfl
  have w994962 : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det ≠ 0 := by
    intro z hz h0
    rw [w152692 z hz, Complex.normSq_eq_zero] at h0
    exact hz.2 h0
  have key : ∀ f d : ℂ, ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 =
      (‖f * d‖₊ : ENNReal) ^ 2 := by
    intro f d
    rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
      ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    rfl
  calc ∫⁻ z in w997552 τ M, (‖w248793 hM m s τ σ ε z‖₊ : ENNReal) ^ 2
      = ∫⁻ z in w160042, (‖w248793 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
        (setLIntegral_congr (sdiff_null_ae_eq_self w404670)).symm
    _ = ∫⁻ z in w160042, A.indicator (fun z => (‖w248793 hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z := by
        refine setLIntegral_congr_fun w139276 fun z hz => ?_
        by_cases w338755 : z ∈ A
        · rw [Set.indicator_of_mem w338755]
        · rw [Set.indicator_of_notMem w338755]
          have h0 : w835966 z = 0 := by
            by_contra h
            exact w338755 ⟨hz, h⟩
          rw [w365541, h0, mul_zero]
          simp
    _ ≤ ∫⁻ z, A.indicator (fun z => (‖w248793 hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in A, (‖w248793 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 := lintegral_indicator w106705 _
    _ = ∫⁻ z in A, ENNReal.ofReal |((fderiv ℂ x z).restrictScalars ℝ).det| *
        (‖w692027 s τ σ ε ρ ((m.coeff : w508860 hM ρ) : F) z‖₊ : ENNReal) ^ 2 := by
        refine setLIntegral_congr_fun w106705 fun z hz => ?_
        rw [w152692 z hz, key, ← w365541]
    _ ≤ ∫⁻ X, ∑' z : {z // z ∈ A ∧ x z = X},
        (‖w692027 s τ σ ε ρ ((m.coeff : w508860 hM ρ) : F) z‖₊ : ENNReal) ^ 2 :=
      w686978 volume w106705 hfd w994962 _
    _ ≤ m.w484065 s := by
      unfold w219925.w484065
      exact lintegral_mono fun X =>
        ENNReal.tsum_comp_le_tsum_of_injective (hinj X) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

end w439130.w611278.w314809
