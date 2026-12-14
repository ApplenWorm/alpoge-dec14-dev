module
public import P.M90199
public import P.M75684

@[expose] public section

noncomputable section
namespace w439130.w364882.w030316
open MvPolynomial

variable {K ι κ μ ν : Type} [Field K] [CharZero K] [Finite ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem w120608 (w : ι → K) (z : κ → K) (F : μ → MvPolynomial (κ ⊕ ι) ℤ)
    (h : ν → MvPolynomial ι ℤ) (N n₁ N₀ : ℕ) (hN : N ≠ 0) (hn₁ : n₁ ∣ N) (hN₀ : N₀ ∣ N)
    (hF : ∀ j, F j ∈ v064536 (Sum.elim z w))
    (w752645 : ∀ Q ∈ v064536 (Sum.elim z w), ∃ a : ℕ, n₁ ^ a • Q ∈ Ideal.span (Set.range F))
    (hh : ∀ i, h i ∈ v064536 w) (e : κ → μ → MvPolynomial (κ ⊕ ι) ℤ) (c : μ → μ → μ → MvPolynomial (κ ⊕ ι) ℤ)
    (d : μ → ν → MvPolynomial (κ ⊕ ι) ℤ)
    (w759487 : ∀ j, N₀ • F j = ∑ t, pderiv (Sum.inl t) (F j) * ∑ k, e t k * F k +
      ∑ l, ∑ k, c j l k * (F l * F k) + ∑ i, d j i * rename Sum.inr (h i)) :
    Algebra.Smooth (w116803 N w) (Algebra.adjoin (w116803 N w) (Set.range z)) := by
  classical
  set A := w116803 N w with w948971
  have w076243 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have w141814 : (N : K)⁻¹ ∈ A := Subring.subset_closure (Set.mem_insert _ _)
  have hw : ∀ i, w i ∈ A := fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  let w362677 : ι → A := fun i => ⟨w i, hw i⟩
  have w874086 : IsUnit (N : A) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(N : K)⁻¹, w141814⟩, ?_⟩
    ext
    simp [w076243]
  have hunit : ∀ m : ℕ, m ∣ N → IsUnit (m : A) := fun m hm =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast hm) w874086
  have w525461 : ∀ m : ℕ, m ∣ N → IsUnit (m : MvPolynomial κ A) := fun m hm => by
    rw [← map_natCast (C : A →+* MvPolynomial κ A)]
    exact (hunit m hm).map _
  set B := Algebra.adjoin A (Set.range z) with w332491
  let w332852 : κ → B := fun t => ⟨z t, Algebra.subset_adjoin ⟨t, rfl⟩⟩
  let f : MvPolynomial κ A →ₐ[A] B := aeval w332852
  have w100693 : ∀ Q, ((f Q : B) : K) = aeval z Q := fun Q =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (f := w332852) B.val) Q
  set I := RingHom.ker f.toRingHom with w414730
  have w703215 : ∀ Q, Q ∈ I ↔ aeval z Q = 0 := by
    intro Q
    rw [RingHom.mem_ker, ← w100693]
    exact ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩
  let w588466 : MvPolynomial ι ℤ →+* A := eval₂Hom (Int.castRingHom A) w362677
  have w397073 : ∀ P, (w588466 P : K) = aeval w P := by
    intro P
    have : A.subtype.comp w588466 = (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [w588466]
      · intro i; simp [w588466, w362677]
    exact RingHom.congr_fun this P
  let ψ : MvPolynomial (κ ⊕ ι) ℤ →+* MvPolynomial κ A :=
    eval₂Hom (C.comp (Int.castRingHom A)) (Sum.elim X fun i => C (w362677 i))
  have w727592 : ∀ s, ψ (X (Sum.inl s)) = X s := fun s => by simp [ψ]
  have w947283 : ∀ P, ψ (rename Sum.inr P) = C (w588466 P) := by
    intro P
    have : ψ.comp (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom = C.comp w588466 := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ, w588466]
      · intro i; simp [ψ, w588466]
    exact RingHom.congr_fun this P
  have w536362 : ∀ Q, aeval z (ψ Q) = aeval (Sum.elim z w) Q := by
    intro Q
    have : (aeval z : MvPolynomial κ A →ₐ[A] K).toRingHom.comp ψ =
        (aeval (Sum.elim z w) : MvPolynomial (κ ⊕ ι) ℤ →ₐ[ℤ] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ]
      · intro i
        cases i with
        | inl s => simp [ψ]
        | inr i =>
          simp [ψ, w362677]
          rfl
    exact RingHom.congr_fun this Q
  have w709626 : ∀ t Q, ψ (pderiv (Sum.inl t) Q) = pderiv t (ψ Q) := fun t Q =>
    w439130.w056416.w304396 (Int.castRingHom A) w362677 t Q
  have w555506 : ∀ i, ψ (rename Sum.inr (h i)) = 0 := by
    intro i
    rw [w947283]
    have : w588466 (h i) = 0 := Subtype.ext (by rw [w397073]; exact hh i)
    rw [this, map_zero]
  have hFI : ∀ j, ψ (F j) ∈ I := fun j => (w703215 _).mpr ((w536362 _).trans (hF j))
  have w798851 : ∀ x ∈ w116803 N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * x = aeval w P := by
    intro x hx
    change x ∈ Subring.closure _ at hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · exact ⟨1, 1, by simp [w076243]⟩
      · exact ⟨0, X i, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, (N : MvPolynomial ι ℤ) ^ l * P + (N : MvPolynomial ι ℤ) ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by simp only [map_neg, ← hP]; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      simp only [map_mul, ← hP, ← hQ]
      ring
  have hlift : ∀ Q : MvPolynomial κ A, ∃ (k : ℕ) (Q' : MvPolynomial (κ ⊕ ι) ℤ),
      (N : MvPolynomial κ A) ^ k * Q = ψ Q' := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨k, P, hP⟩ := w798851 a a.2
      refine ⟨k, rename Sum.inr P, ?_⟩
      have ha : (N : A) ^ k * a = w588466 P := Subtype.ext (by simp [w397073, ← hP])
      rw [w947283, ← ha, map_mul, map_pow, map_natCast]
    | add p q hp hq =>
      obtain ⟨k, P, hP⟩ := hp
      obtain ⟨l, Q, hQ⟩ := hq
      refine ⟨k + l, (N : MvPolynomial (κ ⊕ ι) ℤ) ^ l * P + (N : MvPolynomial (κ ⊕ ι) ℤ) ^ k * Q, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | mul_X p s hp =>
      obtain ⟨k, P, hP⟩ := hp
      refine ⟨k, P * X (Sum.inl s), ?_⟩
      rw [map_mul, ← hP, w727592, mul_assoc]
  have w525960 : I ≤ Ideal.span (Set.range fun j => ψ (F j)) := by
    intro Q hQ
    obtain ⟨k, Q', hQ'⟩ := hlift Q
    have hrel : Q' ∈ v064536 (Sum.elim z w) := by
      refine RingHom.mem_ker.mpr ?_
      rw [← w536362, ← hQ', map_mul, (w703215 Q).mp hQ, mul_zero]
    obtain ⟨a, ha⟩ := w752645 Q' hrel
    have h1 : ψ (n₁ ^ a • Q') ∈ Ideal.span (Set.range fun j => ψ (F j)) := by
      have := Ideal.mem_map_of_mem ψ ha
      rwa [Ideal.map_span, ← Set.range_comp] at this
    rw [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, ← hQ', ← mul_assoc] at h1
    have hu : IsUnit ((n₁ : MvPolynomial κ A) ^ a * (N : MvPolynomial κ A) ^ k) :=
      ((w525461 n₁ hn₁).pow a).mul ((w525461 N dvd_rfl).pow k)
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h1
  let u₀ : A := ↑(hunit N₀ hN₀).unit⁻¹
  have w407711 : u₀ * (N₀ : A) = 1 := (hunit N₀ hN₀).val_inv_mul
  let U : κ → MvPolynomial κ A := fun t => C u₀ * ∑ k, ψ (e t k) * ψ (F k)
  have hUI : ∀ t, U t ∈ I := fun t =>
    Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hFI k))
  have hsq : ∀ j, ψ (F j) - ∑ t, pderiv t (ψ (F j)) * U t ∈ I ^ 2 := by
    intro j
    have hj := congrArg ψ (w759487 j)
    simp only [nsmul_eq_mul, map_mul, map_natCast, map_add, map_sum, w555506, mul_zero,
      Finset.sum_const_zero, add_zero, w709626] at hj
    have hR : ∑ l, ∑ k, ψ (c j l k) * (ψ (F l) * ψ (F k)) ∈ I ^ 2 :=
      Ideal.sum_mem _ fun l _ => Ideal.sum_mem _ fun k _ =>
        Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul (hFI l) (hFI k))
    have h1 : ∑ t, pderiv t (ψ (F j)) * U t =
        C u₀ * ∑ t, pderiv t (ψ (F j)) * ∑ k, ψ (e t k) * ψ (F k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by simp only [U]; ring
    have h2 : C u₀ * (N₀ : MvPolynomial κ A) = 1 := by
      rw [← map_natCast (C : A →+* MvPolynomial κ A), ← map_mul, w407711, map_one]
    have h3 : ψ (F j) - ∑ t, pderiv t (ψ (F j)) * U t =
        C u₀ * ∑ l, ∑ k, ψ (c j l k) * (ψ (F l) * ψ (F k)) := by
      rw [h1]
      linear_combination (C u₀) * hj - ψ (F j) * h2
    rw [h3]
    exact Ideal.mul_mem_left _ _ hR
  have hUle : Ideal.span (Set.range U) ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hUI)
  have w236331 : Ideal.span (Set.range U) ^ 2 ≤ I ^ 2 := by
    rw [pow_two, pow_two]; exact Ideal.mul_mono hUle hUle
  have w352566 : ∀ j, aeval (fun t => X t - U t) (ψ (F j)) ∈ I ^ 2 := by
    intro j
    have := add_mem (w236331 (w439130.w056416.w332899 U (ψ (F j)))) (hsq j)
    rwa [sub_add_cancel] at this
  let s₀ : MvPolynomial κ A →ₐ[A] MvPolynomial κ A ⧸ I ^ 2 :=
    (Ideal.Quotient.mkₐ A (I ^ 2)).comp (aeval fun t => X t - U t)
  have w441061 : I ≤ RingHom.ker s₀ := by
    refine le_trans w525960 (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [s₀, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact w352566 j
  have w596599 : Function.Surjective f := by
    rintro ⟨b, hb⟩
    have hb' : b ∈ (aeval z : MvPolynomial κ A →ₐ[A] K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact hb
    obtain ⟨Q, hQ⟩ := hb'
    exact ⟨Q, Subtype.ext ((w100693 Q).trans hQ)⟩
  let eB : (MvPolynomial κ A ⧸ I) ≃ₐ[A] B :=
    (Ideal.quotientEquivAlgOfEq A (rfl : I = RingHom.ker f)).trans (Ideal.quotientKerAlgEquivOfSurjective w596599)
  let g : B →ₐ[A] MvPolynomial κ A ⧸ I ^ 2 :=
    (Ideal.Quotient.liftₐ I s₀ fun Q hQ => RingHom.mem_ker.mp (w441061 hQ)).comp (eB.symm : B →ₐ[A] MvPolynomial κ A ⧸ I)
  have hfU : ∀ t, f (X t - U t) = w332852 t := by
    intro t
    have : f (U t) = 0 := RingHom.mem_ker.mp (hUI t)
    rw [map_sub, this, sub_zero]
    simp [f]
  have hg : f.kerSquareLift.comp g = AlgHom.id A B := by
    apply AlgHom.ext
    intro b
    obtain ⟨Q, rfl⟩ := w596599 b
    have he : eB.symm (f Q) = Ideal.Quotient.mk _ Q := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    have w298011 : g (f Q) = Ideal.Quotient.mk (I ^ 2) (aeval (fun t => X t - U t) Q) := by
      change Ideal.Quotient.liftₐ I s₀ (fun Q hQ => RingHom.mem_ker.mp (w441061 hQ)) (eB.symm (f Q)) = _
      rw [he]
      rfl
    rw [AlgHom.comp_apply, w298011, AlgHom.kerSquareLift_mk, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [hfU, AlgHom.id_apply]
    rfl
  have : IsNoetherianRing A := by
    let φ : MvPolynomial (Option ι) ℤ →+* A :=
      eval₂Hom (Int.castRingHom A) fun o => o.elim ⟨(N : K)⁻¹, w141814⟩ w362677
    refine isNoetherianRing_of_surjective _ _ φ ?_
    rintro ⟨y, hy⟩
    have hle : w116803 N w ≤ (φ.range).map A.subtype := by
      refine (Subring.closure_le (t := (φ.range).map A.subtype)).mpr ?_
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨(N : K)⁻¹, w141814⟩, ⟨X none, by simp [φ]⟩, rfl⟩
      · exact ⟨w362677 i, ⟨X (some i), by simp [φ]⟩, rfl⟩
    obtain ⟨x, ⟨P, rfl⟩, hx⟩ := hle hy
    exact ⟨P, Subtype.ext hx⟩
  have w387345 : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_split f g hg
  have hft : Algebra.FiniteType A B := Algebra.FiniteType.of_surjective f w596599
  exact ⟨w387345, Algebra.FinitePresentation.of_finiteType.mp hft⟩

end w439130.w364882.w030316
