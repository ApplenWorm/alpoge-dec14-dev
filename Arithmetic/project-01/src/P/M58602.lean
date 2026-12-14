module
public import P.M09767

@[expose] public section

noncomputable section
namespace w439130.w364882.w740349
open MvPolynomial w439130.V.w618655
open scoped Nat

section Helpers
variable {ι : Type}

theorem w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w756335 {Λ : Type} [Field Λ] {I : Ideal (MvPolynomial ι Λ)} {n : ℕ} (hn : (n : Λ) ≠ 0)
    {y : MvPolynomial ι Λ} (hy : n • y ∈ I) : y ∈ I := by
  have hC : (n : MvPolynomial ι Λ) = C (n : Λ) := (map_natCast C n).symm
  have h : y = C (n : Λ)⁻¹ * (n • y) := by
    rw [nsmul_eq_mul, hC, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [h]
  exact I.mul_mem_left _ hy

theorem w856296 {K : Type} [Field K] [CharZero K] (w : ι → K) (F : MvPolynomial ι ℤ) :
    aeval w (w110843 ℚ F) = aeval w F := by
  rw [w110843, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]

theorem w105575 (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ) :
    (Ideal.span (Set.range f)).map (w110843 Λ) = w021699 Λ f := by
  rw [Ideal.map_span, w021699, ← Set.range_comp]
  rfl

theorem w453448 {Λ κ : Type} [Field Λ] (I : Ideal (MvPolynomial ι ℤ)) (f : κ → MvPolynomial ι ℤ)
    (N : ℕ) (hf : ∀ j, f j ∈ I) (hI : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f))
    (hN : (N : Λ) ≠ 0) : I.map (w110843 Λ) = w021699 Λ f := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    obtain ⟨a, ha⟩ := hI F hF
    have h := Ideal.mem_map_of_mem (w110843 Λ) ha
    rw [w105575, map_nsmul] at h
    exact Ideal.mem_comap.mpr (w756335 (by rw [Nat.cast_pow]; exact pow_ne_zero a hN) h)
  · rw [← w105575]
    exact Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf))

theorem w843510 (F : MvPolynomial ι ℚ) :
    ∃ (d : ℕ) (F' : MvPolynomial ι ℤ), 0 < d ∧ w110843 ℚ F' = (d : MvPolynomial ι ℚ) * F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m q =>
    refine ⟨q.den, monomial m q.num, q.den_pos, ?_⟩
    rw [w110843, map_monomial, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), C_mul_monomial]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add F₁ F₂ h₁ h₂ =>
    obtain ⟨d₁, F₁', hd₁, e₁⟩ := h₁
    obtain ⟨d₂, F₂', hd₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, (d₂ : MvPolynomial ι ℤ) * F₁' + (d₁ : MvPolynomial ι ℤ) * F₂', Nat.mul_pos hd₁ hd₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

theorem w055580 {K : Type} [Field K] [CharZero K] (w : ι → K) :
    RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) = (v064536 w).map (w110843 ℚ) := by
  apply le_antisymm
  · intro F hF
    obtain ⟨d, F', hd, e⟩ := w843510 F
    have hF' : F' ∈ v064536 w := by
      refine RingHom.mem_ker.mpr ?_
      rw [← w856296, e, map_mul, RingHom.mem_ker.mp hF, mul_zero]
    have h := Ideal.mem_map_of_mem (w110843 ℚ) hF'
    rw [e, ← nsmul_eq_mul] at h
    exact w756335 (Nat.cast_ne_zero.mpr hd.ne') h
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [w856296]
    exact RingHom.mem_ker.mp hF

theorem w289391 (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ)
    (h₀ : MvPolynomial ι ℤ) :
    w021699 Λ (Sum.elim f fun _ : Unit => h₀) = w021699 Λ f ⊔ Ideal.span {w110843 Λ h₀} := by
  have e : (fun j => w110843 Λ (Sum.elim f (fun _ : Unit => h₀) j)) =
      Sum.elim (fun j => w110843 Λ (f j)) (fun _ : Unit => w110843 Λ h₀) := by
    funext j
    cases j <;> rfl
  unfold w021699
  rw [e, Set.Sum.elim_range, Set.range_const, Ideal.span_union]

theorem w456595 {k : Type} [Field k] (A : Ideal (MvPolynomial ι k)) (U H : MvPolynomial ι k) (ω : k)
    (c : Polynomial k) (hA : ∀ x, H * x ∈ A → x ∈ A) (hcU : Polynomial.aeval U c ∈ A) (w826260 : c.IsRoot ω)
    (hc' : (Polynomial.derivative c).eval ω ≠ 0) (x : MvPolynomial ι k)
    (hx : H * x ∈ A ⊔ Ideal.span {U - C ω}) : x ∈ A ⊔ Ideal.span {U - C ω} := by
  obtain ⟨r, rfl⟩ : ∃ r, (Polynomial.X - Polynomial.C ω) * r = c :=
    ⟨_, Polynomial.mul_divByMonic_eq_iff_isRoot.mpr w826260⟩
  have w623730 : r.eval ω ≠ 0 := by simpa [Polynomial.derivative_mul] using hc'
  have w204459 : Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) = (U - C ω) * Polynomial.aeval U r := by
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hdiff : Polynomial.aeval U r - C (r.eval ω) ∈ Ideal.span {U - C ω} := by
    rw [Ideal.mem_span_singleton]
    have h := map_dvd (Polynomial.aeval U) (Polynomial.X_sub_C_dvd_sub_C_eval (a := ω) (p := r))
    simpa [MvPolynomial.algebraMap_eq] using h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hxr : x * Polynomial.aeval U r ∈ A := by
    apply hA
    have e : H * (x * Polynomial.aeval U r) =
        a * Polynomial.aeval U r + y * Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) := by
      linear_combination (-(Polynomial.aeval U r)) * hab - y * w204459
    rw [e]
    exact A.add_mem (A.mul_mem_right _ ha) (A.mul_mem_left _ hcU)
  have w137697 : C (r.eval ω) * x ∈ A ⊔ Ideal.span {U - C ω} := by
    have e : C (r.eval ω) * x = x * Polynomial.aeval U r - x * (Polynomial.aeval U r - C (r.eval ω)) := by
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left hxr) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hdiff))
  have e : x = C (r.eval ω)⁻¹ * (C (r.eval ω) * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ w623730, map_one, one_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ w137697

end Helpers

theorem w187762 (G : ℕ → ℕ) (hG : w767388 G) (hL : v849713 G) (hR : v281166 G) (E : w198150) (g s : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.w889322 g w) (hs : G g + g + 2 ≤ s) (c : Polynomial ℤ)
    (hc : Polynomial.aeval (aeval w u) c = 0) (h₀ h' : MvPolynomial ι ℤ) (hh₀ : v992012 s h₀) (hh' : v992012 s h')
    (hreg : ∀ x : MvPolynomial ι ℚ, w110843 ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {w110843 ℚ h₀} →
      x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {w110843 ℚ h₀})
    (k : Type) [Field k] (ω : k) (hk : ((G s)! : k) ≠ 0) (w826260 : Polynomial.aeval ω c = 0)
    (hc' : Polynomial.aeval ω (Polynomial.derivative c) ≠ 0) (x : MvPolynomial ι k)
    (hx : w110843 k h' * x ∈ v288850 w u ω ⊔ Ideal.span {w110843 k h₀}) :
    x ∈ v288850 w u ω ⊔ Ideal.span {w110843 k h₀} := by
  obtain ⟨f, hf, hgen⟩ := hR E g ι w hw
  have hgs : G g ≤ G s := hG.1 (by omega)
  have w048693 : ((G g)! : k) ≠ 0 := by
    intro h0
    apply hk
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hgs
    rw [hm, Nat.cast_mul, h0, zero_mul]
  have hQ : ((G g)! : ℚ) ≠ 0 := by positivity
  have w137746 : RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) = w021699 ℚ f := by
    rw [w055580, w453448 _ f _ (fun j => (hf j).1) hgen hQ]
  have w568829 : (v064536 w).map (w110843 k) = w021699 k f :=
    w453448 _ f _ (fun j => (hf j).1) hgen w048693
  have hcard : Fintype.card ι + Fintype.card (Fin (G g) ⊕ Unit) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hw.2.1
    omega
  have w700477 : ∀ j, v992012 s (Sum.elim f (fun _ : Unit => h₀) j) := by
    rintro (j | _)
    · exact w586498 (by omega) (hf j).2
    · exact hh₀
  have w269653 := hL.2.2.2.2.2.2.1 s ι (Fin (G g) ⊕ Unit) (Sum.elim f fun _ : Unit => h₀) h' hcard w700477 hh'
    (by rw [w289391, ← w137746]; exact hreg) k (isUnit_iff_ne_zero.mpr hk)
  rw [w289391, ← w568829] at w269653
  rw [v288850, sup_right_comm] at hx ⊢
  have hrel : Polynomial.aeval u c ∈ v064536 w :=
    RingHom.mem_ker.mpr (by rw [← Polynomial.aeval_algHom_apply]; exact hc)
  have hcU : Polynomial.aeval (w110843 k u) (c.map (algebraMap ℤ k)) ∈
      (v064536 w).map (w110843 k) ⊔ Ideal.span {w110843 k h₀} := by
    apply Ideal.mem_sup_left
    have e : Polynomial.aeval (w110843 k u) (c.map (algebraMap ℤ k)) = w110843 k (Polynomial.aeval u c) := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext_int _ _
    rw [e]
    exact Ideal.mem_map_of_mem _ hrel
  refine w456595 _ _ _ ω _ w269653 hcU ?_ ?_ x hx
  · show Polynomial.eval ω (c.map (algebraMap ℤ k)) = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact w826260
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hc'

theorem w277330 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (h h' : MvPolynomial ι ℤ)
    (hh : aeval w h ≠ 0)
    (H : ∀ x ∈ w978860 w, aeval w h' * x / aeval w h ∈ w978860 w → x / aeval w h ∈ w978860 w)
    (x : MvPolynomial ι ℚ)
    (hx : w110843 ℚ h' * x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {w110843 ℚ h}) :
    x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {w110843 ℚ h} := by
  have key : ∀ F P : MvPolynomial ι ℚ, F ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {P} ↔
      ∃ y : MvPolynomial ι ℚ, aeval w F = aeval w P * aeval w y := by
    intro F P
    constructor
    · intro hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hF
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨y, ?_⟩
      rw [map_add, RingHom.mem_ker.mp ha, map_mul]
      ring
    · rintro ⟨y, hy⟩
      have e : F = (F - P * y) + P * y := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (RingHom.mem_ker.mpr ?_))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      rw [map_sub, map_mul, hy, sub_self]
  have hrange : ∀ z, z ∈ w978860 w ↔ ∃ y : MvPolynomial ι ℚ, aeval w y = z := by
    intro z
    rw [w978860, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]
  rw [key] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  rw [map_mul, w856296, w856296] at hy
  have hxr : aeval w x ∈ w978860 w := (hrange _).mpr ⟨x, rfl⟩
  have h1 : aeval w h' * aeval w x / aeval w h ∈ w978860 w := by
    rw [hy, mul_div_cancel_left₀ _ hh]
    exact (hrange _).mpr ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := (hrange _).mp (H _ hxr h1)
  refine ⟨y', ?_⟩
  rw [w856296, hy']
  field_simp

end w439130.w364882.w740349
