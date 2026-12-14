import P.M64389
import P.M60825
set_option autoImplicit false

noncomputable section
namespace w810138.w527224.R
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w074208 w624951 w052118 v996760 w925139 v017302 w468274 w177209 w990159)
open w810138.w250134 (IC w455416 w377109 v436134 val w059768 v827334 w357067 w418758)
variable {g M m n : ℕ}

theorem w252309 (m c : ℕ) (C : ℝ) : ∃ e : ℕ, ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have w747348 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have w583709 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have w462446 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have w810668 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (w994896.w943659 (by positivity) w747348 m)
  have w623347 : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := w994896.w571527 hW w747348 (w994896.w019502 hW (by positivity) w462446 (w994896.w019502 hW h3 w747348 w583709))
  have w355749 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨w994896.w369498 hW (w994896.w943659 (by positivity) (w994896.w571527 hW (w994896.w571527 hW w810668 w623347) w462446) c) (Nat.le_add_right _ _),
    w994896.w369498 hW (w994896.w019502 hW (by positivity) (hk.trans (w994896.w962675 hW k))
      (w994896.w571527 hW (w994896.w019502 hW (by positivity) (w994896.w571527 hW w810668 w355749) w623347) w355749)) (Nat.le_add_left _ _)⟩
theorem w242273 {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : w377109 T →+* F} (w463224 : v827334 S X Z T ξ ev N) (i : Fin m) : w250134.v957260 T (N * ξ i) ≤ X := by
  have := w463224.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := v436134 T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (v436134 T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := v436134 T) a).trans w463224.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem w766869 {σ L : Type} [Field L] {T : σ → L} (φ : w377109 T →+* ℂ) {a : L} (h : a ∈ w377109 T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (w059768 T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, w059768 T f ∈ w377109 T := w250134.w713358 (w377109 T) (w250134.w113124 T)
  rw [Polynomial.eval₂_eq_sum_range, w250134.v082918 φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), w250134.v767216] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [w250134.v939105 φ (h2 _) (pow_mem h k), w250134.w576856, w250134.v855644 φ h, w250134.w921950 φ (w250134.w113124 T)]; rfl

theorem w365333 (w079641 : v972529) (p1 : w250134.w047994) (h3 : w250134.w478572) (w969539 : w645496.w172155) (w120277 : w645496.w557516) : w837616 := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, -, c, c', η, c1, c2, -, red, -, w053045⟩, -⟩, -, ce, w596958⟩
  obtain ⟨C, hC⟩ := w120277 g M c' 𝒯 w053045 c1
  obtain ⟨e, he⟩ := w252309 m ce C
  refine ⟨e, fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ w463224 hX hY w775528 W hW p hp ⟨q, a, q0, w087246, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := w775528.w715738 p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, w892296]
  have w573381 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [w250134.v939105 φ (natCast_mem _ N) (w239502 w463224.pos (w463224.hs i).1), w250134.v009364, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, w560602⟩ := h3 _ L T w463224.basis _ (w463224.hs i).1
      have w531508 := w766869 φ (w463224.hs i).w564880 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, w573381] at w531508
      have := w994896.w680485 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (w560602 _ _ (one_le_pow₀ one_le_two) (w463224.hs i) k)).1) _ w531508
      exact ⟨this.1, this.2.trans (a2 ▸ w242273 w463224 i)⟩
  obtain ⟨k, w456038, w475049, w303567⟩ := w994896.w429451 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast w463224.pos.ne')
  have w824431 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (w303567 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have w660186 : w645496.w231743 M k (v379739 p.2) := ⟨hτ, w456038, hz ▸ w824431 _, fun c₁ c => by
    have := div_mem (w824431 (I.u c)) (w824431 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, v455516, v455516, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : w645496.v489348 M k (v379739 p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / w814753 M (v379739 p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← v455516, ← (hr c).1, mul_assoc]
    refine ⟨w303567 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have w743629 : ∀ x ∈ w377109 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [w250134.w273828 _ hx, w250134.w273828 _ hx]; rfl
    have w747348 := (w463224.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [w743629 _ (w250134.w113124 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [w743629 _ (w463224.hs _).w564880, w573381] at w747348
    have w583709 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (w747348.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, w570428⟩ := he X Y _ W hX hY hW (by simpa using w475049)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := w596958 _ k _ w660186 ho
  obtain ⟨γ, hγ⟩ := red _ hτ
  obtain ⟨w674330, w399631⟩ := (w969539 g γ _).2 M c' 𝒯 k w053045 hM w660186
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [w990159, show sym (w177209 γ (w701003 false p.2.1)) = _ from w809892 (w994896.w093076 w079641 γ hτ).1.1]
  exact ((hC _ k _ (w819200.w506890 hγ c2 c1.le) w674330 (w399631 _ ho) i j).trans w570428).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])

end w810138.w527224.R
