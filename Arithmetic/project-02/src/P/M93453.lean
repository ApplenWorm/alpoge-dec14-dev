module
public import P.M13499
public import P.M21692
public import P.M81223

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

namespace w433795

variable {s : w119141} {d : ℕ} {la : s.σ.Γ → w566519 s.σ.g d} {X : w194980 s.σ.g d}
  {e : Fin (w738265 s.σ.g d) → X.K} (C : w433795 la X e) {J : ℝ} (he : X.v162710 J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)

structure w781595 (c : s.σ.Γ) (e' : Fin (w738265 s.σ.g d) → (X.place l hl).w525114)
    (G : (X.place l hl).w116844[X][Y]) : Prop where
  coeff_mem : ∀ j i, algebraMap X.F X.L (((C.G c).coeff j).coeff i) ∈ (X.place l hl).reduction.W
  w107218 : ∀ j i, (X.place l hl).reduction.w593247
    (algebraMap X.F X.v911682 (((C.G c).coeff j).coeff i)) = (G.coeff j).coeff i
  w325691 : (X.place l hl).reduction.w012146 (algebraMap X.K X.L (C.w940468 c))
    fun j : Fin s.σ.w095456 => algebraMap X.K X.L (C.w225255 c) ^ (j : ℕ)
  isPrimitive : (X.place l hl).reduction.v967289 (algebraMap X.K X.L (C.w940468 c))
  w630078 : algebraMap X.K X.L (C.w225255 c) ∈ (X.place l hl).reduction.W
  w463062 : (X.place l hl).reduction.v711957 (algebraMap X.K X.L (C.w940468 c)) = w125730 (w816767 e' (la c))
  w596156 : (X.place l hl).reduction.v711957 (algebraMap X.K X.L (C.w225255 c)) = w949413 (w816767 e' (la c))
  w074771 : (X.place l hl).reduction.v055553 (algebraMap X.K X.L (C.v969489 c)) = 1

include he

theorem w442916 (c : s.σ.Γ) {e' : Fin (w738265 s.σ.g d) → (X.place l hl).w525114}
    {G : (X.place l hl).w116844[X][Y]}
    (w681963 : ∀ a, e' a = (X.place l hl).reduction.v711957
      (algebraMap X.K X.L (e a / w093574 X.F X.x (X.place l hl).coord ^ 4)))
    (hG : w788771 (((4 : ℕ) : ℤ) • w963748 (X.place l hl).w116844
      ((X.place l hl).reduction.v711957 (algebraMap X.K X.L (X.place l hl).coord))) (w816767 e' (la c)) G) :
    C.w781595 hl c e' G := by
  classical
  obtain rfl : e' = _ := funext w681963
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have w926297 := (X.place l hl).good.v668769
  obtain ⟨sp, w217862⟩ := w926297.w084390
  have hD : w093574 X.F X.x (X.place l hl).coord ≠ 0 := v760493.v967289.w525488 hx hz
  have w114966 : ∀ a, e a ∈ X.w404988 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have w842380 : ∀ a, e a ∈ X.v922057 l hl 4 := fun a => by
    rw [← he.w867077 l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have w706962 : ∀ a, algebraMap X.K X.L (e a / w093574 X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.w966935 X.F X.x (X.place l hl).coord 4 (e a) from w842380 a).mem
  have w037305 : ∀ i, w816767 e (la c) i ∈ X.w404988 4 := fun i => by
    simp only [w816767, w807636]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (w114966 a) _
  set w : Fin 3 → X.K := fun i => w816767 e (la c) i / w093574 X.F X.x (X.place l hl).coord ^ 4 with hw
  have w405923 : ∀ i, algebraMap X.K X.L (w i) =
      w807636 (fun a => algebraMap X.K X.L (e a / w093574 X.F X.x (X.place l hl).coord ^ 4)) (la c i) := fun i => by
    simp only [hw, w816767, w807636, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have w217322 : ∀ i, algebraMap X.K X.L (w i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [w405923]; exact (v760493.w929763 w706962 _).1
  have hsL : ∀ i, algebraMap X.K X.L (w i) ∈
      w169090 (((4 : ℕ) : ℤ) • w963748 X.v911682 (algebraMap X.K X.L (X.place l hl).coord)) := fun i => by
    have h := (v760493.w954605 (k := X.v911682) (L := X.L) hx
      (v760493.v967289.w938654 X.F hz) (n := 4)).2 (w037305 i)
    exact h
  have hres : (fun i => (X.place l hl).reduction.v711957 (algebraMap X.K X.L (w i))) =
      w816767 (fun a => (X.place l hl).reduction.v711957
        (algebraMap X.K X.L (e a / w093574 X.F X.x (X.place l hl).coord ^ 4))) (la c) := funext fun i => by
    rw [w405923, (v760493.w929763 w706962 _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • w963748 X.v911682 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • w963748 (X.place l hl).w116844
        ((X.place l hl).reduction.v711957 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, w217862.w801946 w926297 hz]
  have hc : w788771 ((((4 : ℕ) : ℤ) • w963748 X.v911682 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.v711957 (algebraMap X.K X.L (w i))) G := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, w639332, hfr, w072924, hprim, w573381⟩ := w217862.w167386 X.F hsL w217322 hc
  obtain ⟨-, -, hxr, hyr, -⟩ := w217862.w472561 hsL w217322 hc.tow449565
  have hx1 : w 1 / w 0 = C.w940468 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hy1 : w 2 / w 0 = C.w225255 c := div_div_div_cancel_right₀ (pow_ne_zero _ hD) _ _
  have hxL : w125730 (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.w940468 c) := by
    rw [← hx1, map_div₀]; rfl
  have hyL : w949413 (fun i => algebraMap X.K X.L (w i)) = algebraMap X.K X.L (C.w225255 c) := by
    rw [← hy1, map_div₀]; rfl
  have w601930 := hG₀.w284285
  rw [hxL, hyL] at w601930
  have w820789 := (show w788771 _ _ _ from C.w400542 c).w284285
  rw [show w125730 (fun i => algebraMap X.K X.L (w816767 e (la c) i)) = algebraMap X.K X.L (C.w940468 c) from
      (map_div₀ _ _ _).symm,
    show w949413 (fun i => algebraMap X.K X.L (w816767 e (la c) i)) = algebraMap X.K X.L (C.w225255 c) from
      (map_div₀ _ _ _).symm] at w820789
  obtain rfl : G₀ = C.G c :=
    map_injective _ (map_injective _ (algebraMap X.F X.v911682).injective) (w601930.v633342 w820789)
  have w795580 : (C.G c).natDegree = s.σ.w095456 := (C.w400542 c).v416253 s.σ.two_le
  rw [w795580, hx1, hy1] at hfr
  rw [hx1, hy1] at w573381
  rw [hxL, hres] at hxr
  rw [hyL, hres] at hyr
  exact ⟨fun j i => (w639332 j i).1, fun j i => (w639332 j i).2, hfr, hx1 ▸ hprim, hy1 ▸ w072924, hxr, hyr, w573381⟩

private theorem w220617 :
    ∃ (e' : Fin (w738265 s.σ.g d) → (X.place l hl).w525114) (G : (X.place l hl).w116844[X][Y]),
      C.w781595 hl (C.pair l).1 e' G := by
  obtain ⟨e', G, -, w681963, hG, -, -⟩ := C.w253013 l hl
  exact ⟨e', G, C.w442916 he hl _ w681963 hG⟩

theorem w228863 : (C.v761929 (.inl (C.pair l).1)).w549286 l
    ((X.place l hl).reduction.W.comap (algebraMap X.K X.L)) (C.w225255 (C.pair l).1) (C.G (C.pair l).1) := by
  obtain ⟨e', G, hr⟩ := C.w220617 he hl
  have w618899 : w309741 (C.w940468 (C.pair l).1) (C.w225255 (C.pair l).1) (C.G (C.pair l).1) :=
    (C.w400542 _).w342427
  have w795580 : (C.G (C.pair l).1).natDegree = s.σ.w095456 := (C.w400542 _).v416253 s.σ.two_le
  have hfd : (C.v761929 (.inl (C.pair l).1)).v838020 = s.σ.w095456 := w618899.natDegree_eq.symm.trans w795580
  refine ⟨w618899, fun a ha => ?_, hr.isPrimitive.mem, hr.w630078, fun A hA hW j => ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact ((X.place l hl).liesOver a).2 ha
  · intro i
    have hA' : A.degree < s.σ.w095456 :=
      degree_le_natDegree.trans_lt (by exact_mod_cast hfd ▸ hA)
    exact ((X.place l hl).liesOver _).1 ((hr.w325691.w831128 hA').1 hW j i)
  · rw [ValuationSubring.mem_comap, map_inv₀, v760493.w800039, map_inv₀]
    change ((X.place l hl).reduction.v055553 (algebraMap X.K X.L (C.v969489 (C.pair l).1)))⁻¹ ≤ 1
    rw [hr.w074771, inv_one]

omit he in
private theorem w786743 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.v024771 y) (P : F[X][Y]) : η.v024771 (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact IsIntegral.add hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (IsIntegral.pow hy n)
    have h : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact (isIntegral_algebraMap : IsIntegral _ (algebraMap (Algebra.adjoin F {η.T}) K ⟨_, h⟩))

include hl in
theorem w265656 :
    C.w906116 (.inl (C.pair l).1) ∈ (C.v761929 (.inl (C.pair l).1)).v942309 l := by
  obtain ⟨e', G, hr⟩ := C.w220617 he hl
  have hg := C.w228863 he hl
  refine hg.w584839 (IsIntegral.pow (w786743 (Frame.w205679 hg.w898148)
    _) _) ?_
  refine pow_mem ?_ _
  rw [ValuationSubring.mem_comap, v760493.w800039]
  exact hr.w074771.le

theorem w916566 (hT : w177396) (k : ℕ) : (C.w215121 hT).v142819 (X.w404988 k) k l = X.v922057 l hl k := by
  obtain ⟨e', G, hr⟩ := C.w220617 he hl
  have hc : (C.w215121 hT).w931462 l = {.inl (C.pair l).1} := by simp [w215121, hl]
  have hd := (C.w933641 (.inl (C.pair l).1)).2
  have ha : w093574 X.F (C.w940468 (C.pair l).1) X.x = (w093574 X.F X.x (C.w940468 (C.pair l).1))⁻¹ :=
    eq_inv_of_mul_eq_one_left hd
  have w573381 : (X.place l hl).reduction.v055553
      (algebraMap X.K X.L (C.v969489 (C.pair l).1 ^ (s.σ.w095456 * k))) = 1 := by
    rw [map_pow, map_pow, hr.w074771, one_pow]
  ext u
  have hμ : (C.v761929 (.inl (C.pair l).1)).triv k u =
      u / w093574 X.F X.x (C.w940468 (C.pair l).1) ^ k * C.v969489 (C.pair l).1 ^ (s.σ.w095456 * k) := by
    change u * (C.w906116 (.inl (C.pair l).1) * w093574 X.F (C.w940468 (C.pair l).1) X.x) ^ k = _
    rw [ha, w906116, mul_pow, ← pow_mul, inv_pow, div_eq_mul_inv]
    ring
  rw [w979426.w691877 hc (C.w228863 he hl) (C.w728106 hT k)]
  change u ∈ X.w404988 k ∧ algebraMap X.K X.L ((C.v761929 (.inl (C.pair l).1)).triv k u) ∈ (X.place l hl).reduction.W ↔
    (X.place l hl).reduction.w966935 X.F X.x (X.place l hl).coord k u
  rw [v760493.w152486 X.transcendental (X.place l hl).isPrimitive hr.isPrimitive, hμ, v760493.w800039, map_mul, map_mul, w573381, mul_one,
    ← v760493.w800039]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end w433795

end w439130.w250134
