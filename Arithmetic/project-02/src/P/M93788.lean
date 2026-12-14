module
public import P.M97651
public import P.M21692
public import P.M83127
public import P.M33921

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

theorem w194980.w399794 {g d c : ℕ} {X : w194980 g d} (hX : X.w848576 c)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : w368040 (X.place l hl).w116844 c := by
  intro i hi hic h0
  have w107972 : ∀ a : X.F, a ≠ 0 → l.valuation X.F a = 1 → (X.place l hl).reduction.v055553 (algebraMap X.F X.L a) = 1 := by
    intro a ha w573381
    have hmem : algebraMap X.F X.L a ∈ (X.place l hl).reduction.W := ((X.place l hl).liesOver a).2 w573381.le
    have hinv : algebraMap X.F X.L a⁻¹ ∈ (X.place l hl).reduction.W :=
      ((X.place l hl).liesOver a⁻¹).2 (by rw [map_inv₀, w573381, inv_one])
    have hu : IsUnit (⟨algebraMap X.F X.L a, hmem⟩ : (X.place l hl).reduction.W) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp; exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 ha))⟩
    exact ((X.place l hl).reduction.W.valuation_eq_one_iff _).1 hu
  have w573381 : l.valuation X.F (i : X.F) = 1 := by
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := X.F) (v := l)).2 (hX l hl i hi hic)
    simpa using this
  have h1 := w107972 (i : X.F) (Nat.cast_ne_zero.2 hi.ne') w573381
  rw [map_natCast, ← v760493.w275686] at h1
  apply h1
  have hn : (X.place l hl).reduction.v711957 (i : X.L) = i := by
    have h := (X.place l hl).reduction.w508530 (i : (X.place l hl).reduction.W)
    rw [map_natCast] at h
    simpa using h
  rw [hn, ← map_natCast (algebraMap (X.place l hl).w116844 (X.place l hl).w525114), h0, map_zero]

theorem w194980.w367995 {g d : ℕ} {X : w194980 g d} {J : ℝ}
    {e : Fin (w738265 g d) → X.K} (he : X.v162710 J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
    {la : w566519 g d} {w929335 : (X.place l hl).w116844[X][Y]}
    (hG : w788771 (((4 : ℕ) : ℤ) • w963748 (X.place l hl).w116844
      ((X.place l hl).reduction.v711957 (algebraMap X.K X.L (X.place l hl).coord)))
      (w816767 (fun a => (X.place l hl).reduction.v711957
        (algebraMap X.K X.L (e a / w093574 X.F X.x (X.place l hl).coord ^ 4))) la) w929335) :
    ∃ G, X.w889952 e la G := by
  classical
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
  have w037305 : ∀ i, w816767 e la i ∈ X.w404988 4 := fun i => by
    simp only [w816767, w807636]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (w114966 a) _
  set s : Fin 3 → X.K := fun i => w816767 e la i / w093574 X.F X.x (X.place l hl).coord ^ 4 with hs
  have w405923 : ∀ i, algebraMap X.K X.L (s i) =
      w807636 (fun a => algebraMap X.K X.L (e a / w093574 X.F X.x (X.place l hl).coord ^ 4)) (la i) := fun i => by
    simp only [hs, w816767, w807636, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have w217322 : ∀ i, algebraMap X.K X.L (s i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [w405923]; exact (v760493.w929763 w706962 _).1
  have hsL : ∀ i, algebraMap X.K X.L (s i) ∈
      w169090 (((4 : ℕ) : ℤ) • w963748 X.v911682 (algebraMap X.K X.L (X.place l hl).coord)) := fun i =>
    (v760493.w954605 (k := X.v911682) (L := X.L) hx
      (v760493.v967289.w938654 X.F hz) (n := 4)).2 (w037305 i)
  have hres : (fun i => (X.place l hl).reduction.v711957 (algebraMap X.K X.L (s i))) =
      w816767 (fun a => (X.place l hl).reduction.v711957
        (algebraMap X.K X.L (e a / w093574 X.F X.x (X.place l hl).coord ^ 4))) la := funext fun i => by
    rw [w405923, (v760493.w929763 w706962 _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • w963748 X.v911682 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • w963748 (X.place l hl).w116844
        ((X.place l hl).reduction.v711957 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, w217862.w801946 w926297 hz]
  have hc : w788771 ((((4 : ℕ) : ℤ) • w963748 X.v911682 (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.v711957 (algebraMap X.K X.L (s i))) w929335 := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, -⟩ := w217862.w167386 X.F hsL w217322 hc
  have hxs := w798476 X.v911682 X.L hx
  have hw : algebraMap X.K X.L (w093574 X.F X.x (X.place l hl).coord) ≠ 0 :=
    (_root_.map_ne_zero _).2 hD
  obtain ⟨hm, -, -⟩ := hG₀.v229617 (pow_ne_zero 4 hw)
  have w157548 : ((4 : ℕ) : ℤ) • w963748 X.v911682 (algebraMap X.K X.L (X.place l hl).coord) -
      w269440 X.v911682 (algebraMap X.K X.L (w093574 X.F X.x (X.place l hl).coord) ^ 4) = X.w692453 := by
    rw [w194980.w692453, w101210 hxs hz.isSeparating, ← w567621 X.v911682 X.L hx,
      ← zpow_natCast, w282975]
    simp only [smul_add, Nat.cast_ofNat]
    abel
  have w990265 : (fun j => algebraMap X.K X.L (s j) * algebraMap X.K X.L (w093574 X.F X.x (X.place l hl).coord) ^ 4) =
      w816767 (fun a => algebraMap X.K X.L (e a)) la := funext fun j => by
    rw [← w194980.w722363, hs, ← map_pow (algebraMap X.K X.L), ← map_mul (algebraMap X.K X.L),
      div_mul_cancel₀ _ (pow_ne_zero 4 hD)]
  rw [w157548, w990265] at hm
  obtain ⟨G, -, hG'⟩ := w194980.w189948 hm
  exact ⟨G, hG'⟩

end w439130.w250134
