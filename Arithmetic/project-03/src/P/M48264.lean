module
public import P.M09767
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w364882.w740349
open MvPolynomial w439130.V.w618655
open scoped Nat

theorem w738081 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (v288850 w u ω).IsPrime) (ω : ℂ)
    (hω : Polynomial.aeval ω Φ = 0) (r : Polynomial ℤ) (hr : Polynomial.aeval (aeval w u) r = 0) :
    Polynomial.aeval ω r = 0 := by
  by_contra w713276
  have hmem : w110843 ℂ (Polynomial.aeval u r) ∈ v288850 w u ω := by
    refine Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker]
    rw [← Polynomial.aeval_algHom_apply]
    exact hr
  have w561876 : w110843 ℂ (Polynomial.aeval u r) = Polynomial.aeval (w110843 ℂ u) r :=
    (Polynomial.aeval_algHom_apply (w110843 ℂ (σ := ι)).toIntAlgHom u r).symm
  have hconst : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) = Polynomial.aeval (C ω : MvPolynomial ι ℂ) r :=
    (Polynomial.aeval_algHom_apply (C : ℂ →+* MvPolynomial ι ℂ).toIntAlgHom ω r).symm
  have hsub : w110843 ℂ (Polynomial.aeval u r) - C (Polynomial.aeval ω r) ∈ v288850 w u ω := by
    refine Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ?_)
    rw [w561876, hconst, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub _ _ _
  have hunit : IsUnit (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) := (Ne.isUnit w713276).map C
  have w073723 : (C (Polynomial.aeval ω r) : MvPolynomial ι ℂ) ∈ v288850 w u ω := by
    simpa using (v288850 w u ω).sub_mem hmem hsub
  exact (hC ω hω).ne_top (Ideal.eq_top_of_isUnit_mem _ w073723 hunit)

theorem w671284 {K ι : Type} [Field K] [CharZero K] (w : ι → K) (u : MvPolynomial ι ℤ)
    (Φ : Polynomial ℤ) (hΦ : Φ.Monic) (w543060 : Polynomial.aeval u Φ ∈ v064536 w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (v288850 w u ω).IsPrime) (k : Type) [Field k] (ω : k)
    (hω : Polynomial.aeval ω Φ = 0) : w738993 (aeval w u) ω := by
  intro r hr
  set f : ℤ →+* ℂ := algebraMap ℤ ℂ
  have hsplit := (IsAlgClosed.splits (Φ.map f)).eq_prod_roots_of_monic (hΦ.map f)
  have hdvd : Φ ∣ r ^ (Φ.map f).roots.card := by
    rw [← Polynomial.map_dvd_map f f.injective_int hΦ]
    have h1 : ((Φ.map f).roots.map fun a => Polynomial.X - Polynomial.C a).prod ∣
        ((Φ.map f).roots.map fun _ => r.map f).prod := by
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun a ha => ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      refine w738081 w u Φ hC a ?_ r hr
      rw [Polynomial.mem_roots (hΦ.map f).ne_zero, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at ha
      exact ha
    rw [Multiset.map_const', Multiset.prod_replicate, ← hsplit] at h1
    rwa [Polynomial.map_pow]
  have h0 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hω
  rw [map_pow] at h0
  exact eq_zero_of_pow_eq_zero h0

def w829766 (p : Polynomial ℤ) : MvPolynomial Unit ℤ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X () ^ i

theorem w420525 {S : Type} [CommRing S] (p : Polynomial ℤ) (x : Unit → S) :
    aeval x (w829766 p) = Polynomial.aeval (x ()) p := by
  rw [Polynomial.aeval_eq_sum_range]
  simp [w829766, map_sum, zsmul_eq_mul]

theorem w082417 (p : Polynomial ℤ) (n : ℕ) (w795580 : p.natDegree ≤ n)
    (hc : ∀ i, (p.coeff i).natAbs ≤ 2 ^ n) : v992012 (3 * n + 1) (w829766 p) := by
  have hX : v992012 1 (X () : MvPolynomial Unit ℤ) := (w951798 Unit Unit 0 0 0 0).2.2.1 ()
  have w220495 : ∀ i ∈ Finset.range (p.natDegree + 1),
      v992012 (2 * n) ((fun j => C (p.coeff j) * X () ^ j : ℕ → MvPolynomial Unit ℤ) i) := by
    intro i hi
    have hi' : i ≤ n := by rw [Finset.mem_range] at hi; omega
    have w155199 : v992012 n (C (p.coeff i) : MvPolynomial Unit ℤ) :=
      (w951798 Unit Unit n 0 0 0).2.2.2.1 _ (hc i)
    have w462571 : v992012 (i * 1) ((X () : MvPolynomial Unit ℤ) ^ i) :=
      (w951798 Unit Unit 1 0 (X ()) 0).2.2.2.2.2.2.2.1 hX i
    have w728137 := (w951798 Unit Unit n (i * 1) (C (p.coeff i)) (X () ^ i)).2.2.2.2.2.2.1 w155199 w462571
    exact (w951798 Unit Unit (n + i * 1) (2 * n) _ 0).1 (by omega) w728137
  have hsum := ((w951798 Unit ℕ (2 * n) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.range (p.natDegree + 1)) _ w220495).1
  rw [Finset.card_range] at hsum
  exact (w951798 Unit Unit _ (3 * n + 1) (w829766 p) 0).1 (by omega) hsum

theorem w560252 (Φ : Polynomial ℤ) (g m i : ℕ) (w795580 : Φ.natDegree ≤ g)
    (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) :
    ((Polynomial.derivative^[m] Φ).coeff i).natAbs ≤ 2 ^ (g * g + g) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  by_cases h : i + m ≤ Φ.natDegree
  · have hg : g < 2 ^ g := Nat.lt_two_pow_self
    have h1 : (i + m).descFactorial m ≤ 2 ^ (g * g) :=
      calc (i + m).descFactorial m ≤ (i + m) ^ m := Nat.descFactorial_le_pow _ _
        _ ≤ (2 ^ g) ^ m := Nat.pow_le_pow_left (by omega) m
        _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
        _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
    calc (i + m).descFactorial m * (Φ.coeff (i + m)).natAbs ≤ 2 ^ (g * g) * 2 ^ g :=
          Nat.mul_le_mul h1 (hcoeff _)
      _ = 2 ^ (g * g + g) := (pow_add 2 _ _).symm
  · rw [not_le] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    simp

theorem w150916 {K : Type} [Field K] [CharZero K] (Φ : Polynomial ℤ)
    (hΦ : Φ.Monic) (x : K) : Polynomial.aeval x (Polynomial.derivative^[Φ.natDegree] Φ) ≠ 0 := by
  have w795580 : (Polynomial.derivative^[Φ.natDegree] Φ).natDegree ≤ 0 :=
    (Polynomial.natDegree_iterate_derivative _ _).trans (by simp)
  rw [Polynomial.eq_C_of_natDegree_le_zero w795580, Polynomial.coeff_iterate_derivative, zero_add,
    hΦ.coeff_natDegree, Nat.descFactorial_self]
  simp [Nat.factorial_ne_zero]

theorem w103620 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {ζ : K} {ω : L}
    (hζ : IsIntegral ℤ ζ) (w432456 : w738993 ζ ω) (q : Polynomial ℤ) (hq : Polynomial.aeval ζ q ≠ 0) :
    Polynomial.aeval ω q ≠ 0 := by
  intro w972332
  have w400042 : IsIntegral ℚ ζ := hζ.tower_top
  have w159613 : minpoly ℚ ζ = (minpoly ℤ ζ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ
  have w038838 : Polynomial.aeval ω (minpoly ℚ ζ) = 0 := by
    rw [w159613, Polynomial.aeval_map_algebraMap]
    exact w432456 _ (minpoly.aeval ℤ ζ)
  have heq : minpoly ℚ ζ = minpoly ℚ ω :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible w400042) w038838 (minpoly.monic w400042)
  have hdvd : minpoly ℚ ω ∣ q.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ ω (by rw [Polynomial.aeval_map_algebraMap]; exact w972332)
  apply hq
  rw [← Polynomial.aeval_map_algebraMap ℚ]
  exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (heq ▸ hdvd) (minpoly.aeval ℚ ζ)

theorem w721577 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : 3 * (g * g + g) + 3 ≤ G^[9] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g * g ≤ G^[1] g := hG.v904578 h0 h0
  have h2 : g * g + g ≤ G^[2] g := hG.v707039 (hG.up h1 (by norm_num)) (hG.up h0 (by norm_num))
  have w300559 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have h3 : 3 * (g * g + g) ≤ G^[3] g := hG.v904578 w300559 h2
  have h4 : 3 * (g * g + g) + 3 ≤ G^[4] g := hG.v707039 h3 (hG.up w300559 (by norm_num))
  exact h4.trans (hG.w324033 (by norm_num) le_rfl)

theorem w611715 (G : ℕ → ℕ) (hG : w767388 G) (hS : w991617 G) (hL : v849713 G) (E : w198150) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (Φ : Polynomial ℤ) (hw : E.w889322 g w) (hu : v992012 g u)
    (hΦ : Φ.Monic) (w795580 : Φ.natDegree ≤ g) (hcoeff : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g)
    (w543060 : Polynomial.aeval u Φ ∈ v064536 w)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (v288850 w u ω).IsPrime) :
    ∃ c : Polynomial ℤ, Polynomial.aeval (aeval w u) c = 0 ∧ ∀ (k : Type) [Field k] (ω : k),
      ((G^[10] g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → Polynomial.aeval ω (Polynomial.derivative c) ≠ 0 := by
  classical
  have w675583 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact w543060
  have hint : IsIntegral ℤ (aeval w u) := ⟨Φ, hΦ, w675583⟩
  have hex : ∃ m, Polynomial.aeval (aeval w u) (Polynomial.derivative^[m] Φ) ≠ 0 :=
    ⟨Φ.natDegree, w150916 Φ hΦ _⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex
    rw [h0] at hspec
    exact hspec w675583
  refine ⟨Polynomial.derivative^[Nat.find hex - 1] Φ, ?_, ?_⟩
  · by_contra w713276
    have := Nat.find_min' hex w713276
    omega
  have w197245 : Polynomial.derivative (Polynomial.derivative^[Nat.find hex - 1] Φ) =
      Polynomial.derivative^[Nat.find hex] Φ := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]
  rw [w197245]
  set D := Polynomial.derivative^[Nat.find hex] Φ with hD
  have w742597 : Polynomial.aeval (aeval w u) D ≠ 0 := Nat.find_spec hex
  have w862415 : ∀ x : Unit → ℂ, ∃ j, aeval x (![w829766 Φ, w829766 D] j) ≠ 0 := by
    intro x
    by_cases hx : Polynomial.aeval (x ()) Φ = 0
    · refine ⟨1, ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, w420525]
      exact w103620 hint (w671284 w u Φ hΦ w543060 hC ℂ (x ()) hx) D w742597
    · exact ⟨0, by simpa [w420525] using hx⟩
  have w942868 : v992012 (3 * (g * g + g) + 3) (w829766 Φ) :=
    (w951798 Unit Unit _ _ (w829766 Φ) 0).1 (by omega)
      (w082417 Φ (g * g + g) (by omega)
        fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have w619306 : v992012 (3 * (g * g + g) + 3) (w829766 D) :=
    (w951798 Unit Unit _ _ (w829766 D) 0).1 (by omega)
      (w082417 D (g * g + g) ((Polynomial.natDegree_iterate_derivative _ _).trans (by omega))
        fun i => w560252 Φ g _ i w795580 hcoeff)
  have hmem := hL.2.2.2.1 (3 * (g * g + g) + 3) Unit (Fin 2) ![w829766 Φ, w829766 D]
    (by simp) (by intro j; fin_cases j; exacts [w942868, w619306]) w862415
  intro k _ ω w618006 w103045 hz
  have hle : Ideal.span (Set.range ![w829766 Φ, w829766 D]) ≤
      RingHom.ker (aeval (fun _ : Unit => ω) : MvPolynomial Unit ℤ →ₐ[ℤ] k) := by
    rw [Ideal.span_le, Set.range_subset_iff]
    intro j
    fin_cases j <;> simp [w420525, w103045, hz]
  have h0 : (((G (3 * (g * g + g) + 3))! : ℕ) : k) = 0 := by
    have := (RingHom.mem_ker).1 (hle hmem)
    simpa using this
  apply w618006
  have hs : G (3 * (g * g + g) + 3) ≤ G^[10] g := by
    rw [Function.iterate_succ_apply']
    exact hG.1 (w721577 hG g)
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hs
  rw [hq, Nat.cast_mul, h0, zero_mul]

end w439130.w364882.w740349
