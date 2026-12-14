module

public import P.M36078
public import P.M28332
public import P.M98843
public import P.M73415
public import P.M78042
public import P.M28572
public import P.M88604
public import P.M02924
public import P.M14354
public import P.M30959
public import P.M82622
public import P.M24581

@[expose] public section

namespace w920300.w930170

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w113187 (k : ℤ) (z : ℂ) (h : (k : ℂ) = z) (hz : 0 ≤ z.re) : 0 ≤ k := by
  have h1 : ((k : ℂ)).re = z.re := by rw [h]
  have h2 : (0 : ℝ) ≤ k := by
    rw [← Complex.intCast_re k, h1]
    exact hz
  exact_mod_cast h2

theorem w210161 (hMI : w564749) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * w780900 (H i) (ψ i) g) :
    (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = ((∑ i, n i * (w684373 (ψ i) : ℤ) : ℤ) : ℂ) := by
  classical
  simp_rw [hχ]
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hMI Gal(M/ℚ) (H i) (ψ i)]
  unfold w684373
  split_ifs <;> simp

theorem w935115 {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * w780900 (H i) (ψ i) g)
    (τ : Gal(M/ℚ)) (ε : ℂ) (a : ι → ℕ)
    (ha : ∀ i, (a i : ℂ) = (w780900 (H i) (ψ i) 1 + ε * w780900 (H i) (ψ i) τ) / 2) :
    ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = (χ 1 + ε * χ τ) / 2 := by
  push_cast
  rw [hχ 1, hχ τ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha i]
  ring

theorem w208589 {H : Subgroup Gal(M/ℚ)} {ψ : H →* ℂˣ} {F : ℂ → ℂ}
    (w826622 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ w684373 ψ * Complex.exp (w258296 (w780900 H ψ) s))
    (s : ℂ) (hs : 1 < s.re) : F s ≠ 0 := by
  rw [w826622 s hs]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.exp_ne_zero _)
  intro h
  have h1 : s = 1 := by linear_combination h
  rw [h1] at hs
  simp at hs

theorem w763718 {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * w780900 (H i) (ψ i) g)
    (m : ℕ) (hm : ∑ i, n i * (w684373 (ψ i) : ℤ) = m) (F : ι → ℂ → ℂ)
    (w826622 : ∀ i, ∀ s : ℂ, 1 < s.re →
      F i s = (s - 1) ^ w684373 (ψ i) * Complex.exp (w258296 (w780900 (H i) (ψ i)) s))
    (s : ℂ) (hs : 1 < s.re) :
    ∏ i, F i s ^ n i = (s - 1) ^ m * Complex.exp (w258296 χ s) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h1 : s = 1 := by linear_combination h
    rw [h1] at hs
    simp at hs
  rw [Finset.prod_congr rfl fun i _ => by rw [w826622 i s hs],
    w878893 (s - 1) hs1 (fun i => w684373 (ψ i)) (fun i => w258296 (w780900 (H i) (ψ i)) s) n]
  have w745081 : w258296 χ s = ∑ i, (n i : ℂ) * w258296 (w780900 (H i) (ψ i)) s := by
    rw [show χ = fun g => ∑ i ∈ Finset.univ, (n i : ℂ) * w780900 (H i) (ψ i) g from funext hχ]
    exact v335278.w178134 Finset.univ (fun i => (n i : ℂ)) (fun i => w780900 (H i) (ψ i)) hs
  have hm' : ∑ i, (w684373 (ψ i) : ℤ) * n i = m := by
    rw [← hm]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [w745081, hm', zpow_natCast]

theorem w991658 (hH : w632576) (hR : w590000) (w512847 : w230043) (w051453 : w883580.w697485)
    (w572634 : w986403) (w731079 : w052810) (hMI : w564749)
    (hE : ∀ D : v478720 (w883580.w761053 M), ∑ σ, D.v384309 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.v384309 γ σ).re) → ∀ γ : ℝ, w959766 (D.v384309 γ))
    {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ)
    (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * w780900 (H i) (ψ i) g)
    (hpos : w254530 χ) (m : ℕ) (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (w258296 χ s) = f s / (s - 1) ^ m := by
  classical
  obtain ⟨φ, τ, hτ, w632879⟩ := w772709 (M := M)
  choose F hF w826622 _ using fun i => w201118 hH hR (H i) (ψ i)
  choose a b ha hb Ξ w943557 w739778 using fun i =>
    w112399 hH hR (H i) (ψ i) (F i) (hF i) (w826622 i) φ τ hτ
  have w993585 : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    w685711 hH hR w512847 w051453 w572634 (H i) (ψ i) (F i) (hF i) (w826622 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (w943557 i) (w739778 i)
  obtain ⟨D⟩ := w131417 (M := M) hH hR w512847 w051453 w572634 w731079 hMI
  obtain ⟨w459039, w203289, w550022, -⟩ := w201118 hH hR (⊤ : Subgroup Gal(M/ℚ)) 1
  have hθ : ∀ γ : ℝ, ∑ σ, D.v384309 γ σ = (analyticOrderNatAt w459039 (1 / 2 + γ * Complex.I) : ℂ) := by
    intro γ
    rw [v490586 hR hMI D ⊤ 1 w459039 w203289 w550022 γ]
    simp [w076900]
  have h0 : ∑ σ, D.v384309 0 σ = 0 := by
    rw [hθ 0]
    have w713276 : w459039 (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simpa using w566170 w459039 w203289 w550022
    have w783849 : analyticOrderNatAt w459039 (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      by_contra h
      exact w713276 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    rw [w783849]
    simp
  have hnn : ∀ γ : ℝ, 0 ≤ (∑ σ, D.v384309 γ σ).re := fun γ => by
    rw [hθ γ]
    simp
  have w883164 := hE D h0 hnn
  have w287449 : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0 := fun i => w208589 (w826622 i)
  have w850081 := w210161 hMI H ψ n χ hχ
  rw [hm] at w850081
  have w677183 : ∑ i, n i * (w684373 (ψ i) : ℤ) = m := by exact_mod_cast w850081.symm
  have hA := w935115 H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := w935115 H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  obtain ⟨hg1, hg2⟩ := w961033 χ hpos τ w632879
  have w109975 : 0 ≤ ∑ i, n i * (b i : ℤ) :=
    w113187 _ _ (by rw [hB]; ring) hg1
  have w106705 : 0 ≤ ∑ i, n i * (a i : ℤ) - m :=
    w113187 _ _ (by rw [Int.cast_sub, hA, Int.cast_natCast, ← hm]; ring) hg2
  have w472461 : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ) := by
    intro z
    by_cases hz : z.re = 1 / 2
    · obtain ⟨γ, rfl⟩ : ∃ γ : ℝ, z = 1 / 2 + γ * Complex.I :=
        ⟨z.im, Complex.ext (by simp [hz]) (by simp)⟩
      have hsum : ((∑ i, n i * (analyticOrderNatAt (F i) (1 / 2 + γ * Complex.I) : ℤ) : ℤ) : ℂ) =
          ∑ g, D.v384309 γ g * χ g := by
        push_cast
        simp_rw [hχ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [v490586 hR hMI D (H i) (ψ i) (F i) (hF i) (w826622 i) γ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      exact w113187 _ _ hsum (hpos _ (w883164 γ))
    · have key := fun i => w074658 (F i) (Ξ i) (w684373 (ψ i)) (a i) (b i) (hF i) (w943557 i)
        (w287449 i) (w739778 i) z (w993585 i z hz)
      have hCA : z = 0 → ∃ k : ℕ, z = -(2 * k : ℂ) := fun h => ⟨0, by simp [h]⟩
      have hk : ∀ i, (analyticOrderNatAt (F i) z : ℤ) =
          (if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0) * (a i : ℤ) +
            (if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0) * (b i : ℤ) -
            (if z = 0 then (1 : ℤ) else 0) * (w684373 (ψ i) : ℤ) := by
        intro i
        rw [key i]
        split_ifs <;> ring
      simp_rw [hk]
      have hsum : ∀ w593578 w430135 w229224 : ℤ, ∑ i, n i * (w593578 * (a i : ℤ) + w430135 * (b i : ℤ) - w229224 * (w684373 (ψ i) : ℤ)) =
          w593578 * ∑ i, n i * (a i : ℤ) + w430135 * ∑ i, n i * (b i : ℤ) -
            w229224 * ∑ i, n i * (w684373 (ψ i) : ℤ) := by
        intro w593578 w430135 w229224
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, w677183]
      have hm0 : (0 : ℤ) ≤ m := by positivity
      have w089276 : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have w074860 : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have w398263 : (if z = 0 then (1 : ℤ) else 0) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        by_cases w333658 : z = 0
        · rw [if_pos w333658, if_pos (hCA w333658)]
        · rw [if_neg w333658]
          split_ifs <;> norm_num
      nlinarith [mul_nonneg w089276 w106705, mul_nonneg w074860 w109975, mul_nonneg (sub_nonneg.mpr w398263) hm0]
  obtain ⟨f, hf, hfe⟩ := w725925 F n hF w287449 w472461
  refine ⟨f, hf, ?_, ?_⟩
  · intro s hs w596599
    by_contra w706694
    have hFs : ∀ i, F i s ≠ 0 := by
      intro i w918091
      apply w993585 i s w706694
      rw [w739778 i s hs, w918091, mul_zero]
    rw [hfe s hFs] at w596599
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hFs i)) w596599
  · intro s hs
    have hs1 : (s - 1) ^ m ≠ 0 := by
      refine pow_ne_zero _ fun h => ?_
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    rw [hfe s fun i => w287449 i s hs, w763718 H ψ n χ hχ m w677183 F w826622 s hs]
    field_simp

theorem w942415 (hH : w632576) (hR : w590000) (w512847 : w230043) (w051453 : w883580.w697485)
    (w572634 : w986403) (hMI : w564749) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * w780900 (H i) (ψ i) g) (m : ℕ)
    (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m)
    (hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ w396723 w536022 : ℕ, (χ 1 + χ τ) / 2 = w396723 ∧
      (χ 1 - χ τ) / 2 = w536022 ∧ m ≤ w396723) :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ (∃ s, g s ≠ 0) ∧
      (∀ s : ℂ, g s = 0 → s.re = 1 / 2) ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → Complex.exp (w258296 χ s) = f s / (g s * (s - 1) ^ m)) ∧
      ((∀ i, 0 ≤ n i) → ∀ s, g s = 1) := by
  classical
  obtain ⟨φ, τ, hτ, w632879⟩ := w772709 (M := M)
  obtain ⟨w396723, w536022, w291740, w194011, hmN⟩ := hN τ w632879
  choose F hF w826622 _ using fun i => w201118 hH hR (H i) (ψ i)
  choose a b ha hb Ξ w943557 w739778 using fun i =>
    w112399 hH hR (H i) (ψ i) (F i) (hF i) (w826622 i) φ τ hτ
  have w993585 : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    w685711 hH hR w512847 w051453 w572634 (H i) (ψ i) (F i) (hF i) (w826622 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (w943557 i) (w739778 i)
  have w850081 := w210161 hMI H ψ n χ hχ
  rw [hm] at w850081
  have w677183 : ∑ i, n i * (w684373 (ψ i) : ℤ) = m := by exact_mod_cast w850081.symm
  have hA := w935115 H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := w935115 H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  have w142865 : ∑ i, n i * (a i : ℤ) = w396723 := by
    have h1 : ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = ((w396723 : ℤ) : ℂ) := by
      rw [hA, Int.cast_natCast, ← w291740]
      ring
    exact_mod_cast h1
  have w182151 : ∑ i, n i * (b i : ℤ) = w536022 := by
    have h1 : ((∑ i, n i * (b i : ℤ) : ℤ) : ℂ) = ((w536022 : ℤ) : ℂ) := by
      rw [hB, Int.cast_natCast, ← w194011]
      ring
    exact_mod_cast h1
  obtain ⟨W, hW, w179694⟩ := w758852 m w396723 w536022 hmN
  have hdiff : ∀ k : ι → ℕ, Differentiable ℂ fun s => ∏ i, Ξ i s ^ k i := fun k =>
    by
      convert Differentiable.finset_prod (u := Finset.univ) (fun i _ => (w943557 i).pow (k i)) using 1
      ext s
      simp [Finset.prod_apply]
  refine ⟨fun s => (∏ i, Ξ i s ^ (n i).toNat) * W s, fun s => ∏ i, Ξ i s ^ (-n i).toNat,
    (hdiff _).mul hW, hdiff _, ⟨2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (w993585 i 2 (by norm_num))
  · intro s hs
    by_contra w706694
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (w993585 i s w706694)) hs
  · intro s hs w596599
    by_contra w706694
    rcases mul_eq_zero.mp w596599 with h | h
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (w993585 i s w706694)) h
    · exact (w179694 s hs).2 h
  · intro s hs
    have hs0 : (0 : ℝ) < s.re := by linarith
    have w706694 : s.re ≠ 1 / 2 := by intro h; linarith
    have w301954 : ∀ i, Ξ i s ≠ 0 := fun i => w993585 i s w706694
    have hs1 : s - 1 ≠ 0 := by
      intro h
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    have w240261 : s ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hs
      linarith
    have w417284 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have w688451 : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hPQ := w670585 (fun i => Ξ i s) w301954 n
    have hfac : ∏ i, Ξ i s ^ n i = s ^ (m : ℤ) * Complex.Gammaℝ s ^ (w396723 : ℤ) * Complex.Gammaℝ (s + 1) ^ (w536022 : ℤ) *
        ((s - 1) ^ m * Complex.exp (w258296 χ s)) := by
      rw [Finset.prod_congr rfl fun i _ => by rw [w739778 i s hs0],
        w919032 s (Complex.Gammaℝ s) (Complex.Gammaℝ (s + 1)) w240261 w417284 w688451 (fun i => w684373 (ψ i)) a b
          (fun i => F i s) n, w763718 H ψ n χ hχ m w677183 F w826622 s hs]
      have e1 : ∑ i, (w684373 (ψ i) : ℤ) * n i = m := by
        rw [← w677183]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, (a i : ℤ) * n i = w396723 := by
        rw [← w142865]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have w694113 : ∑ i, (b i : ℤ) * n i = w536022 := by
        rw [← w182151]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2, w694113]
    have hWs := (w179694 s hs0).1
    have hQ : ∏ i, Ξ i s ^ (-n i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (w301954 i)
    simp only [zpow_natCast] at hfac
    dsimp only
    have hu : (s - 1) ^ m ≠ 0 := pow_ne_zero _ hs1
    have hC : s ^ m * Complex.Gammaℝ s ^ w396723 * Complex.Gammaℝ (s + 1) ^ w536022 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ w240261) (pow_ne_zero _ w417284)) (pow_ne_zero _ w688451)
    rw [show (∏ i, Ξ i s ^ (n i).toNat) * W s / ((∏ i, Ξ i s ^ (-n i).toNat) * (s - 1) ^ m) =
        ((∏ i, Ξ i s ^ (n i).toNat) / ∏ i, Ξ i s ^ (-n i).toNat) * W s / (s - 1) ^ m by
      field_simp, hPQ, hfac, hWs]
    field_simp
  · intro hn s
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show (-n i).toNat = 0 by have := hn i; omega, pow_zero]

end w920300.w930170
