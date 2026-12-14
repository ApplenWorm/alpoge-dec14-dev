module

public import P.M51632
public import P.M98843
public import P.M28332
public import P.M56779
public import P.M64011
public import P.M24581

@[expose] public section

namespace w920300.w930170

open NumberField Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w685711 (hH : w632576) (hR : w590000) (w512847 : w230043)
    (w051453 : w883580.w697485) (w572634 : w986403) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (w826622 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ w684373 ψ * Complex.exp (w258296 (w780900 H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) (a b : ℕ)
    (ha : (a : ℂ) = (w780900 H ψ 1 + w780900 H ψ τ) / 2)
    (hb : (b : ℂ) = (w780900 H ψ 1 - w780900 H ψ τ) / 2) (Ξ : ℂ → ℂ) (w943557 : Differentiable ℂ Ξ)
    (w739778 : ∀ s : ℂ, 0 < s.re → Ξ s = s ^ w684373 ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s) :
    ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ s ≠ 0 := by
  intro s hs
  classical
  have hfin : ψ ^ Nat.card H = 1 := by
    refine MonoidHom.ext fun h => ?_
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]
  have hn : 0 < orderOf ψ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, hfin⟩)
  have hcont := fun j : ℕ => w201118 hH hR H (ψ ^ j)
  choose w442744 w504469 w580931 _ using hcont
  have hxi := fun j : ℕ => w112399 hH hR H (ψ ^ j) (w442744 j) (w504469 j) (w580931 j) φ τ hτ
  choose w934057 w723868 haj hbj w589007 w921471 w019432 using hxi
  obtain ⟨M', w768789, iN, w354342, hA', hB'⟩ :=
    w243745.w890971 hR (ψ.ker.map H.subtype) φ τ hτ
  obtain ⟨w005195, w474137, w592570, w681963⟩ := w512847 M'
  have hnz := w243745.w735834 M' (w051453 M') w005195 w474137 w592570 w681963
  have hP1 : ∀ g, ∑ j ∈ Finset.range (orderOf ψ), w780900 H (ψ ^ j) g =
      w780900 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ) g :=
    fun g => w572634 _ H ψ g
  have w828175 : ∑ j ∈ Finset.range (orderOf ψ), w684373 (ψ ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [w684373]
    · intro j hj hj0
      simp only [w684373, if_neg (pow_ne_one_of_lt_orderOf hj0 (Finset.mem_range.mp hj))]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  have w959942 : ∑ j ∈ Finset.range (orderOf ψ), w934057 j = InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), w934057 j : ℕ) : ℂ) =
        ((InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hA', Nat.cast_sum]
      simp only [haj, ← Finset.sum_div, Finset.sum_add_distrib, hP1]
    exact_mod_cast h
  have w662413 : ∑ j ∈ Finset.range (orderOf ψ), w723868 j = InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), w723868 j : ℕ) : ℂ) = ((InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hB', Nat.cast_sum]
      simp only [hbj, ← Finset.sum_div, Finset.sum_sub_distrib, hP1]
    exact_mod_cast h
  have w728137 : ∀ z : ℂ, 1 < z.re → ∏ j ∈ Finset.range (orderOf ψ), w589007 j z =
      z * (z - 1) * Gammaℝ z ^ InfinitePlace.nrRealPlaces M' * Gammaℂ z ^ InfinitePlace.nrComplexPlaces M' *
        dedekindZeta M' z := by
    intro z hz
    have w333658 : 0 < z.re := by linarith
    rw [Finset.prod_congr rfl (fun j _ => w019432 j z w333658)]
    simp only [w580931 _ z hz, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← Complex.exp_sum]
    have w463900 : ∑ j ∈ Finset.range (orderOf ψ), w258296 (w780900 H (ψ ^ j)) z =
        w258296 (w780900 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ)) z := by
      have := v335278.w178134 (Finset.range (orderOf ψ)) (fun _ => (1 : ℂ))
        (fun j => w780900 H (ψ ^ j)) hz
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext g
      exact hP1 g
    rw [w828175, w959942, w662413, w463900, w354342 z hz, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_pow,
      pow_add]
    ring
  have w579870 : ((|(discr M' : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero M')))
  have w513159 : Differentiable ℂ (fun z => ∏ j ∈ Finset.range (orderOf ψ), w589007 j z) :=
    by
      have h := Differentiable.finset_prod (u := Finset.range (orderOf ψ)) (fun j _ => w921471 j)
      convert h using 1
      funext z
      exact (Finset.prod_apply z _ _).symm
  have w779249 : Differentiable ℂ (fun z => (∏ j ∈ Finset.range (orderOf ψ), w589007 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) :=
    w513159.mul ((differentiable_const _).mul (differentiable_id.div_const 2)).cexp
  have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have w453590 : (fun z => (∏ j ∈ Finset.range (orderOf ψ), w589007 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) = w005195 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => w779249.analyticAt z)
      (fun z _ => w474137.analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    beta_reduce
    rw [w681963 z hz', w728137 z hz', Complex.cpow_def_of_ne_zero w579870]
    ring
  have hPs : ∏ j ∈ Finset.range (orderOf ψ), w589007 j s ≠ 0 := by
    intro h0
    apply hnz s hs
    rw [← congrFun w453590 s]
    simp only [h0, zero_mul]
  obtain ⟨w271445, hj0⟩ : ∃ w271445, w271445 = 1 % orderOf ψ := ⟨_, rfl⟩
  have w304019 : w271445 ∈ Finset.range (orderOf ψ) := by
    rw [hj0]; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have w241779 : ψ ^ w271445 = ψ := by rw [hj0, pow_mod_orderOf, pow_one]
  have w993585 : w589007 w271445 s ≠ 0 := Finset.prod_ne_zero_iff.mp hPs w271445 w304019
  have w562902 : w934057 w271445 = a := by
    have h := haj w271445
    rw [w241779, ← ha] at h
    exact_mod_cast h
  have w155652 : w723868 w271445 = b := by
    have h := hbj w271445
    rw [w241779, ← hb] at h
    exact_mod_cast h
  have w214820 : Ξ = w589007 w271445 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => w943557.analyticAt z)
      (fun z _ => (w921471 w271445).analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    rw [w739778 z (by linarith), w019432 w271445 z (by linarith), w826622 z hz', w580931 w271445 z hz', w241779, w562902, w155652]
  rw [w214820]
  exact w993585

end w920300.w930170
