import P.M83199
import P.M82064
import P.M87403
import P.M57205
import P.M11553
import P.M85319

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w439130.w705092.w151119
open w541206 w719750 w564000 w824449











set_option maxHeartbeats 800000 in
theorem w934508 : w269008 := by
  intro w855606 w623581 w739387 gb w533946 fs inf pointed δ r ε B hδ hε0 w316566 w550723 F _ _ hF G x hG hs hx0
  obtain ⟨Δ, hΔ⟩ := w739387 δ (by omega)
  have w736210 : G ≠ 0 := by
    rintro rfl
    have := hs F (RingHom.id F) ![1, 0, 0] (by simp) (by simp)
    exact one_ne_zero (congrFun this 0)
  set w983202 : G.support → F := fun m => G.coeff m with w295084
  have w739744 : 0 ≤ Height.logHeight w983202 := Height.logHeight_nonneg _
  have w760782 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have w174466 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (4 : ℝ) ≤ ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have w387345 : (0 : ℝ) ≤ (small (w236986 δ) : ℝ) := Nat.cast_nonneg _
  by_cases hx : x = 0
  · subst hx
    rw [Height.logHeight_zero, mul_zero]
    have : (0 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (w236986 δ)) := by positivity
    positivity

  have w074095 : v080867 Δ G ≠ 0 := w658568 (by omega) hΔ G hG hs
  obtain ⟨X, ρ, w751357, hpc, w926297, w310617⟩ := pointed δ Δ hδ hΔ F G x hG hs hx0 hx
  have w895133 : ∀ f : AbsoluteValue F ℝ, ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) :=
    fun f => w018959 f G w736210
  choose mF w118301 w398352 using w895133
  set a : AbsoluteValue F ℝ → F := fun f => (G.coeff (mF f))⁻¹ with ha
  have hcF : ∀ f, G.coeff (mF f) ≠ 0 := fun f => MvPolynomial.mem_support_iff.mp (w118301 f)
  have w626808 : ∀ (f : AbsoluteValue F ℝ) m, f (a f * G.coeff m) ≤ 1 := by
    intro f m
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (w398352 f m) (f.nonneg _)
  set N : ℕ := 3 * (δ - 1) ^ 2 with hN
  set D : FinitePlace F → F := fun w => v080867 Δ (C (a w.1) * G) with w134855
  have hD : ∀ w, D w ≠ 0 := fun w => by
    simp only [w134855, w587709 hΔ]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hcF _))) w074095
  have w348618 : ∀ w : FinitePlace F, w (D w) ≤ 1 := fun w =>
    w157021 w.1 (fun s t => w.add_le s t) Δ _ fun m => by rw [coeff_C_mul]; exact w626808 w.1 m
  set g := w236986 δ with hg
  have w332802 : (small g : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  set S1 : Set (FinitePlace F) := {w | w (small g : F) ≠ 1} with w808527
  set w649985 : Set (FinitePlace F) := {w | w (D w) < 1} with w862787
  have hS1 : S1.Finite := FinitePlace.hasFiniteMulSupport w332802
  have hS2 : w649985.Finite := by
    have hU : (⋃ m ∈ (G.support : Set (Fin 3 →₀ ℕ)),
        Function.mulSupport fun w : FinitePlace F => w (G.coeff m)).Finite :=
      Set.Finite.biUnion G.support.finite_toSet fun m hm =>
        FinitePlace.hasFiniteMulSupport (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hm))
    refine ((FinitePlace.hasFiniteMulSupport w074095).union hU).subset ?_
    intro w hw
    by_contra h
    have h1 : w (v080867 Δ G) = 1 := by
      by_contra h'
      exact h (Or.inl h')
    have h2 : ∀ m ∈ G.support, w (G.coeff m) = 1 := fun m hm => by
      by_contra h'
      exact h (Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hm) h'))
    have w350689 : w (a w.1) = 1 := by
      change w.1 (G.coeff (mF w.1))⁻¹ = 1
      rw [map_inv₀]
      have := h2 _ (w118301 w.1)
      change w.1 _ = 1 at this
      rw [this, inv_one]
    have : w (D w) = 1 := by
      change w.1 (v080867 Δ (C (a w.1) * G)) = 1
      rw [w587709 hΔ, map_mul, map_pow]
      change w (a w.1) ^ _ * w (v080867 Δ G) = 1
      rw [w350689, h1, one_pow, one_mul]
    exact (ne_of_lt hw) this
  set S := (hS1.union hS2).toFinset with w677583
  have w613251 : ∀ w ∉ S, w060234 g (v110816 X) w.1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hw
    refine w926297 w (a w.1) (not_not.mp hw.1) (fun m => w626808 w.1 m) ?_
    exact le_antisymm (w348618 w) (not_lt.mp hw.2)
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, w760883, hsum⟩ := w550723 F hF (v110816 X) S hpc w613251

  set φ : F →+* E := algebraMap F E with w121837
  have hφ : Function.Injective φ := φ.injective
  set w274113 : Fin 3 → E := φ ∘ x with w833017
  have hxE : w274113 ≠ 0 := fun h => hx (funext fun i => hφ ((congrFun h i).trans (map_zero φ).symm))
  set w269027 : G.support → E := φ ∘ w983202 with w089918
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty] : G.support ≠ ∅)
  have w090448 : w269027 ≠ 0 := fun h => (MvPolynomial.mem_support_iff.mp hm0)
    (hφ ((congrFun h ⟨m0, hm0⟩).trans (map_zero φ).symm))
  set w873201 := ρ.coeff 0 with w967213
  have w401770 : w873201 ≠ 0 := w751357.2.2.2.1.ne_zero
  set w686077 := map φ G with w866226
  have hGE : w686077.IsHomogeneous δ := hG.map φ
  have w036893 : w209013 w686077 := w292349 φ G hs
  have w760017 : ∀ m, w686077.coeff m = φ (G.coeff m) := fun m => coeff_map φ G m
  have w183938 : ∀ t : E, v080867 Δ (C t * w686077) = t ^ N * φ (v080867 Δ G) := fun t => by
    rw [w587709 hΔ, w866226, w319597]
  set lx : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ i, f (w274113 i)) with w246520
  set w553964 : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ m, f (w269027 m)) with hlg
  set w627752 : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ (v080867 Δ G))) with w970660
  set lR : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ w873201)) with w633280
  set b : AbsoluteValue E ℝ → ℝ := fun f => N * w553964 f - w627752 f with hb
  have w006910 : ∀ f : AbsoluteValue E ℝ, 0 < ⨆ i, f (w274113 i) := fun f => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxE
    exact lt_of_lt_of_le (f.pos hj) (le_ciSup (f := fun i => f (w274113 i)) (Set.finite_range _).bddAbove j)
  have w424746 : ((δ - 3 : ℕ) : ℝ) = (δ : ℝ) - 3 := by rw [Nat.cast_sub hδ]; norm_num
  have w751008 : (N : ℝ) = 3 * ((δ : ℝ) - 1) ^ 2 := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ δ)]; ring
  have w142245 : ∀ (f : AbsoluteValue E ℝ) (m₀ : Fin 3 →₀ ℕ), m₀ ∈ G.support →
      (∀ m, f (φ (G.coeff m)) ≤ f (φ (G.coeff m₀))) → (⨆ m, f (w269027 m)) = f (φ (G.coeff m₀)) := by
    intro f m₀ hm₀ hmax
    have : Nonempty G.support := ⟨⟨m₀, hm₀⟩⟩
    exact le_antisymm (ciSup_le fun m => hmax m) (le_ciSup (f := fun m : G.support => f (w269027 m))
      (Set.finite_range _).bddAbove ⟨m₀, hm₀⟩)

  set C₁ : ℝ := (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 with hC₁
  have hinf : ∀ v : InfinitePlace E, ((δ : ℝ) - 3) * lx v.1 + Real.log (v (μ v)) + lR v.1 + w553964 v.1 ≤
      b v.1 / 2 + Real.log C₁ / 2 ∧ -b v.1 ≤ Real.log (2 ^ (3 * δ) ^ 5) := by
    intro v
    obtain ⟨ι, hι⟩ := hμ v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', w694965, hy1, w922698, w072924, w925840, hc, w562137, hH, w837062, w713276, heq⟩ :=
      w310617 E v.1 ι (μ v) hι
    have w281757 : w686077 ≠ 0 := fun h => w736210 (map_injective φ hφ (by rw [← w866226, h, map_zero]))
    obtain ⟨mv, w495259, w378705⟩ := w018959 v.1 w686077 w281757
    have w144612 : w686077.coeff mv ≠ 0 := MvPolynomial.mem_support_iff.mp w495259
    have w293571 : mv ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      exact w144612 (by rw [w760017, h, map_zero])
    have w700477 := w326271.w541559 hδ hΔ gb inf v w686077 hGE w036893 (w686077.coeff mv)⁻¹
      (inv_ne_zero w144612) (fun m => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (w378705 m) (v.1.nonneg _))
      w274113 hxE X' ρ' c y z n H H' hb' hy1 w922698 w072924 w925840 hc w562137 hH w837062 w713276 heq
    rw [w183938, map_mul, map_pow] at w700477
    have hμ0 : μ v ≠ 0 := hι.1
    have w671926 : 0 < v (w686077.coeff mv) := v.pos_iff.mpr w144612
    have hA : 0 < v (w686077.coeff mv)⁻¹ := v.pos_iff.mpr (inv_ne_zero w144612)
    have hV : 0 < v (φ (v080867 Δ G)) := v.pos_iff.mpr ((map_ne_zero φ).mpr w074095)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [w694965]; exact v.pos_iff.mpr (mul_ne_zero hμ0 ((map_ne_zero φ).mpr w401770))
    have w464893 : Real.log (v (ρ'.coeff 0)) = Real.log (v (μ v)) + lR v.1 := by
      rw [w694965, map_mul, Real.log_mul (v.pos_iff.mpr hμ0).ne' (v.pos_iff.mpr ((map_ne_zero φ).mpr w401770)).ne']
      rfl
    have hsup : (⨆ m, v.1 (w269027 m)) = v (w686077.coeff mv) := by
      rw [w142245 v.1 mv w293571 fun m => by rw [← w760017, ← w760017]; exact w378705 m, w760017]
      rfl
    have hlg : w553964 v.1 = -Real.log (v (w686077.coeff mv)⁻¹) := by
      rw [map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have hlb := w155355 (δ - 3) N (w006910 v.1) hP hA hV w700477.2
    have w113627 := Real.log_le_log (by positivity) w700477.1
    rw [Real.log_mul (by positivity) hV.ne', Real.log_pow] at w113627
    rw [w424746] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (w274113 i)) := rfl
    have e2 : w627752 v.1 = Real.log (v (φ (v080867 Δ G))) := rfl
    have w694113 : b v.1 = N * w553964 v.1 - w627752 v.1 := rfl
    have w574061 : Real.log C₁ = Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) := rfl
    have w727708 : b v.1 = -(N * Real.log (v (w686077.coeff mv)⁻¹)) - w627752 v.1 := by rw [w694113, hlg]; ring
    rw [e1, w727708, w574061, hlg, e2]
    constructor <;> linarith
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ v746865.v834982 E {w} := by
    intro v
    have : v ∈ v746865.v834982 E (Set.univ : Set (FinitePlace F)) := by rw [(w623581.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := this
    exact ⟨w, w, rfl, hw⟩
  have w592256 := (w623581.2.2.1 F E).2.2
  set q : FinitePlace E → ℝ := fun v => ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + w553964 v.1 with hq
  set w528889 : FinitePlace E → ℝ := fun v => b v.1 with hbF
  have w494443 : ∀ w v, v ∈ v746865.v834982 E {w} → w528889 v = -Real.log (v (φ (D w))) ∧
      q v ≤ -Real.log (v (φ (D w))) / 2 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0) := by
    intro w v w573381
    obtain ⟨ι, hι⟩ := hν v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', w694965, hy1, w922698, w072924, w925840, hc, w562137, hH, w837062, w713276, heq⟩ :=
      w310617 E v.1 ι (ν v) hι
    have w700477 := w512191.w603808 hδ hΔ w623581 fs w533946 w v w573381 G hG hs (a w.1) (w626808 w.1)
      w274113 hxE X' ρ' c y z hb' hc w562137 w072924 w925840
    have hc0 : φ (G.coeff (mF w.1)) ≠ 0 := (map_ne_zero φ).mpr (hcF _)
    have hpos : 0 < v (φ (G.coeff (mF w.1))) := FinitePlace.pos_iff.mpr hc0
    have w213830 : ∀ m, v (φ (G.coeff m)) ≤ v (φ (G.coeff (mF w.1))) := fun m => by
      have h1 := ((w592256 w v w573381 (a w.1 * G.coeff m)).1).mpr (w626808 w.1 m)
      rw [map_mul, map_mul, map_inv₀, map_inv₀] at h1
      rwa [inv_mul_le_one₀ hpos] at h1
    have hsup : (⨆ m, v.1 (w269027 m)) = v (φ (G.coeff (mF w.1))) := w142245 v.1 (mF w.1) (w118301 w.1) w213830
    have hA : 0 < v (φ (a w.1)) := by rw [map_inv₀, map_inv₀]; exact inv_pos.mpr hpos
    have hlg : w553964 v.1 = -Real.log (v (φ (a w.1))) := by
      rw [map_inv₀, map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have w221587 : ν v ≠ 0 := hι.1
    have hV : 0 < v (φ (v080867 Δ G)) := FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr w074095)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [w694965]; exact FinitePlace.pos_iff.mpr (mul_ne_zero w221587 ((map_ne_zero φ).mpr w401770))
    have w464893 : Real.log (v (ρ'.coeff 0)) = Real.log (v (ν v)) + lR v.1 := by
      rw [w694965, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr w221587).ne'
        (FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr w401770)).ne']
      rfl
    have w675665 : v (φ (D w)) = v (φ (a w.1)) ^ N * v (φ (v080867 Δ G)) := by
      change v (φ (v080867 Δ (C (a w.1) * G))) = _
      rw [w587709 hΔ, map_mul, map_pow, map_mul, map_pow]
    have w411025 : Real.log (v (φ (D w))) = N * Real.log (v (φ (a w.1))) + Real.log (v (φ (v080867 Δ G))) := by
      rw [w675665, Real.log_mul (by positivity) hV.ne', Real.log_pow]
    have h1 := w700477.1
    rw [show v (algebraMap F E (v080867 Δ (C (a w.1) * G))) = v (φ (a w.1)) ^ N * v (φ (v080867 Δ G)) from w675665] at h1
    have hlb := w155355 (C := 1) (δ - 3) N (w006910 v.1) hP hA hV h1
    rw [w424746, Real.log_one] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (w274113 i)) := rfl
    have e2 : w627752 v.1 = Real.log (v (φ (v080867 Δ G))) := rfl
    have w694113 : w528889 v = N * w553964 v.1 - w627752 v.1 := rfl
    have w033666 : q v = ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + w553964 v.1 := rfl
    refine ⟨by rw [w694113, w411025, hlg, e2]; ring, by rw [w033666, w411025, e1, hlg]; linarith, fun w344415 => ?_⟩
    have w062400 := w466648 (δ - 3) (w006910 v.1) hP hA (w700477.2 w344415)
    rw [w424746] at w062400
    rw [w033666, e1, hlg]
    linarith

  have w499485 : φ w873201 ≠ 0 := (map_ne_zero φ).mpr w401770
  have w788560 : φ (v080867 Δ G) ≠ 0 := (map_ne_zero φ).mpr w074095
  have hsx : (Function.support fun v : FinitePlace E => lx v.1).Finite := w472103 w274113 hxE
  have hsg : (Function.support fun v : FinitePlace E => w553964 v.1).Finite := w472103 w269027 w090448
  have w109850 : (Function.support fun v : FinitePlace E => Real.log (v (ν v))).Finite :=
    w760883.subset fun v w573381 h1 => w573381 (by show Real.log (v (ν v)) = 0; rw [show v (ν v) = 1 from h1, Real.log_one])
  have w048101 : (Function.support fun v : FinitePlace E => lR v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport w499485).subset fun v w573381 h1 =>
      w573381 (by change Real.log (v (φ w873201)) = 0; rw [show v (φ w873201) = 1 from h1, Real.log_one])
  have w599326 : (Function.support fun v : FinitePlace E => w627752 v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport w788560).subset fun v w573381 h1 =>
      w573381 (by change Real.log (v (φ (v080867 Δ G))) = 0; rw [show v (φ (v080867 Δ G)) = 1 from h1, Real.log_one])
  have w998828 : (Function.support fun v : FinitePlace E => ((δ : ℝ) - 3) * lx v.1).Finite :=
    hsx.subset (Function.support_mul_subset_right _ _)
  have w126464 : (Function.support fun v : FinitePlace E => (N : ℝ) * w553964 v.1).Finite :=
    hsg.subset (Function.support_mul_subset_right _ _)
  have w447202 := (w998828.union w109850).subset (Function.support_add _ _)
  have w543358 := (w447202.union w048101).subset (Function.support_add _ _)
  have hsq : (Function.support q).Finite := (w543358.union hsg).subset (Function.support_add _ _)
  have w718680 : (Function.support w528889).Finite := (w126464.union w599326).subset (Function.support_sub _ _)
  have w205586 : ∑ᶠ v, q v = ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 + ∑ᶠ v : FinitePlace E, Real.log (v (ν v)) +
      ∑ᶠ v : FinitePlace E, lR v.1 + ∑ᶠ v : FinitePlace E, w553964 v.1 := by
    rw [mul_finsum, ← finsum_add_distrib w998828 w109850, ← finsum_add_distrib w447202 w048101, ← finsum_add_distrib w543358 hsg]
  have w172889 : ∑ᶠ v, w528889 v = N * ∑ᶠ v : FinitePlace E, w553964 v.1 - ∑ᶠ v : FinitePlace E, w627752 v.1 := by
    rw [mul_finsum, ← finsum_sub_distrib w126464 w599326]
  have hacc := w203477 w623581 q w528889 hsq w718680 D hD w348618 hS2 (fun w v w573381 => (w494443 w v w573381).1)
    (fun w v w573381 => (w494443 w v w573381).2.1) (fun w v w573381 => (w494443 w v w573381).2.2) ε hε0
  set w529675 := ∑ v : InfinitePlace E, (v.mult : ℝ) * lx v.1
  set w387077 := ∑ v : InfinitePlace E, (v.mult : ℝ) * w553964 v.1
  set w707501 := ∑ v : InfinitePlace E, (v.mult : ℝ) * w627752 v.1
  set IR := ∑ v : InfinitePlace E, (v.mult : ℝ) * lR v.1
  set w159608 := ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))
  set T := ∑ v : InfinitePlace E, (v.mult : ℝ) * b v.1
  set L := Real.log (2 ^ (3 * δ) ^ 5 : ℝ)
  have w049095 : (∑ v : InfinitePlace E, (v.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hT : T = N * w387077 - w707501 := by
    simp only [T, w387077, w707501, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hb]; ring
  have w307376 : -(finrank ℚ E * L) ≤ T := by
    rw [← w049095, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => by nlinarith [(hinf v).2, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hIq : ((δ : ℝ) - 3) * w529675 + w159608 + IR + w387077 ≤ T / 2 + finrank ℚ E * (Real.log C₁ / 2) := by
    rw [← w049095, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    nlinarith [(hinf v).1, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hhx : Height.logHeight w274113 = w529675 + ∑ᶠ v : FinitePlace E, lx v.1 := w142139 w274113 hxE
  have w922449 : Height.logHeight w269027 = w387077 + ∑ᶠ v : FinitePlace E, w553964 v.1 := w142139 w269027 w090448
  have w718960 : IR + ∑ᶠ v : FinitePlace E, lR v.1 = 0 := w320726 (φ w873201) w499485
  have w105227 : w707501 + ∑ᶠ v : FinitePlace E, w627752 v.1 = 0 := w320726 (φ (v080867 Δ G)) w788560
  have hex : Height.logHeight w274113 = finrank F E * Height.logHeight x := w855606 F E (Fin 3) x
  have w135836 : Height.logHeight w269027 = finrank F E * Height.logHeight w983202 := w855606 F E G.support w983202

  set w649769 : ℝ := (finrank F E : ℝ) with w103465
  set w506766 : ℝ := (finrank ℚ F : ℝ) with w418463
  set w544493 : ℝ := (finrank ℚ E : ℝ) with w177687
  have w498074 : w544493 = w506766 * w649769 := by
    rw [w177687, w418463, w103465, ← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have w693486 : 0 < w649769 := by rw [w103465]; exact_mod_cast Module.finrank_pos
  set ld := Real.log |(NumberField.discr F : ℝ)| with w547724
  set pS := w563039 ((S : Set (FinitePlace F))) with w471071
  set w477871 := w563039 S1 with w609101
  set w831307 := w563039 {w : FinitePlace F | w (D w) < 1} with w327909
  have hSc : ((S : Set (FinitePlace F))) = S1 ∪ w649985 := Set.Finite.coe_toFinset _
  have hpS : pS ≤ w477871 + w831307 := by
    have hU := w297413 w623581 hS1 hS2
    rw [w471071, hSc]
    exact hU
  have w196956 : w477871 ≤ w506766 * Real.log (small g) := w469591 (small g) (Nat.factorial_pos _)
  have w831899 : ∑ᶠ v, w528889 v = N * Height.logHeight w269027 - T := by
    rw [w172889, w922449, hT]; linear_combination (-1 : ℝ) * w105227
  rw [w831899] at hacc
  have h3 : ((δ : ℝ) - 3) * Height.logHeight w274113 = ((δ : ℝ) - 3) * w529675 + ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 := by
    rw [hhx, mul_add]
  have hY : ((δ : ℝ) - 3) * Height.logHeight w274113 + Height.logHeight w269027 ≤ T / 2 + w544493 * (Real.log C₁ / 2) +
      (1 + ε) * (N * Height.logHeight w269027 - T) - w649769 * (1 + ε) * w831307 + w649769 * ((1 + ε) * (pS + ld) + B) := by
    linarith [hIq, hacc, hsum, w718960, w205586, w922449, h3]
  set Z : ℝ := (1 + ε) * N * Height.logHeight w983202 + w506766 * ((1 / 2 + ε) * L + Real.log C₁ / 2) +
    (1 + ε) * (w506766 * Real.log (small g) + ld) + B with w512847
  have key : w649769 * (((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight w983202) ≤ w649769 * Z := by
    have w047994 := mul_le_mul_of_nonneg_left w307376 (by positivity : (0 : ℝ) ≤ 1 / 2 + ε)
    have w260135 := mul_le_mul_of_nonneg_left hpS (by positivity : (0 : ℝ) ≤ w649769 * (1 + ε))
    have w645496 := mul_le_mul_of_nonneg_left w196956 (by positivity : (0 : ℝ) ≤ w649769 * (1 + ε))
    rw [hex, w135836, w498074] at hY
    rw [w498074] at w047994
    rw [w512847]
    ring_nf at hY w047994 w260135 w645496 ⊢
    linarith
  have h1 : ((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight w983202 ≤ Z := le_of_mul_le_mul_left key w693486

  have w808078 : (1 : ℝ) ≤ (small g : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have w966196 : w506766 ≤ r := by rw [w418463]; exact_mod_cast hF
  rw [w512847, w751008] at h1
  exact w575994 δ r hδ ε B hε0 w316566 (small g) w808078 _ _ ld w506766 w760782 (by positivity) w966196 h1

end w439130.w705092.w151119
