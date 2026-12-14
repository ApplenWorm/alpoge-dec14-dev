import P.M45309
import P.M40155

noncomputable section

namespace w439130.w705092.w541206.w676963

open v476208 (v174840)
open w823593 (w335791 w961126)
open v476208 (v174840)
open w823593 (w335791 w961126)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace w625728

variable {S K : Type} [CommRing S] [CommRing K] {g : ℕ}

theorem v748150 (ρ : S →+* K) (hρ : Function.Injective ρ) {x y : S⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : K⸨X⸩ => z.coeff n) h
  simpa using this

def v878620 (ρ : S →+* K) : S⸨X⸩ →+ K⸨X⸩ where
  toFun x := x.map ρ
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem map_smul' (ρ : S →+* K) (a : S) (x : S⸨X⸩) : (a • x).map ρ = ρ a • x.map ρ := by
  ext n
  simp [HahnSeries.coeff_smul]

theorem v987289 (ρ : S →+* K) (hρ : Function.Injective ρ) (b : ℕ → S) (F : ℕ → S⸨X⸩) :
    (∑ᶠ l, b l • F l).map ρ = ∑ᶠ l, ρ (b l) • (F l).map ρ := by
  have w990265 : (fun l => ρ (b l) • (F l).map ρ) = fun l => v878620 ρ (b l • F l) := by
    funext l
    simp [v878620, map_smul']
  rw [w990265]
  show v878620 ρ _ = _
  by_cases hfin : (Function.support fun l => b l • F l).Finite
  · exact (v878620 ρ).map_finsum hfin
  · have hs : (Function.support fun l => v878620 ρ (b l • F l)) =
        Function.support fun l => b l • F l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      constructor
      · intro h h0
        apply h
        rw [h0]
        exact map_zero _
      · intro h h0
        apply h
        apply v748150 ρ hρ
        rw [show (b l • F l).map ρ = v878620 ρ (b l • F l) from rfl, h0]
        exact (map_zero (v878620 ρ)).symm
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support (by rwa [hs])]
    exact map_zero _

theorem v478784 (w283160 : w589792) (ρ : S →+* K) (hρ : Function.Injective ρ) (C₀ : w569116 S g)
    (hC₀ : C₀.v225906) (w : S⸨X⸩) (hw : w.map ρ ∈ (C₀.map ρ).ring) : w ∈ C₀.ring := by
  have hB := w283160 S g C₀ hC₀
  have hV : (C₀.map ρ).v225906 := (hB.2.2.2.2.2.1 K ρ).1
  have h1 := ((w283160 K g (C₀.map ρ) hV).1 (w.map ρ)).1 hw
  refine (hB.1 w).2 (v748150 ρ hρ ?_)
  rw [v987289 ρ hρ]
  exact h1

theorem w350429 (hg : 0 < g) : 2 * g ∣ small g := by
  unfold small
  apply Nat.dvd_factorial (by omega)
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

end w625728

theorem w625728 : w720772 := by
  intro cells
  have cl := cells.w930249.w700253
  have w022064 := cells.w930249.root
  have w283160 := cells.w930249.w814691
  intro K _ g C D μ Φ hg hiso hD
  classical
  have hsymm : w575226 μ⁻¹ Φ.symm := (((cl K).2 μ).2 Φ hiso.1).1
  have w823851 : ∀ m < -((2 * g : ℕ) : ℤ),
      (HahnSeries.single (-((2 * g : ℕ) : ℤ)) (1 : K)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  have hz := hsymm (-((2 * g : ℕ) : ℤ)) _ w823851
  set z : K⸨X⸩ := Φ.symm (HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1) with w080598
  refine ⟨(Finset.range (2 * g + 1)).image (fun l : ℕ => z.coeff (-(l : ℤ))), ?_⟩
  intro S _ ρ C₀ D₀ μ₀ hρ hT w740289 hC₀ w341762 hC hD' hμ
  subst hC hD'
  have hB := w283160 S g C₀ hC₀
  have hBD := w283160 S g D₀ w341762
  have w553929 : (C₀.map ρ).v225906 := (hB.2.2.2.2.2.1 K ρ).1
  have w525093 : z ∈ (C₀.map ρ).ring := by
    have h1 : (D₀.map ρ).f (2 * g) ∈ (D₀.map ρ).ring := Algebra.subset_adjoin ⟨2 * g, rfl⟩
    rw [← hiso.2] at h1
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h1
    have hxe' : Φ x = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
      rw [← hD]
      simpa using hxe
    have : z = x := by
      rw [w080598, ← hxe', AlgEquiv.symm_apply_apply]
    rw [this]
    exact hx
  have w660186 : ∀ l : ℕ, z.coeff (-(l : ℤ)) ∈ Set.range ρ := by
    intro l
    by_cases hl : l ≤ 2 * g
    · exact hT (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩))
    · have h0 : z.coeff (-(l : ℤ)) = 0 := (hz.1 _ (by push_cast; omega))
      exact ⟨0, by rw [h0, map_zero]⟩
  let a : ℕ → S := fun l => (w660186 l).choose
  have ha : ∀ l, ρ (a l) = z.coeff (-(l : ℤ)) := fun l => (w660186 l).choose_spec
  let z₀ : S⸨X⸩ := ∑ᶠ l, a l • C₀.f l
  have w677888 : z₀.map ρ = z := by
    have w354342 := ((w283160 K g _ w553929).1 z).1 w525093
    calc z₀.map ρ = ∑ᶠ l, ρ (a l) • (C₀.f l).map ρ := w625728.v987289 ρ hρ _ _
      _ = ∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) • (C₀.map ρ).f l := by simp only [ha]; rfl
      _ = z := w354342.symm
  have w700271 : ∀ n, ρ (z₀.coeff n) = z.coeff n := by
    intro n
    rw [← w677888]
    simp
  have w154467 : z₀ ∈ C₀.ring :=
    w625728.v478784 w283160 ρ hρ C₀ hC₀ z₀ (by rw [w677888]; exact w525093)
  have w429789 : Units.map (ρ : S →* K) μ₀ = μ := Units.ext (by simpa using hμ)
  have w079759 : ρ ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) := by
    rw [← w429789, ← map_zpow]
    rfl
  have hunit :
      ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * ((μ⁻¹ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
  let y₀ : S⸨X⸩ := ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) • z₀
  have w276531 : ∀ n, ρ (y₀.coeff n) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * z.coeff n := by
    intro n
    simp only [y₀, HahnSeries.coeff_smul, smul_eq_mul, map_mul, w079759, w700271]
  have w295639 : w371391 (2 * g) y₀ := by
    constructor
    · apply hρ
      rw [w276531, hz.2, HahnSeries.coeff_single_same, mul_one, hunit, map_one]
    · intro n hn
      apply hρ
      rw [w276531, hz.1 n hn, mul_zero, map_zero]
  have h2g : IsUnit (((2 * g : ℕ)) : S) := by
    obtain ⟨c, hc⟩ := w625728.w350429 hg
    rw [hc, Nat.cast_mul] at w740289
    exact isUnit_of_mul_isUnit_left w740289
  obtain ⟨Ψ, ⟨hΨ, w124298⟩, -⟩ := w022064 S (2 * g) y₀ (by omega) h2g w295639
  obtain ⟨Λ, hΛ, w646187⟩ := ((cl S).2 μ₀).1
  have w946323 : w575226 μ₀ (Ψ.trans Λ) := by
    have := (((cl S).2 1).2 Ψ hΨ).2.1 μ₀ Λ hΛ
    rwa [one_mul] at this
  have w376894 : z₀ = (((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ)⁻¹ : Sˣ) : S) • y₀ := by
    simp only [y₀, smul_smul, Units.inv_mul, one_smul]
  have w275114 : (Ψ.trans Λ) z₀ = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [AlgEquiv.trans_apply, w376894, w825002, w124298, w825002]
    ext n
    rw [HahnSeries.coeff_smul, w646187, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      simp
    · simp
  obtain ⟨Φ', w763155, w312562⟩ := (((cl S).2 μ₀).2 (Ψ.trans Λ) w946323).2.2.1 K ρ
  rw [w429789] at w763155
  have w256827 : Φ' z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [← w677888, w312562, w275114]
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have w027037 : Φ z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [w080598, AlgEquiv.apply_symm_apply]
  obtain ⟨Λ', w827815, w936605⟩ := ((cl K).2 μ⁻¹).1
  have hA : w575226 1 (Φ.trans Λ') := by
    have := (((cl K).2 μ).2 Φ hiso.1).2.1 μ⁻¹ Λ' w827815
    rwa [mul_inv_cancel] at this
  have hA' : w575226 1 (Φ'.trans Λ') := by
    have := (((cl K).2 μ).2 Φ' w763155).2.1 μ⁻¹ Λ' w827815
    rwa [mul_inv_cancel] at this
  let w437723 : K⸨X⸩ := ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) • z
  have w360227 : w371391 (2 * g) w437723 := by
    constructor
    · simp only [w437723, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.2, HahnSeries.coeff_single_same, mul_one, hunit]
    · intro n hn
      simp only [w437723, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.1 n hn, mul_zero]
  have w178715 : IsUnit (((2 * g : ℕ)) : K) := by
    have := h2g.map ρ
    rwa [map_natCast] at this
  have w890153 : ∀ F : K⸨X⸩ ≃ₐ[K] K⸨X⸩, F z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 →
      (F.trans Λ') w437723 = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    intro F hF
    rw [AlgEquiv.trans_apply, w825002, hF, w825002]
    ext n
    rw [HahnSeries.coeff_smul, w936605, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      rw [smul_eq_mul, mul_one]
      exact hunit
    · simp
  obtain ⟨w306442, -, huniq⟩ := w022064 K (2 * g) w437723 (by omega) w178715 w360227
  have hAB : Φ.trans Λ' = Φ'.trans Λ' :=
    (huniq _ ⟨hA, w890153 Φ w027037⟩).trans (huniq _ ⟨hA', w890153 Φ' w256827⟩).symm
  have w076390 : Φ' = Φ := by
    refine AlgEquiv.ext fun x => ?_
    apply Λ'.injective
    have := congrArg (fun F : K⸨X⸩ ≃ₐ[K] K⸨X⸩ => F x) hAB
    simpa using this.symm
  refine ⟨Ψ.trans Λ, w946323, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    apply w625728.v478784 w283160 ρ hρ D₀ w341762
    show ((Ψ.trans Λ) x).map ρ ∈ _
    rw [← w312562, w076390, ← hiso.2]
    exact Subalgebra.mem_map.2 ⟨x.map ρ, (hB.2.2.2.2.2.1 K ρ).2.2.2.1 x hx, rfl⟩
  · intro hy
    refine Subalgebra.mem_map.2 ⟨(Ψ.trans Λ).symm y, ?_, by simp⟩
    apply w625728.v478784 w283160 ρ hρ C₀ hC₀
    have h1 : Φ (((Ψ.trans Λ).symm y).map ρ) = y.map ρ := by
      rw [← w076390, w312562, AlgEquiv.apply_symm_apply]
    have h2 : y.map ρ ∈ (C₀.map ρ).ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) := by
      rw [hiso.2]
      exact (hBD.2.2.2.2.2.1 K ρ).2.2.2.1 y hy
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h2
    have h3 : ((Ψ.trans Λ).symm y).map ρ = x := by
      apply Φ.injective
      rw [h1]
      simpa using hxe.symm
    rw [h3]
    exact hx

end w439130.w705092.w541206.w676963
