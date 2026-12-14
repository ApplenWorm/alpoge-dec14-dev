module
public import P.M16539
public import P.M99019

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w901816
open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

section Count
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem w382936 {x : L} (hx : x ≠ 0) :
    count L w (spanSingleton (𝓞 L)⁰ x) = w316878 w x := by
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ x
  have hd : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hn : n ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  have h : spanSingleton (𝓞 L)⁰ (IsLocalization.mk' L n d) =
      spanSingleton (𝓞 L)⁰ ((algebraMap (𝓞 L) L d)⁻¹) * ((Ideal.span {n} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, IsFractionRing.mk'_eq_div, div_eq_mul_inv,
      mul_comm]
  rw [count_well_defined L w (spanSingleton_ne_zero_iff.2 hx) h]
  unfold w316878
  rw [HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
    WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero, WithZero.log_exp, WithZero.log_exp]
  ring

theorem w232342 {I : FractionalIdeal (𝓞 L)⁰ L} {x : L} (hx : x ∈ I) (hx0 : x ≠ 0) :
    count L w I ≤ w316878 w x := by
  rw [← w382936 w hx0]
  exact count_mono L w (spanSingleton_ne_zero_iff.2 hx0) (spanSingleton_le_iff_mem.2 hx)

end Count

section Regular
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {O : Subalgebra (𝓞 L) K}

theorem w084006 {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : w620455 L O ω₁) (h₂ : w620455 L O ω₂) :
    w620455 L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem w123169 {x : K} {ω : ⋀[K]^g Ω[K⁄L]} (hx : x ∈ O) (h : w620455 L O ω) :
    w620455 L O (x • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => x * a j, f, fun j => ⟨mul_mem hx (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

end Regular

theorem w136065 : w994479 := by
  intro L K _ _ _ _ g ω I hI0 w307105 w
  classical
  by_contra hcon
  push_neg at hcon
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have w547309 : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have w632629 : I * W⁻¹ ≠ 0 := mul_ne_zero hI0 (inv_ne_zero w547309)
  have w911318 : count L w (I * W⁻¹) = count L w I - 1 := by
    rw [count_mul L w hI0 (inv_ne_zero w547309), count_inv, count_self]
    ring
  have hIJ : I ≤ I * W⁻¹ := by
    have h1 : (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ W⁻¹ := by
      simpa using inv_anti_mono w547309 one_ne_zero coeIdeal_le_one
    calc I = I * 1 := (mul_one I).symm
      _ ≤ I * W⁻¹ := mul_right_mono h1
  have w713276 : I * W⁻¹ ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [w911318] at this
    omega
  obtain ⟨c', w654618, w869813⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ w713276.symm)
  apply w869813
  have hmem : c' ∈ (I : Set L) := by
    rw [w307105]
    intro O w387345 hint
    by_cases hO : ∀ y ∈ W⁻¹, algebraMap L K y ∈ O
    · refine FractionalIdeal.mul_induction_on w654618 ?_ ?_
      · intro x hx y hy
        have hxI : x ∈ w170831 L (𝓞 L) ω := by
          rw [← w307105]
          exact hx
        rw [map_mul, mul_comm, mul_smul]
        exact w123169 (hO y hy) (hxI O w387345 hint)
      · intro a b ha hb
        rw [map_add, add_smul]
        exact w084006 ha hb
    · push_neg at hO
      obtain ⟨y, hy, w598112⟩ := hO
      have w448920 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
        have key := w398652.w968185 L w ((w109672 O w387345.1).comap (algebraMap L K))
          (fun r => hint r) (fun r hr x hx hrx => w598112 ?_)
        · exact fun c => key c
        · have hyr := (mem_inv_iff w547309).1 hy (r : L) ((mem_coeIdeal _).2 ⟨r, hr, rfl⟩)
          obtain ⟨s, hs⟩ := (mem_one_iff _).1 hyr
          have : y = (y * r) * x := by rw [mul_assoc, hrx, mul_one]
          rw [this, map_mul, ← hs]
          exact mul_mem (hint s) hx
      obtain ⟨w752463, w070039, hreg, hlt⟩ := hcon O w387345 w448920
      have w911698 : c' ≠ 0 := fun h => w869813 (h ▸ zero_mem _)
      have hle := w232342 w w654618 w911698
      have hq : algebraMap L K (c' / w752463) ∈ O := (w448920 _).2 ((v559863 w (div_ne_zero w911698 w070039)).2
        (by rw [div_eq_mul_inv, w273439 _ w911698 (inv_ne_zero w070039), w821658]; omega))
      have heq : algebraMap L K c' • ω = algebraMap L K (c' / w752463) • (algebraMap L K w752463 • ω) := by
        rw [smul_smul, ← map_mul, div_mul_cancel₀ _ w070039]
      rw [heq]
      exact w123169 hq hreg
  exact hmem

end w439130.w611278.w681870.w901816
