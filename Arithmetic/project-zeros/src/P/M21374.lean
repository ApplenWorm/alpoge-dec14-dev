module

public import P.M82919
public import P.M40476
public import P.M88355
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace w920300.v335278.w334899

open NumberField IsDedekindDomain

theorem w980701 {K : Type} [Field K] [NumberField K] {w : HeightOneSpectrum (𝓞 K)}
    {v v' : HeightOneSpectrum (𝓞 ℚ)}
    (h : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal)
    (h' : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v'.asIdeal) : v = v' :=
  HeightOneSpectrum.ext (h.symm.trans h')

theorem w248737 {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (p : HeightOneSpectrum (𝓞 ℚ)) (h : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm p.asIdeal ^ f := by
  haveI : w.asIdeal.LiesOver p.asIdeal := ⟨h.symm⟩
  have hN := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal p.asIdeal p.isPrime p.ne_bot
  refine ⟨_, ?_, hN⟩
  rcases Nat.eq_zero_or_pos (p.asIdeal.inertiaDeg' w.asIdeal) with h0 | h0
  · have h2 := w411799 w
    rw [hN, h0, pow_zero] at h2
    omega
  · exact h0

theorem w431042 (a b j n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a ^ (j + 1) = b ^ (n + 1))
    (x s : ℂ) :
    ((n + 1 : ℕ) : ℂ) * (x / ((j + 1 : ℕ) : ℂ)) * Complex.log (b : ℂ) *
        (b : ℂ) ^ (-(((n : ℂ) + 1) * s)) =
      x * Complex.log (a : ℂ) * (a : ℂ) ^ (-(((j : ℂ) + 1) * s)) := by
  have hR : ((j : ℝ) + 1) * Real.log a = ((n : ℝ) + 1) * Real.log b := by
    have h := congrArg (fun m : ℕ => Real.log (m : ℝ)) hab
    simp only [Nat.cast_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have w463900 : ((j : ℂ) + 1) * Complex.log (a : ℂ) = ((n : ℂ) + 1) * Complex.log (b : ℂ) := by
    rw [← Complex.ofReal_natCast a, ← Complex.ofReal_natCast b,
      ← Complex.ofReal_log (Nat.cast_nonneg a), ← Complex.ofReal_log (Nat.cast_nonneg b)]
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) hR
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have w055743 : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero w055743]
  have w354342 : Complex.log (b : ℂ) * (-(((n : ℂ) + 1) * s)) =
      Complex.log (a : ℂ) * (-(((j : ℂ) + 1) * s)) := by
    linear_combination s * w463900
  rw [w354342]
  push_cast
  have hla : Complex.log (a : ℂ) = ((n : ℂ) + 1) * Complex.log (b : ℂ) / ((j : ℂ) + 1) := by
    rw [eq_div_iff hj]
    linear_combination w463900
  rw [hla]
  field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

open scoped Classical in
theorem w462883 {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (B : Set (HeightOneSpectrum (𝓞 ℚ))) {s t : ℂ}
    (ht : HasSum (fun w685206 : HeightOneSpectrum (𝓞 K) × ℕ =>
      if ∃ v ∈ B, w685206.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then
        w008144 φ w685206.1 (w685206.2 + 1) * Complex.log (Ideal.absNorm w685206.1.asIdeal : ℂ) *
          (Ideal.absNorm w685206.1.asIdeal : ℂ) ^ (-(((w685206.2 : ℂ) + 1) * s))
      else 0) t) :
    HasSum (fun vj : HeightOneSpectrum (𝓞 ℚ) × ℕ =>
      if vj.1 ∈ B then
        w008144 (K := ℚ) (w376962 (w229611 K M) (w303974 φ)) vj.1 (vj.2 + 1) *
          Complex.log (Ideal.absNorm vj.1.asIdeal : ℂ) *
          (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s))
      else 0) t := by
  rcases isEmpty_or_nonempty (HeightOneSpectrum (𝓞 ℚ)) with hE | w713276
  · have h0 : t = 0 := by
      refine ht.unique ?_
      convert hasSum_zero with w685206
      rw [if_neg]
      rintro ⟨v, _, _⟩
      exact hE.false v
    rw [h0]
    exact hasSum_empty
  let p0 : HeightOneSpectrum (𝓞 ℚ) := Classical.arbitrary _
  let π : HeightOneSpectrum (𝓞 K) × ℕ → HeightOneSpectrum (𝓞 ℚ) × ℕ := fun w685206 =>
    if h : ∃ v : HeightOneSpectrum (𝓞 ℚ), w685206.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal
    then (h.choose, Nat.log (Ideal.absNorm h.choose.asIdeal) (Ideal.absNorm w685206.1.asIdeal ^ (w685206.2 + 1)) - 1)
    else (p0, 0)
  have key := ht.tsum_fiberwise π
  convert key using 1
  funext c
  obtain ⟨p, n⟩ := c
  dsimp only
  have hp2 : 2 ≤ Ideal.absNorm p.asIdeal := w411799 p
  let F' : Set (HeightOneSpectrum (𝓞 K) × ℕ) := {b |
    b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧
      Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm p.asIdeal ^ (n + 1)}
  have w347809 : ∀ b ∈ F', π b = (p, n) := by
    rintro ⟨w, j⟩ ⟨hwp, hN⟩
    have h : ∃ v : HeightOneSpectrum (𝓞 ℚ),
        w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal := ⟨p, hwp⟩
    have hc : h.choose = p := w980701 h.choose_spec hwp
    simp only [π, dif_pos h, hc]
    rw [hN, Nat.log_pow (by omega)]
    simp
  have hB1 : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ, π b = (p, n) → ∀ v : HeightOneSpectrum (𝓞 ℚ),
      b.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal → b ∈ F' := by
    rintro ⟨w, j⟩ hπ v w573381
    have h : ∃ v : HeightOneSpectrum (𝓞 ℚ),
        w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal := ⟨v, w573381⟩
    simp only [π, dif_pos h, Prod.mk.injEq] at hπ
    obtain ⟨hc, hn⟩ := hπ
    have hwp : w.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
      rw [← hc]
      exact h.choose_spec
    obtain ⟨f, hf1, hf⟩ := w248737 w p hwp
    rw [hc, hf, ← pow_mul, Nat.log_pow (by omega)] at hn
    refine ⟨hwp, ?_⟩
    dsimp only
    rw [hf, ← pow_mul]
    congr 1
    have : 1 ≤ f * (j + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hfin : F'.Finite := by
    have hA := w669268 (K := K) (Set.finite_singleton p)
    refine (hA.prod (Set.finite_Iio (n + 1))).subset ?_
    rintro ⟨w, j⟩ ⟨hwp, hN⟩
    refine ⟨⟨p, rfl, hwp⟩, ?_⟩
    obtain ⟨f, hf1, hf⟩ := w248737 w p hwp
    dsimp only at hN
    rw [hf, ← pow_mul] at hN
    have := Nat.pow_right_injective hp2 hN
    simp only [Set.mem_Iio]
    nlinarith
  let T : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun w685206 =>
    w008144 φ w685206.1 (w685206.2 + 1) * Complex.log (Ideal.absNorm w685206.1.asIdeal : ℂ) *
      (Ideal.absNorm w685206.1.asIdeal : ℂ) ^ (-(((w685206.2 : ℂ) + 1) * s))
  have hind : ∀ b : HeightOneSpectrum (𝓞 K) × ℕ,
      Set.indicator (π ⁻¹' {(p, n)}) (fun w685206 : HeightOneSpectrum (𝓞 K) × ℕ =>
        if ∃ v ∈ B, w685206.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then T w685206 else 0) b =
      Set.indicator F' (fun w685206 => if p ∈ B then T w685206 else 0) b := by
    intro b
    by_cases hb : b ∈ F'
    · have w398812 : b ∈ π ⁻¹' {(p, n)} := Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (w347809 b hb))
      rw [Set.indicator_of_mem w398812, Set.indicator_of_mem hb]
      by_cases w386718 : p ∈ B
      · rw [if_pos ⟨p, w386718, hb.1⟩, if_pos w386718]
      · rw [if_neg w386718, if_neg]
        rintro ⟨v, w847921, w573381⟩
        rw [w980701 w573381 hb.1] at w847921
        exact w386718 w847921
    · rw [Set.indicator_of_notMem hb]
      by_cases w398812 : b ∈ π ⁻¹' {(p, n)}
      · rw [Set.indicator_of_mem w398812, if_neg]
        rintro ⟨v, _, w573381⟩
        exact hb (hB1 b w398812 v w573381)
      · exact Set.indicator_of_notMem w398812 _
  symm
  refine ((tsum_subtype (π ⁻¹' {(p, n)}) (fun w685206 : HeightOneSpectrum (𝓞 K) × ℕ =>
    if ∃ v ∈ B, w685206.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = v.asIdeal then T w685206 else 0)).trans
    ((tsum_congr hind).trans ?_))
  rw [tsum_eq_finsum (hfin.subset Set.support_indicator_subset), ← finsum_mem_def]
  by_cases w386718 : p ∈ B
  swap
  · simp [w386718]
  simp only [w386718, if_true]
  have w143865 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hL := (div_eq_iff w143865).mp (w425004 φ p (n + 1) (by omega))
  rw [hL]
  have hbij : Set.BijOn (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) F'
      {vj : HeightOneSpectrum (𝓞 K) × ℕ | vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧
        1 ≤ vj.2 ∧ Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (n + 1)} := by
    refine ⟨fun b hb => ⟨hb.1, Nat.le_add_left 1 b.2, hb.2⟩, fun b _ b' _ h => ?_,
      fun vj w361038 => ⟨(vj.1, vj.2 - 1), ⟨w361038.1, ?_⟩, ?_⟩⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · dsimp only
      rw [Nat.sub_add_cancel w361038.2.1]
      exact w361038.2.2
    · dsimp only
      rw [Nat.sub_add_cancel w361038.2.1]
  have w795422 : (∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ (n + 1)),
        w008144 φ vj.1 vj.2 / (vj.2 : ℂ)) =
      ∑ᶠ b ∈ F', w008144 φ b.1 (b.2 + 1) / ((b.2 + 1 : ℕ) : ℂ) :=
    (finsum_mem_eq_of_bijOn (fun b : HeightOneSpectrum (𝓞 K) × ℕ => (b.1, b.2 + 1)) hbij
      (fun b _ => rfl)).symm
  rw [w795422, finsum_mem_mul, finsum_mem_mul, finsum_mem_mul]
  refine finsum_mem_congr rfl (fun b hb => ?_)
  have w220495 := w431042 (Ideal.absNorm b.1.asIdeal) (Ideal.absNorm p.asIdeal) b.2 n
    (w411799 _) hp2 hb.2 (w008144 φ b.1 (b.2 + 1)) s
  simp only [T]
  rw [← w220495]
  ring

end w920300.v335278.w334899
