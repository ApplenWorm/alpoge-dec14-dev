module

public import P.M82919
public import P.M24581
public import P.M75049
public import P.M71865
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section

namespace w920300.w930170.w773396

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem w925707 {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem w171239 (w : HeightOneSpectrum (𝓞 E)) :
    ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal :=
  ⟨⟨w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)), Ideal.IsPrime.comap _,
    fun h => w.ne_bot (Ideal.eq_bot_of_under_eq_bot h)⟩, rfl⟩

theorem w722746 {w : HeightOneSpectrum (𝓞 E)} {v v' : HeightOneSpectrum (𝓞 F)}
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal)
    (h' : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v'.asIdeal) : v = v' :=
  HeightOneSpectrum.ext (h.symm.trans h')

theorem w561614 (w : HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 F))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) :
    ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have hN := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot
  refine ⟨_, ?_, hN⟩
  rcases Nat.eq_zero_or_pos (v.asIdeal.inertiaDeg' w.asIdeal) with h0 | h0
  · have h2 := w925707 w
    rw [hN, h0, pow_zero] at h2
    omega
  · exact h0

theorem w301348 (a b j n : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a ^ (j + 1) = b ^ (n + 1)) (s : ℂ) :
    (a : ℂ) ^ (-(((j : ℂ) + 1) * s)) = (b : ℂ) ^ (-(((n : ℂ) + 1) * s)) := by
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
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero w055743]
  congr 1
  linear_combination (-s) * w463900

theorem w530459 (w : HeightOneSpectrum (𝓞 E)) (k : ℕ) :
    w008144 (K := E) (L := E) (fun _ => (1 : ℂ)) w k = 1 := by
  have hfin := w920300.v335278.w836546.w601922 (K := E) (L := E) w k
  have w713276 : (w856676 (K := E) (L := E) w k).Nonempty := by
    refine ⟨(w.asIdeal, 1), w.isPrime, ?_, fun y => ?_⟩
    · ext x
      rw [Ideal.mem_comap]
      dsimp only
      convert Iff.rfl using 2
      exact RingOfIntegers.ext (by first | rfl | simp)
    · dsimp only
      haveI := w.isMaximal
      haveI : Finite (𝓞 E ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
      letI : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
      letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      rw [one_smul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, Nat.card_eq_fintype_card]
      exact sub_eq_zero.mpr (FiniteField.pow_card_pow (K := 𝓞 E ⧸ w.asIdeal) k (Ideal.Quotient.mk w.asIdeal y)).symm
  have hpos : 0 < (w856676 (K := E) (L := E) w k).ncard := (Set.ncard_pos hfin).mpr w713276
  unfold w008144
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card _ hfin]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

open scoped Classical in
theorem w768889 [IsGalois F E] {s : ℂ} (hs : 1 < s.re) :
    w258296 (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) s =
      w258296 (K := E) (L := E) (fun _ => (1 : ℂ)) s := by
  have ht := (w920300.v335278.w133070 (K := E) (L := E) (fun _ => (1 : ℂ)) hs).hasSum
  let below : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 F) := fun w =>
    (w171239 (F := F) w).choose
  have hbelow : ∀ w : HeightOneSpectrum (𝓞 E),
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = (below w).asIdeal :=
    fun w => (w171239 (F := F) w).choose_spec
  let π : HeightOneSpectrum (𝓞 E) × ℕ → HeightOneSpectrum (𝓞 F) × ℕ := fun w788783 =>
    (below w788783.1,
      Nat.log (Ideal.absNorm (below w788783.1).asIdeal) (Ideal.absNorm w788783.1.asIdeal ^ (w788783.2 + 1)) - 1)
  have key := ht.tsum_fiberwise π
  have hR : w258296 (K := E) (L := E) (fun _ => (1 : ℂ)) s =
      ∑' c, ∑' b : ↑(π ⁻¹' {c}), w365565 (K := E) (L := E) (fun _ => (1 : ℂ)) s b :=
    key.tsum_eq.symm
  rw [hR]
  unfold w258296
  refine tsum_congr fun c => ?_
  obtain ⟨v, n⟩ := c
  have w291978 : 2 ≤ Ideal.absNorm v.asIdeal := w925707 v
  have hv1 : 1 < Ideal.absNorm v.asIdeal := by omega
  let F' : Set (HeightOneSpectrum (𝓞 E) × ℕ) := {b |
    b.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧
      Ideal.absNorm b.1.asIdeal ^ (b.2 + 1) = Ideal.absNorm v.asIdeal ^ (n + 1)}
  have hB : π ⁻¹' {(v, n)} = F' := by
    ext ⟨w, k⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hπ
      simp only [π, Prod.mk.injEq] at hπ
      obtain ⟨hc, hn⟩ := hπ
      have hwv : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal := by
        rw [← hc]
        exact hbelow w
      obtain ⟨f, hf1, hf⟩ := w561614 w v hwv
      rw [hc, hf, ← pow_mul, Nat.log_pow hv1] at hn
      refine ⟨hwv, ?_⟩
      show Ideal.absNorm w.asIdeal ^ (k + 1) = Ideal.absNorm v.asIdeal ^ (n + 1)
      rw [hf, ← pow_mul]
      congr 1
      have : 1 ≤ f * (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    · rintro ⟨hwv, hN⟩
      have hc : below w = v := w722746 (hbelow w) hwv
      simp only [π, hc]
      rw [hN, Nat.log_pow hv1, Nat.add_sub_cancel]
  have hfin : F'.Finite := by
    refine ((w920300.v335278.w836546.w669268 E v).prod (Set.finite_Iio (n + 1))).subset ?_
    rintro ⟨w, k⟩ ⟨hwv, hN⟩
    refine ⟨hwv, ?_⟩
    obtain ⟨f, hf1, hf⟩ := w561614 w v hwv
    dsimp only at hN
    rw [hf, ← pow_mul] at hN
    have := Nat.pow_right_injective w291978 hN
    simp only [Set.mem_Iio]
    nlinarith
  rw [tsum_subtype, hB, tsum_eq_finsum (hfin.subset Set.support_indicator_subset),
    ← finsum_mem_def]
  have hL : w365565 (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0)
      s (v, n) =
      (w008144 (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v
        (n + 1) / ((n + 1 : ℕ) : ℂ)) *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-(((n : ℂ) + 1) * s)) := by
    simp only [w365565]
    push_cast
    ring
  rw [hL, w920300.w930170.w890337.w368648 v (n + 1) (by omega)]
  have hbij : Set.BijOn (fun b : HeightOneSpectrum (𝓞 E) × ℕ => (b.1, b.2 + 1)) F'
      {w788783 : HeightOneSpectrum (𝓞 E) × ℕ | w788783.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧
        1 ≤ w788783.2 ∧ Ideal.absNorm w788783.1.asIdeal ^ w788783.2 = Ideal.absNorm v.asIdeal ^ (n + 1)} := by
    refine ⟨fun b hb => ⟨hb.1, Nat.le_add_left 1 b.2, hb.2⟩, fun b _ b' _ h => ?_,
      fun w788783 hwk => ⟨(w788783.1, w788783.2 - 1), ⟨hwk.1, ?_⟩, ?_⟩⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · dsimp only
      rw [Nat.sub_add_cancel hwk.2.1]
      exact hwk.2.2
    · dsimp only
      rw [Nat.sub_add_cancel hwk.2.1]
  have w795422 : (∑ᶠ (w788783 : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : w788783.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ w788783.2 ∧
          Ideal.absNorm w788783.1.asIdeal ^ w788783.2 = Ideal.absNorm v.asIdeal ^ (n + 1)),
        (1 : ℂ) / (w788783.2 : ℂ)) =
      ∑ᶠ b ∈ F', (1 : ℂ) / ((b.2 + 1 : ℕ) : ℂ) :=
    (finsum_mem_eq_of_bijOn (fun b : HeightOneSpectrum (𝓞 E) × ℕ => (b.1, b.2 + 1)) hbij
      (fun b _ => rfl)).symm
  rw [w795422, finsum_mem_mul]
  refine finsum_mem_congr rfl (fun b hb => ?_)
  have hc := w301348 (Ideal.absNorm b.1.asIdeal) (Ideal.absNorm v.asIdeal) b.2 n
    (w925707 _) w291978 hb.2 s
  simp only [w365565, w530459]
  rw [hc]
  push_cast
  ring

end w920300.w930170.w773396
