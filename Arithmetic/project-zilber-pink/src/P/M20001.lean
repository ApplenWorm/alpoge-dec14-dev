import Mathlib
import P.M33870
import P.M62015
import P.M01456
import P.M61691
import P.M71685
import P.M53053
import P.M26335
import P.M54436
import P.M11268
import P.M58424
import P.M20539
import P.M34885

namespace v648205
namespace w122608

open NumberField IsDedekindDomain

theorem w256823 (hFE : w230043) (w673464 : w740790) (hhk : w632576)
    (w472461 : w784830) (hr : w590000) : w363873 (3 / 2) := by
  classical
  intro K L _ _ _ _ _ _ hab σ x hx
  obtain ⟨F, a, b, hF, hab', hsym⟩ := w636409.v278763 hFE w673464 hhk w472461 hr hab
  have hg : (0 : ℝ) < (Nat.card Gal(L/K) : ℝ) := by exact_mod_cast Nat.card_pos
  have hN1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hl : 0 ≤ w025156 L := w425606 L
  have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ w636409.w203552 K L := by simp [w636409.w203552]
  have hm : ∑ ψ ∈ w636409.w203552 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) *
      (((if ψ = 1 then 1 else 0 : ℕ)) : ℂ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have hQ : ∑ ψ ∈ w636409.w203552 K L, Real.log (if ψ = 1 then |(discr L : ℝ)| else 1) =
      w025156 L := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp [w025156]
  have hcard : (w636409.w203552 K L).card = Nat.card Gal(L/K) := by
    have e1 : (w636409.w203552 K L).card = Nat.card (Gal(L/K) →* ℂˣ) := by
      unfold w636409.w203552
      rw [← Nat.card_eq_card_finite_toFinset, Nat.card_univ]
    rw [e1]
    let _ : CommGroup Gal(L/K) := { (inferInstance : Group Gal(L/K)) with mul_comm := hab }
    have _ : NeZero ((Monoid.exponent Gal(L/K) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ
  have w795580 : (Nat.card Gal(L/K) : ℝ) * Module.finrank ℚ K = Module.finrank ℚ L := by
    rw [IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank ℚ K L]
    push_cast
    ring
  have hA : ∑ ψ ∈ w636409.w203552 K L, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ L : ℝ) := by
    have e : ∀ ψ, ((a ψ + b ψ : ℕ) : ℝ) = (Module.finrank ℚ K : ℝ) := by
      intro ψ
      rw [hab' ψ]
    rw [Finset.sum_congr rfl (fun ψ _ => e ψ), Finset.sum_const, nsmul_eq_mul, hcard, w795580]
  have hM : ∑ ψ ∈ w636409.w203552 K L, (((if ψ = 1 then 1 else 0 : ℕ)) : ℝ) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 h1 (fun ψ _ hψ => by simp [hψ])]
    simp
  have key : ∀ t : ℝ, 16 ≤ t →
      |∑ n ∈ Finset.Iic ⌊t⌋₊, (w636409.w450570 hr σ n).re - t| ≤
        w863520 (w025156 L) (Module.finrank ℚ L) 1 t := by
    intro t ht
    have h0 := w977522 (w636409.w203552 K L) F (fun ψ => (w636409.w043416 hr ψ).v471415)
      (fun ψ => if ψ = 1 then 1 else 0) a b (fun ψ => if ψ = 1 then |(discr L : ℝ)| else 1)
      hF hsym (fun ψ => (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ)) 1
      (fun ψ _ => le_of_eq (by rw [Complex.norm_conj, w636409.w776869]))
      (fun n => ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (w636409.w807982 σ n))
        (w636409.w768095 hr hab σ n), w636409.w791973 hr hab σ n⟩)
      (by rw [hm]; simp) t ht
    beta_reduce at h0
    rw [hm, hQ, hA, hM, one_mul] at h0
    simp only [Complex.one_re, one_mul] at h0
    exact h0
  have hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * w636409.w294454 σ k - t| ≤
        w863520 (w025156 L) (Module.finrank ℚ L) 1 t + 2 * w025156 L * Real.log t := by
    intro t ht
    have w342257 : (2 : ℝ) ≤ t := by linarith
    have w221876 : 0 ≤ ∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((w636409.w450570 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * w636409.w294454 σ n) :=
      Finset.sum_nonneg (fun n _ => sub_nonneg.mpr (w636409.w768095 hr hab σ n))
    have hR1 := w636409.w831602 hr hab σ t w342257
    have hsplit : ∑ n ∈ Finset.Iic ⌊t⌋₊, (Nat.card Gal(L/K) : ℝ) * w636409.w294454 σ n =
        ∑ n ∈ Finset.Iic ⌊t⌋₊, (w636409.w450570 hr σ n).re - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((w636409.w450570 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * w636409.w294454 σ n) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hk := key t ht
    rw [hsplit]
    have := abs_sub (∑ n ∈ Finset.Iic ⌊t⌋₊, (w636409.w450570 hr σ n).re - t)
      (∑ n ∈ Finset.Iic ⌊t⌋₊,
        ((w636409.w450570 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * w636409.w294454 σ n))
    rw [abs_of_nonneg w221876] at this
    calc _ = |∑ n ∈ Finset.Iic ⌊t⌋₊, (w636409.w450570 hr σ n).re - t - ∑ n ∈ Finset.Iic ⌊t⌋₊,
          ((w636409.w450570 hr σ n).re - (Nat.card Gal(L/K) : ℝ) * w636409.w294454 σ n)| := by
          congr 1; ring
      _ ≤ _ := this
      _ ≤ _ := by linarith
  have h0 : w636409.w199976 σ 0 = 0 := by
    unfold w636409.w199976
    have he : {v ∈ w698405 σ | Ideal.absNorm v.asIdeal = 0} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v w573381
      exact v.ne_bot (Ideal.absNorm_eq_zero_iff.mp w573381.2)
    rw [he, Set.ncard_empty]
  have w860464 : w636409.w199976 σ 1 = 0 := by
    unfold w636409.w199976
    have he : {v ∈ w698405 σ | Ideal.absNorm v.asIdeal = 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro v w573381
      exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp w573381.2)
    rw [he, Set.ncard_empty]
  have w137697 := w137561
    (fun n => (Nat.card Gal(L/K) : ℝ) * (w636409.w199976 σ n : ℝ))
    (fun n => (Nat.card Gal(L/K) : ℝ) * w636409.w294454 σ n)
    (w025156 L) (Module.finrank ℚ L : ℝ) hl hN1
    (fun n => mul_nonneg hg.le (Nat.cast_nonneg _))
    (by simp only [h0, Nat.cast_zero, mul_zero])
    (by simp only [w860464, Nat.cast_zero, mul_zero])
    (by
      intro n
      have ha := w636409.w449189 σ n
      have hb := w636409.w556493 σ n
      have hc : 0 ≤ (Nat.card Gal(L/K) : ℝ) * (w636409.w199976 σ n : ℝ) * Real.log n :=
        mul_nonneg (mul_nonneg hg.le (Nat.cast_nonneg _)) (Real.log_natCast_nonneg n)
      have he : 0 ≤ (Nat.card Gal(L/K) : ℝ) *
          (w636409.w294454 σ n - (w636409.w199976 σ n : ℝ) * Real.log n) :=
        mul_nonneg hg.le (sub_nonneg.mpr ha)
      constructor
      · linarith
      · linarith)
    (by
      intro p hp
      rw [w636409.w544094 σ hp]
      ring)
    (fun n => w636409.w556493 σ n)
    hψ x hx
  rw [← Finset.mul_sum] at w137697
  rw [w636409.w555996, w636409.w490266 hab σ]
  set S := ∑ n ∈ Finset.Iic ⌊x⌋₊, (w636409.w199976 σ n : ℝ) with hS
  set g := (Nat.card Gal(L/K) : ℝ) with hgd
  set N := (Module.finrank ℚ L : ℝ) with w070265
  have e1 : S - 1 / g * w670450 x = (g * S - w670450 x) / g := by field_simp
  have e2 : 3 / 2 * (1 / g) * √x * (w025156 L + N * Real.log x) * g =
      3 / 2 * √x * (w025156 L + N * Real.log x) := by field_simp
  rw [e1, abs_div, abs_of_pos hg, div_le_iff₀ hg, e2]
  exact w137697

end w122608
end v648205
