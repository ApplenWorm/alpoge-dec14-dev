import Mathlib
import P.M33870
import P.M96595
import P.M07671
import P.M66800
import P.M34319
import P.M20776
import P.M76263
import P.M88879
import P.M32530
import P.M18406
import P.M05048
import P.M27301
import P.M62525
import P.M79085
import P.M62945
import P.M35599
import P.M68879
import P.M64436

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

private lemma w404582 (hH : w632576) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (v043024.w471688 K M m)] [Finite (v043024.w471688 K M m →* ℂˣ)] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ∑ᶠ χ : v043024.w471688 K M m →* ℂˣ, Real.log ‖(v043024.w928857 hm χ).w040367 s‖ ≤
        Real.log (dedekindZeta K s).re + C := by
  have hB : ∀ χ : v043024.w471688 K M m →* ℂˣ, χ ≠ 1 → ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖(v043024.w928857 hm χ).w040367 s‖ ≤ B := fun χ hχ =>
    v043024.w850065 hH _ (v043024.w207854 hm χ hχ)
  classical
  choose! B hB using hB
  let _ := Fintype.ofFinite (v043024.w471688 K M m →* ℂˣ)
  refine ⟨∑ χ, Real.log (max (B χ) 1), fun s hs1 w344415 => ?_⟩
  have w795422 : 1 < ((s : ℂ)).re := by simpa using hs1
  have hpos : ∀ χ : v043024.w471688 K M m →* ℂˣ, 0 < ‖(v043024.w928857 hm χ).w040367 s‖ :=
    fun χ => norm_pos_iff.mpr (w043154.w638810 _ w795422)
  rw [finsum_eq_sum_of_fintype,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : v043024.w471688 K M m →* ℂˣ))]
  have h1 : Real.log ‖(v043024.w928857 hm (1 : v043024.w471688 K M m →* ℂˣ)).w040367 s‖ ≤
      Real.log (dedekindZeta K s).re :=
    Real.log_le_log (hpos 1) (v043024.w647172 _ s hs1)
  have h2 : ∑ χ ∈ Finset.univ.erase (1 : v043024.w471688 K M m →* ℂˣ),
      Real.log ‖(v043024.w928857 hm χ).w040367 s‖ ≤
      ∑ χ ∈ Finset.univ.erase (1 : v043024.w471688 K M m →* ℂˣ), Real.log (max (B χ) 1) := by
    refine Finset.sum_le_sum fun χ hχ => ?_
    exact Real.log_le_log (hpos χ)
      ((hB χ (Finset.ne_of_mem_erase hχ) s hs1 w344415).trans (le_max_left _ _))
  have h3 : ∑ χ ∈ Finset.univ.erase (1 : v043024.w471688 K M m →* ℂˣ), Real.log (max (B χ) 1) ≤
      ∑ χ, Real.log (max (B χ) 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun χ _ _ => Real.log_nonneg (le_max_right _ _)
  linarith

private lemma w458938 (hH : w632576) (K M : Type) [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    [Finite (v043024.w471688 K M m)] [Finite (v043024.w471688 K M m →* ℂˣ)] :
    (Nat.card (v043024.w471688 K M m) : ℝ) ≤ Module.finrank K M := by
  obtain ⟨C₁, hC₁⟩ := v043024.w308771 K
  obtain ⟨C₂, hC₂⟩ := v043024.w308771 M
  obtain ⟨C₃, w512983⟩ := v043024.w323878 M
  obtain ⟨C₄, w538917⟩ := v043024.w166300 (K := K) (M := M) hm
  obtain ⟨C₅, w400955⟩ := v043024.w427309 M
  obtain ⟨C₆, w664067⟩ := w404582 hH K M m hm
  set h : ℝ := (Nat.card (v043024.w471688 K M m) : ℝ) with w362091
  set n : ℝ := (Module.finrank K M : ℝ) with w910356
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine v043024.w003063 h n (n * (C₁ + C₆) + h * (C₂ + C₃ + C₄ + C₅)) ?_
  filter_upwards [hC₁, hC₂, Ioo_mem_nhdsGT one_lt_two] with s hK hM hs
  obtain ⟨-, -, hK⟩ := hK
  obtain ⟨-, -, hM⟩ := hM
  obtain ⟨hs1, w344415⟩ := hs
  have hb := (w512983 s hs1).2.2
  have hcov : (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))) ⊆
      {P | (Ideal.absNorm P.asIdeal).Prime} ∪ {P | ¬ (Ideal.absNorm P.asIdeal).Prime} := by
    intro P _
    by_cases hP : (Ideal.absNorm P.asIdeal).Prime
    · exact Set.mem_union_left _ hP
    · exact Set.mem_union_right _ hP
  have hc1 := v043024.w353716 hcov hs1
  have w009678 := v043024.w201455 {P : IsDedekindDomain.HeightOneSpectrum (𝓞 M) |
    (Ideal.absNorm P.asIdeal).Prime} {P | ¬ (Ideal.absNorm P.asIdeal).Prime} hs1
  have hc3 := w538917 s hs1
  have w148024 := w400955 s hs1
  have hd := v043024.w353716 (v043024.w826921 K M m) hs1
  have he := v043024.w779798 (M := M) hm s hs1
  have hf := w664067 s hs1 w344415.le
  have hK' := (abs_le.mp hK).2
  have hM' := (abs_le.mp hM).1
  have w674330 := mul_le_mul_of_nonneg_left (show Real.log (1 / (s - 1)) ≤
    Real.log (dedekindZeta M s).re + C₂ by linarith) hh
  have w399631 := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta M s).re ≤
    n * (v043024.w514429 K M m).primeIdealZetaSum s + C₃ + C₄ + C₅ by linarith) hh
  have w514551 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) hh
  have w532452 := mul_le_mul_of_nonneg_left (he.trans hf) hn
  have w760360 := mul_le_mul_of_nonneg_left (show Real.log (dedekindZeta K s).re ≤
    Real.log (1 / (s - 1)) + C₁ by linarith) hn
  nlinarith [w674330, w399631, w514551, w532452, w760360]

theorem w257087 (hH : w632576) : w854414 := by
  intro K M _ _ _ _ _ _ m hm
  rw [← v043024.w619487 K M m]
  rcases finite_or_infinite (v043024.w471688 K M m) with hfin | hinf
  · have := v043024.w590937 K M m
    have : Finite (v043024.w471688 K M m →* ℂˣ) := v043024.w828331
    exact_mod_cast w458938 hH K M m hm
  · rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

end w507089

end v648205
