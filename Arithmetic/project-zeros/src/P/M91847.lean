import Mathlib
import P.M33870
import P.M20871
import P.M60344
import P.M03360
import P.M48102
import P.M92337

namespace v648205.w538264

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w759860 (hhk : w632576) {c d : w043154 K} (a : Ideal (𝓞 K))
    (ha : a ≠ ⊥) (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → c.toFun p = d.toFun p)
    {M : Type} [Field M] [NumberField M] (hd : w305961 d M) : w305961 c M := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, w701250, w759487⟩ := hd
  set T : Finset ℕ := (Ideal.absNorm a).primeFactors with w954161
  have hT : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have w984532 : Ideal.absNorm a ≠ 0 := fun h0 => ha (Ideal.absNorm_eq_zero_iff.mp h0)
  have hvm : ∀ n : ℕ, (∀ ℓ ∈ T, ¬ ℓ ∣ n) → c.v471415 n = d.v471415 n := by
    intro n hn
    unfold w043154.v471415
    refine finsum_congr (fun v => Finset.sum_congr rfl (fun k hk => ?_))
    split_ifs with w182117
    · have w578897 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnot : ¬ a ≤ v.asIdeal := by
        intro hle
        have hdvd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm a := Ideal.absNorm_dvd_absNorm_of_le hle
        have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
          intro h1
          exact v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        obtain ⟨p, hp, w710571⟩ := Nat.exists_prime_and_dvd hne1
        have hpT : p ∈ T := Nat.mem_primeFactors.mpr ⟨hp, w710571.trans hdvd, w984532⟩
        apply hn p hpT
        rw [← w182117]
        exact w710571.trans (dvd_pow_self _ (by omega))
      rw [h v.asIdeal v.isMaximal hnot]
    · rfl
  obtain ⟨w751243, w539986, w121422, w676332⟩ := v648205.w538264.w454555 c T hT
  obtain ⟨w691908, w057948, w321020, w045116⟩ := v648205.w538264.w454555 d T hT
  have hS : (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.v471415 n / (Real.log n : ℂ) else 0) =
      (fun n : ℕ ↦ if ∀ ℓ ∈ T, ¬ ℓ ∣ n then d.v471415 n / (Real.log n : ℂ) else 0) := by
    funext n
    split_ifs with hn
    · rw [hvm n hn]
    · rfl
  have w748681 : ∀ s : ℂ, 1 < s.re → w751243 s * c.w040367 s = w691908 s * d.w040367 s := by
    intro s hs
    rw [w676332 s hs, w045116 s hs, hS]
  have hP : c.v137734 ↔ d.v137734 := v648205.w538264.w008666 hhk a ha h
  obtain ⟨w249014, hfc, w532294⟩ := v648205.w538264.w434814 hhk c
  classical
  refine ⟨w249014, fun s ↦ w691908 s * E s, fun s ↦ w751243 s * g s, hfc, w057948.mul hE, w539986.mul hg, w532294, ?_, ?_⟩
  · intro s hs
    exact mul_ne_zero (w321020 s hs) (w701250 s hs)
  · intro s hs
    have hpr : (if c.v137734 then s - 1 else 1) = (if d.v137734 then s - 1 else 1) := by
      by_cases hc : c.v137734
      · simp [hc, hP.mp hc]
      · simp [hc, mt hP.mpr hc]
    have h1 := w759487 s hs
    have h2 := w748681 s hs
    have h3 := w532294 s hs
    have h4 := hfeq s hs
    calc w249014 s * (w751243 s * g s) = (if c.v137734 then s - 1 else 1) * (w751243 s * c.w040367 s) * g s := by
          rw [h3]; ring
      _ = (if d.v137734 then s - 1 else 1) * (w691908 s * d.w040367 s) * g s := by rw [hpr, h2]
      _ = w691908 s * (f s * g s) := by rw [h4]; ring
      _ = w691908 s * E s * ((s - 1) * dedekindZeta M s) := by rw [h1]; ring

end

end v648205.w538264
