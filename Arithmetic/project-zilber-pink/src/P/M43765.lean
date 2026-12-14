import Mathlib
import P.M65277
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

section Shift

variable {κ : Type}

private def w666326 (z : κ → ℂ) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial (MvPolynomial κ ℂ) :=
  MvPolynomial.aeval fun i =>
    Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.C (z i)) * Polynomial.X

private lemma w885423 (z y : κ → ℂ) (t : ℂ) (c : MvPolynomial κ ℂ) :
    MvPolynomial.eval (y + t • z) c = ((w666326 z c).map (MvPolynomial.eval y)).eval t := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [w666326]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ← hp]
    congr 1
    simp [w666326]
    ring

private def w907495 (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial κ ℂ) :=
  ∑ n ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((w666326 z (P.coeff n)).coeff k) * Polynomial.X ^ n

private def w820101 (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) : ℕ :=
  (Finset.range (P.natDegree + 1)).sup fun n => (w666326 z (P.coeff n)).natDegree + 1

private lemma w420989 (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) {n : ℕ}
    (hn : n ∈ Finset.range (P.natDegree + 1)) :
    (w666326 z (P.coeff n)).natDegree < w820101 z P :=
  Nat.lt_of_succ_le
    (Finset.le_sup (f := fun n => (w666326 z (P.coeff n)).natDegree + 1) hn)

private lemma w087284 (z y : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (k : ℕ) (Y : ℂ) :
    w634623 (w907495 z P k) y Y = ∑ n ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.eval y ((w666326 z (P.coeff n)).coeff k) * Y ^ n := by
  simp [w634623, w907495, Polynomial.map_sum, Polynomial.eval_finsetSum]

private lemma w361749 (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) {k : ℕ}
    (hk : w820101 z P ≤ k) : w907495 z P k = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (w420989 z P hn) hk), map_zero, zero_mul]

private lemma w939198 (z y : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (t Y : ℂ) :
    w634623 P (y + t • z) Y =
      ∑ k ∈ Finset.range (w820101 z P), t ^ k * w634623 (w907495 z P k) y Y := by
  have h1 : w634623 P (y + t • z) Y = ∑ n ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.eval (y + t • z) (P.coeff n) * Y ^ n := by
    rw [w634623, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    simp [Polynomial.coeff_map]
  have h2 : ∀ n ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval (y + t • z) (P.coeff n) =
      ∑ k ∈ Finset.range (w820101 z P),
        MvPolynomial.eval y ((w666326 z (P.coeff n)).coeff k) * t ^ k := by
    intro n hn
    rw [w885423, Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (w420989 z P hn))]
    simp [Polynomial.coeff_map]
  rw [h1, Finset.sum_congr rfl fun n hn => by rw [h2 n hn]]
  simp only [w087284, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring

end Shift

theorem w027068 : w058748 := by
  intro w305341 κ _ W T x φ hW hx hinj hφ hP T_sub w801923
  obtain ⟨P, hP0, hP⟩ := hP
  obtain ⟨v0, w961853⟩ := w801923
  obtain ⟨n, hn⟩ : ∃ n, P.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (Polynomial.ext fun m => by simpa using h m)
  obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w (P.coeff n) ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (MvPolynomial.funext fun w => by simpa using h w)
  obtain ⟨z, hz⟩ : ∃ z : κ → ℂ, x v0 + z = w := ⟨w - x v0, add_sub_cancel _ _⟩
  have hex : ∃ k, ∃ v ∈ T, (w907495 z P k).map (MvPolynomial.eval (x v)) ≠ 0 := by
    by_contra h
    push Not at h
    have hw0 : ∀ Y, (P.map (MvPolynomial.eval w)).eval Y = 0 := by
      intro Y
      have h1 := w939198 z (x v0) P 1 Y
      rw [one_smul, hz] at h1
      rw [← w634623, h1]
      exact Finset.sum_eq_zero fun k _ => by simp [w634623, h k v0 w961853]
    have h0 : P.map (MvPolynomial.eval w) = 0 := Polynomial.funext fun Y => by simp [hw0 Y]
    exact hw (by simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff n) h0)
  classical
  refine ⟨w907495 z P (Nat.find hex), Nat.find_spec hex, fun v w573381 => ?_⟩
  set k := Nat.find hex with hk
  have w800715 : ∀ j < k, ∀ Y, w634623 (w907495 z P j) (x v) Y = 0 := by
    intro j hj Y
    have h1 := Nat.find_min hex hj
    push Not at h1
    simp [w634623, h1 v w573381]
  have w433931 : k < w820101 z P := by
    by_contra h
    push Not at h
    obtain ⟨v', _, w713276⟩ := Nat.find_spec hex
    exact w713276 (by rw [← hk, w361749 z P h, Polynomial.map_zero])
  have w002246 := T_sub w573381
  obtain ⟨ψ, hψ, w727385, w571236⟩ := w305341 κ x v (hx v w002246) (hinj v w002246)
  have w706694 : Tendsto (fun t : ℂ => x v + t • z) (𝓝 0) (𝓝 (x v)) := by
    have hc : Continuous fun t : ℂ => x v + t • z := by fun_prop
    simpa using hc.tendsto 0
  have hγ : Tendsto (fun t : ℂ => ψ (x v + t • z)) (𝓝 0) (𝓝 v) := by
    have h1 := hψ.continuousAt.tendsto.comp w706694
    rwa [w727385.self_of_nhds] at h1
  have w204829 : ∀ᶠ t in 𝓝 (0 : ℂ), ψ (x v + t • z) ∈ W := hγ.eventually (hW.mem_nhds w002246)
  have w320829 : ∀ᶠ t in 𝓝 (0 : ℂ), x (ψ (x v + t • z)) = x v + t • z := w706694.eventually w571236
  have w156548 : Tendsto (fun t : ℂ => φ (ψ (x v + t • z))) (𝓝 0) (𝓝 (φ v)) :=
    (hφ v w002246).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hγ, w204829⟩)
  let h : ℂ → ℂ := fun t => ∑ j ∈ Finset.Ico k (w820101 z P),
    t ^ (j - k) * w634623 (w907495 z P j) (x v) (φ (ψ (x v + t • z)))
  have hmul : ∀ᶠ t in 𝓝 (0 : ℂ), t ^ k * h t = 0 := by
    filter_upwards [w204829, w320829] with t ht hxt
    have h1 := hP _ ht
    rw [hxt, w939198] at h1
    rw [← h1, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) w433931.le,
      Finset.sum_eq_zero fun j hj => by simp [w800715 j (Finset.mem_Ico.1 hj).2], zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hj).1]
  have hcont : Tendsto h (𝓝 0) (𝓝 (∑ j ∈ Finset.Ico k (w820101 z P),
      (0 : ℂ) ^ (j - k) * w634623 (w907495 z P j) (x v) (φ v))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    refine ((continuous_pow _).tendsto 0).mul ?_
    exact ((Polynomial.continuous _).tendsto (φ v)).comp w156548
  have hsum : ∑ j ∈ Finset.Ico k (w820101 z P),
      (0 : ℂ) ^ (j - k) * w634623 (w907495 z P j) (x v) (φ v) =
        w634623 (w907495 z P k) (x v) (φ v) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hpos : j - k ≠ 0 := by
        have := (Finset.mem_Ico.1 hj).1
        omega
      simp [zero_pow hpos]
    · intro hk'
      exact absurd (Finset.mem_Ico.2 ⟨le_rfl, w433931⟩) hk'
  have w579418 : h =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
    filter_upwards [nhdsWithin_le_nhds hmul, self_mem_nhdsWithin] with t ht w846707
    exact (mul_eq_zero.1 ht).resolve_left (pow_ne_zero _ w846707)
  have hlim := tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' w579418.symm)
  rw [hsum] at hlim
  exact hlim

end w810138.w468798
