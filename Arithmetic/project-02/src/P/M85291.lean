import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w240373

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem v113546 {p : ℕ} (D : Derivation L K K) (Y : Fin p → K) (P : MvPolynomial (Fin p) L) :
    D (MvPolynomial.aeval Y P) =
      ∑ j, MvPolynomial.aeval Y (MvPolynomial.pderiv j P) * D (Y j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ, Finset.sum_add_distrib, add_mul]
  | mul_X P i h =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, h, smul_eq_mul,
      MvPolynomial.pderiv_X, Finset.mul_sum]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, Pi.single_apply, apply_ite, map_zero,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_one]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem w835024 {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a j, M a j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact zsmul_mem (prod_mem fun a _ => hM _ _) _

theorem bound {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a j, M a j ∈ O) (i : Fin n) (h x : K) (r : Fin n → K) (hr : ∀ a, r a ∈ O)
    (hh : 1 ≤ O.valuation h) (w557112 : (M.updateCol i (x • r)).det = h * M.det) :
    O.valuation M.det ≤ O.valuation x := by
  have hd : (M.updateCol i r).det ∈ O := by
    refine w835024 O _ fun a j => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [hr a, hM a j]
  rw [Matrix.det_updateCol_smul] at w557112
  calc O.valuation M.det ≤ O.valuation h * O.valuation M.det := le_mul_of_one_le_left' hh
    _ = O.valuation x * O.valuation (M.updateCol i r).det := by rw [← map_mul, ← w557112, map_mul]
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).2 hd) _
    _ = O.valuation x := mul_one _

end w240373

theorem w240373 : w939529 := by
  intro w531083 L K _ _ _ _ E p e O π u D y hE hL hπ hu he hD hy
  set W := O.comap (algebraMap E K) with w591657
  set Y : Fin p → K := fun i => (y i : K) with w850221
  have hu0 : (u : K) ≠ 0 := by exact_mod_cast hu.1
  have w204069 : O.valuation (u : K) < 1 := (w108203 (algebraMap E K) O u).1 hu.v277543
  have hW : W ≠ ⊤ := by
    intro hW
    have h1 : u⁻¹ ∈ W := hW ▸ ValuationSubring.mem_top _
    have h2 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 h1)
    rw [map_inv₀, map_inv₀] at h2
    have h3 : 0 < O.valuation (u : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    exact absurd w204069 (not_lt.2 ((inv_le_one₀ h3).1 h2))
  have w676101 : ∀ a : L, algebraMap L E a ∈ W := fun a => by
    rw [w591657, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hL a
  have w072924 : ∀ i, y i ∈ W := fun i => ValuationSubring.mem_comap.2 (hy i)
  obtain ⟨P, i, hP, hPi⟩ := w531083 L E p W y hE hW w676101 w072924
  have hcoe : ∀ Q : MvPolynomial (Fin p) L, algebraMap E K (MvPolynomial.aeval y Q) =
      MvPolynomial.aeval Y Q := fun Q => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have w713307 : 1 ≤ O.valuation (MvPolynomial.aeval Y (MvPolynomial.pderiv i P)) := by
    by_contra h
    rw [not_le, ← hcoe, ← w108203] at h
    exact absurd hPi (ne_of_lt h)
  set g := MvPolynomial.aeval Y P / (u : K) with w799495
  have hg : g ∈ O := by
    have h1 := (w637928 (algebraMap E K) O _ _).1 ((hu.2 _).1 hP)
    rw [hcoe] at h1
    have h3 : 0 < O.valuation (u : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    rw [← O.valuation_le_one_iff, w799495, map_div₀]
    exact (div_le_one₀ h3).2 h1
  have w046248 : MvPolynomial.aeval Y P = (u : K) * g := by
    rw [w799495, mul_div_cancel₀ _ hu0]
  set M : Matrix (Fin p) (Fin p) K := Matrix.of fun a j => D a (Y j) with w357003
  have hM : ∀ a j, M a j ∈ O := fun a j => hD a _ (hy j)
  have key : (M.updateCol i fun a => D a ((u : K) * g)).det =
      MvPolynomial.aeval Y (MvPolynomial.pderiv i P) * M.det := by
    have := Matrix.det_updateCol_sum M i (fun j => MvPolynomial.aeval Y (MvPolynomial.pderiv j P))
    rw [smul_eq_mul] at this
    rw [← this, ← w046248]
    congr 2
    funext a
    rw [w240373.v113546]
    simp [w357003, mul_comm]
  have w346771 : v015178 D Y = M.det := rfl
  have w452736 : π ≠ 0 := hπ.1
  have w997113 : π ∈ O := (O.valuation_le_one_iff _).1 hπ.v277543.le
  have w121673 : M.det ∈ O := w240373.w835024 O M hM
  rcases Nat.eq_zero_or_pos e with rfl | w022898
  · rw [pow_zero] at he
    rw [w346771, he]
    exact ⟨mul_le_one' ((O.valuation_le_one_iff _).2 w121673) hπ.v277543.le,
      fun _ => (O.valuation_le_one_iff _).2 w121673⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  set ε := (u : K) / π ^ (k + 1) with w262948
  have w381439 : π ^ (k + 1) ≠ 0 := pow_ne_zero _ w452736
  have w277644 : (u : K) = π ^ (k + 1) * ε := by rw [w262948, mul_div_cancel₀ _ w381439]
  have w355820 : ε ∈ O := by
    rw [← O.valuation_le_one_iff, w262948, map_div₀, he, map_pow, div_self]
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 w452736)
  have w575570 : ∀ a, D a ((u : K) * g) = π ^ k * (π * ε * D a g +
      g * (π * D a ε + ε * ((k : K) + 1) * D a π)) := fun a => by
    rw [Derivation.leibniz, w277644, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  refine ⟨?_, fun h0 => ?_⟩
  · have hb := w240373.bound O M hM i _ (π ^ k)
      (fun a => π * ε * D a g + g * (π * D a ε + ε * ((k : K) + 1) * D a π))
      (fun a => add_mem (mul_mem (mul_mem w997113 w355820) (hD a g hg)) (mul_mem hg (add_mem
        (mul_mem w997113 (hD a ε w355820))
          (mul_mem (mul_mem w355820 (add_mem (natCast_mem O k) (one_mem O))) (hD a π w997113)))))
      w713307 (by rw [← key]; congr 2; funext a; rw [w575570]; rfl)
    rw [w346771, he, pow_succ]
    rw [map_pow] at hb
    exact mul_le_mul_left hb _
  · have w938349 : ∀ a, D a ((u : K) * g) = π ^ (k + 1) * (ε * D a g + g * D a ε) := fun a => by
      rw [Derivation.leibniz, w277644, Derivation.leibniz, Derivation.leibniz_pow, h0]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]
      ring
    have hb := w240373.bound O M hM i _ (π ^ (k + 1)) (fun a => ε * D a g + g * D a ε)
      (fun a => add_mem (mul_mem w355820 (hD a g hg)) (mul_mem hg (hD a ε w355820))) w713307
      (by rw [← key]; congr 2; funext a; rw [w938349]; rfl)
    rw [w346771, he, ← map_pow]
    exact hb

end w439130.w633140
