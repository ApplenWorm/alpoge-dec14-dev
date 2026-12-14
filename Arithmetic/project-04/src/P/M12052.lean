import Mathlib
import P.M49818
import P.M72770

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.X.w802212

open MvPolynomial w733392.G w733392.E

lemma w189069 (f : w028937) : w061632 (-f) = w061632 f := by
  unfold w061632
  rw [support_neg]
  exact Finset.sum_congr rfl (fun m _ => by rw [coeff_neg, Int.natAbs_neg])

lemma w797177 (f : w028937) (D : ℕ) (hD : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ 10 := by
  classical
  have hT : (Fintype.piFinset (fun _ : Fin 10 => Finset.range (D + 1))).card = (D + 1) ^ 10 := by
    simp
  rw [← hT]
  apply Finset.card_le_card_of_injOn (fun m : Fin 10 →₀ ℕ => (⇑m : Fin 10 → ℕ))
  · intro m hm
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have h1 := monomial_le_degreeOf i hm
    have h2 := degreeOf_le_totalDegree f i
    omega
  · intro a _ b _ h
    exact DFunLike.coe_injective h

lemma w688772 (f : w028937) (B : ℕ) (hB : ∀ mon, |f.coeff mon| ≤ (B : ℤ)) :
    w061632 f ≤ f.support.card * B := by
  unfold w061632
  have := Finset.sum_le_card_nsmul f.support (fun m => (f.coeff m).natAbs) B (fun m _ => by
    have h := hB m
    have : ((f.coeff m).natAbs : ℤ) ≤ B := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this)
  simpa using this

lemma w264666 (z δ : ℕ) (hz : z ≤ 10) (hδ : 1024 ≤ δ) :
    (δ ^ 14 + 1) ^ 10 * w198710 z δ 1 (δ ^ 2 + 1) ≤ 2 ^ (δ ^ 312) := by
  have h1 : 1 ≤ δ := by omega
  have hp : ∀ a b : ℕ, a ≤ b → δ ^ a ≤ δ ^ b := fun a b h => Nat.pow_le_pow_right h1 h
  have hk : w957363 δ + 1 ≤ δ ^ 14 := by
    unfold w957363 w687699
    have h4 : 11 ^ 10 + 1 ≤ δ ^ 4 := by
      have : 1024 ^ 4 ≤ δ ^ 4 := Nat.pow_le_pow_left hδ 4
      have h5 : 11 ^ 10 + 1 ≤ 1024 ^ 4 := by norm_num
      omega
    have w754179 : 1 ≤ δ ^ 10 := Nat.one_le_pow _ _ (by omega)
    calc 11 ^ 10 * δ ^ 10 + 1 ≤ 11 ^ 10 * δ ^ 10 + δ ^ 10 := by omega
      _ = (11 ^ 10 + 1) * δ ^ 10 := by ring
      _ ≤ δ ^ 4 * δ ^ 10 := Nat.mul_le_mul_right _ h4
      _ = δ ^ 14 := by ring
  have w191153 : δ ^ 14 + 1 ≤ δ ^ 15 := by
    have : 2 ≤ δ ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
    calc δ ^ 14 + 1 ≤ δ ^ 14 + δ ^ 14 := by omega
      _ = 2 * δ ^ 14 := by ring
      _ ≤ δ * δ ^ 14 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ 15 := by ring
  have w070485 : w802810 z δ 1 ≤ δ ^ 155 := by
    unfold w802810
    rw [mul_one, mul_one]
    have ha : (w957363 δ + 1) ^ z * (w957363 δ + 1) ≤ δ ^ 154 := by
      calc (w957363 δ + 1) ^ z * (w957363 δ + 1) = (w957363 δ + 1) ^ (z + 1) := by ring
        _ ≤ (w957363 δ + 1) ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (δ ^ 14) ^ 11 := Nat.pow_le_pow_left hk 11
        _ = δ ^ 154 := by ring
    have hb : 10 * (δ ^ 14 + 1) ^ 10 ≤ δ ^ 154 := by
      calc 10 * (δ ^ 14 + 1) ^ 10 ≤ δ * (δ ^ 15) ^ 10 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left w191153 10)
        _ = δ ^ 151 := by ring
        _ ≤ δ ^ 154 := hp _ _ (by norm_num)
    calc _ ≤ δ ^ 154 + δ ^ 154 := Nat.add_le_add ha hb
      _ = 2 * δ ^ 154 := by ring
      _ ≤ δ * δ ^ 154 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ 155 := by ring
  have w051119 : 2 * ((δ ^ 2 + 1) * w957363 δ) ≤ δ ^ 155 := by
    have hk' : w957363 δ ≤ δ ^ 14 := by omega
    have h3 : δ ^ 2 + 1 ≤ δ ^ 3 := by
      have : 2 ≤ δ ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) δ)
      calc δ ^ 2 + 1 ≤ δ ^ 2 + δ ^ 2 := by omega
        _ = 2 * δ ^ 2 := by ring
        _ ≤ δ * δ ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = δ ^ 3 := by ring
    calc 2 * ((δ ^ 2 + 1) * w957363 δ) ≤ δ * (δ ^ 3 * δ ^ 14) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul h3 hk')
      _ = δ ^ 18 := by ring
      _ ≤ δ ^ 155 := hp _ _ (by norm_num)
  have hE : w802810 z δ 1 * (2 * ((δ ^ 2 + 1) * w957363 δ) + w802810 z δ 1) ≤ δ ^ 311 := by
    calc _ ≤ δ ^ 155 * (δ ^ 155 + δ ^ 155) := Nat.mul_le_mul w070485 (Nat.add_le_add w051119 w070485)
      _ = δ ^ 155 * (2 * δ ^ 155) := by ring
      _ ≤ δ ^ 155 * (δ * δ ^ 155) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = δ ^ 311 := by ring
  have hcard : (δ ^ 14 + 1) ^ 10 ≤ 2 ^ (150 * δ) := by
    calc (δ ^ 14 + 1) ^ 10 ≤ (δ ^ 15) ^ 10 := Nat.pow_le_pow_left w191153 10
      _ = δ ^ 150 := by ring
      _ ≤ (2 ^ δ) ^ 150 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 150
      _ = 2 ^ (150 * δ) := by rw [← pow_mul, mul_comm]
  have hfin : 150 * δ + δ ^ 311 ≤ δ ^ 312 := by
    have : 150 * δ ≤ δ ^ 311 := by
      calc 150 * δ ≤ δ * δ := Nat.mul_le_mul_right _ (by omega)
        _ = δ ^ 2 := by ring
        _ ≤ δ ^ 311 := hp _ _ (by norm_num)
    calc 150 * δ + δ ^ 311 ≤ δ ^ 311 + δ ^ 311 := by omega
      _ = 2 * δ ^ 311 := by ring
      _ ≤ δ * δ ^ 311 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ 312 := by ring
  unfold w198710
  calc (δ ^ 14 + 1) ^ 10 * 2 ^ (w802810 z δ 1 * (2 * ((δ ^ 2 + 1) * w957363 δ) + w802810 z δ 1))
      ≤ 2 ^ (150 * δ) * 2 ^ (δ ^ 311) :=
        Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by norm_num) hE)
    _ = 2 ^ (150 * δ + δ ^ 311) := by rw [pow_add]
    _ ≤ 2 ^ (δ ^ 312) := Nat.pow_le_pow_right (by norm_num) hfin

end w733392.X.w802212

namespace w733392.X

open MvPolynomial w733392.G w733392.E

theorem w697721 (w632523 : w873100) : w094056 := by
  intro F _ _ y q ht z δ ξ lam mu m hδ hS w871030 _ _ η hG
  classical
  obtain ⟨hz, ⟨hl, _, _, _⟩, hx, hT, _⟩ := hS
  set v : w028937 := lam (Fin.natAdd 5 (0 : Fin 5)) - lam (Fin.castAdd 5 (0 : Fin 5)) with w573381
  have hvt : aeval η v = w312948 lam η := by
    rw [w573381, map_sub]; rfl
  have w495187 : v.totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (hl _).1.totalDegree_le
    · exact (hl _).1.totalDegree_le
  have w865778 : w061632 v ≤ 2 ^ (δ ^ 2 + 1) := by
    rw [w573381, sub_eq_add_neg]
    refine (w733392.G.w688363.w932969 _ _).trans ?_
    rw [w802212.w189069, pow_succ, mul_two]
    exact Nat.add_le_add (hl _).2 (hl _).2
  have w879684 : aeval η v ≠ 0 := by
    intro h0
    have h1 : aeval η (MvPolynomial.map (algebraMap ℤ ℚ) v) = 0 := by
      rw [aeval_map_algebraMap]; exact h0
    have h2 := hG.2.2.2.2.2.2 _ h1
    rw [aeval_map_algebraMap, w573381, map_sub, hx, hx] at h2
    apply ht
    have e1 : w178212 y q (Fin.natAdd 5 (0 : Fin 5)) = q 0 := Fin.append_right y q 0
    have e2 : w178212 y q (Fin.castAdd 5 (0 : Fin 5)) = y 0 := Fin.append_left y q 0
    rw [e1, e2] at h2
    exact h2
  obtain ⟨b, w055743, w521748, hsum⟩ := w632523 F w871030 z δ 1 (δ ^ 2 + 1) ξ m η v hz hδ le_rfl (by omega) hT hG
    w495187 w865778 w879684
  set N : Polynomial w028937 := ∑ i : Fin (w957363 δ + 1), Polynomial.monomial i.val (b i) with hN
  have hcoeff : ∀ n : ℕ, N.coeff n = if h : n < w957363 δ + 1 then b ⟨n, h⟩ else 0 := by
    intro n
    rw [hN, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨n, h⟩]
      · simp
      · intro i _ hi
        rw [if_neg]
        intro e; apply hi; exact Fin.ext e
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      intro e; apply h; rw [← e]; exact i.isLt
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · rw [hcoeff 0, dif_pos (by omega)]; exact w055743
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hcoeff n, dif_neg]
    have : w957363 δ < n := by exact_mod_cast hn
    omega
  · intro n
    rw [hcoeff n]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := w521748 ⟨n, h⟩
      refine ⟨h1, by simpa using h2, ?_⟩
      refine (w802212.w688772 _ _ h3).trans ?_
      refine le_trans (Nat.mul_le_mul_right _ (w802212.w797177 _ (δ ^ 14) (by simpa using h2))) ?_
      exact w802212.w264666 z δ hz hδ
    · refine ⟨by simp, by simp, ?_⟩
      simp [w061632]
  · rw [hN, Polynomial.map_sum, Polynomial.eval_finsetSum, ← hvt]
    rw [← hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.map_monomial, Polynomial.eval_monomial]
    rfl

end w733392.X
