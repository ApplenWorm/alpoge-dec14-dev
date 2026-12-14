import Mathlib
import P.M10237

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w047935

open MvPowerSeries w733392.w556726 w733392.w556726.Z w733392.w556726.w649762 w733392.w556726.w123888

noncomputable section

def w632196 (i : Fin 4) (k : ℕ) : w704041 :=
  if k % 2 = 0 then w139685 i ^ (k / 2) else w139685 i ^ ((k - 3) / 2) * w491099 i

def v040221 (J : Finset (Fin 4)) (K : ℕ) (n : ↥J → Fin (K + 1)) : w704041 := ∏ i : ↥J, w632196 i (n i)

theorem w835380 (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) (h : w358478 J K a b)
    (hb : ∀ i, b i ≤ 1) :
    v454453 a b = v040221 J K (fun i => ⟨2 * a i + 3 * b i, Nat.lt_succ_of_le (h.2 i)⟩) := by
  rw [v454453, v040221, Finset.prod_coe_sort J (fun i => w632196 i (2 * a i + 3 * b i))]
  symm
  rw [Finset.prod_subset (Finset.subset_univ J)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [w632196]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb i) with h0 | h1
    · rw [h0]
      have : (2 * a i + 3 * 0) % 2 = 0 := by omega
      rw [if_pos this, show (2 * a i + 3 * 0) / 2 = a i by omega]
      simp
    · rw [h1]
      have : ¬ (2 * a i + 3 * 1) % 2 = 0 := by omega
      rw [if_neg this, show (2 * a i + 3 * 1 - 3) / 2 = a i by omega, pow_one]
  · intro i _ hi
    rw [(h.1 i hi).1, (h.1 i hi).2]
    simp [w632196]

theorem w705903 {l : ℂ} (Λ : v885827 l) (i : Fin 4) : (Λ.w249014 i).natDegree < 4 := by
  have := w930836 (Λ.w683382 i) (v150566 l)
  rw [v885827.w249014]
  omega

theorem reduce {l : ℂ} (Λ : v885827 l) (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V]
    [Module ℂ V] (Ψ : w704041 →ₗ[ℂ] V)
    (hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (w491099 i ^ 2 - Polynomial.aeval (w139685 i) (Λ.w249014 i))) = 0) :
    ∀ a b, w358478 J K a b → Ψ (v454453 a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (v040221 J K n)) := by
  classical
  have main : ∀ N, ∀ a b, ∑ i, b i = N → w358478 J K a b →
      Ψ (v454453 a b) ∈ Submodule.span ℂ (Set.range fun n => Ψ (v040221 J K n)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a b hN h
      by_cases hb : ∀ i, b i ≤ 1
      · rw [w835380 J K a b h hb]
        exact Submodule.subset_span ⟨_, rfl⟩
      · push Not at hb
        obtain ⟨i, hi⟩ := hb
        have w028466 : i ∈ J := by
          by_contra hn
          have := (h.1 i hn).2
          omega
        set b' : Fin 4 → ℕ := Function.update b i (b i - 2) with hb'
        have w917417 : b = b' + Pi.single i 2 := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [hb']
            omega
          · simp [hb', hj]
        have hsum : ∑ j, b j = ∑ j, b' j + 2 := by
          rw [w917417]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib]
          simp
        have w295639 : v454453 a b = v454453 a b' * w491099 i ^ 2 := by
          rw [w917417, show a = a + 0 by simp, w157984, ← Pi.single_zero i, w425744]
          simp
        have w062960 : ∀ k : ℕ, k ≤ 3 → Ψ (v454453 (a + Pi.single i k) b') ∈
            Submodule.span ℂ (Set.range fun n => Ψ (v040221 J K n)) := by
          intro k hk
          refine ih (∑ j, b' j) (by omega) _ _ rfl ⟨fun j hj => ?_, fun j => ?_⟩
          · have hji : j ≠ i := fun e => hj (e ▸ w028466)
            simp [hb', hji, (h.1 j hj).1, (h.1 j hj).2]
          · have := h.2 j
            by_cases hj : j = i
            · subst hj
              simp [hb']
              omega
            · simp [hb', hj]
              omega
        have w459568 := hΨ (v454453 a b') i w028466
        rw [mul_sub, map_sub, sub_eq_zero] at w459568
        rw [w295639, w459568, Polynomial.aeval_eq_sum_range' (w705903 Λ i), Finset.mul_sum,
          map_sum]
        refine Submodule.sum_mem _ fun k hk => ?_
        have w809222 : k ≤ 3 := by
          have := Finset.mem_range.mp hk
          omega
        rw [mul_smul_comm, map_smul]
        refine Submodule.smul_mem _ _ ?_
        have : v454453 a b' * w139685 i ^ k = v454453 (a + Pi.single i k) b' := by
          rw [show b' = b' + 0 by simp, w157984, ← Pi.single_zero i, w425744]
          simp
        rw [this]
        exact w062960 k w809222
  intro a b h
  exact main _ a b rfl h

theorem w495776 (J : Finset (Fin 4)) (K : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (Ψ : w704041 →ₗ[ℂ] V) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun n => Ψ (v040221 J K n))) ≤ (K + 1) ^ J.card := by
  have := finrank_range_le_card (R := ℂ) (fun n : ↥J → Fin (K + 1) => Ψ (v040221 J K n))
  rw [Set.finrank] at this
  simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using this

def w296451 (σ T' k : ℕ) {m : ℕ} (j : Fin m) : ℕ := if (j : ℕ) < σ then k * T' else k

def w301825 {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (ν j : ℕ)

theorem w591371 {m : ℕ} (a : Fin m → ℕ) (ν : (j : Fin m) → Fin (a j)) (j : Fin m) :
    w301825 a ν j = ν j := rfl

theorem w734827 {m : ℕ} (a : Fin m → ℕ) : Function.Injective (w301825 a) := by
  intro ν ν' h
  funext j
  exact Fin.ext (by rw [← w591371, ← w591371, h])

theorem w856793 (σ T' k : ℕ) {m : ℕ} (hm : m ≤ 4) (hk : 1 ≤ k) (hT : 1 ≤ T')
    (ν : (j : Fin m) → Fin (w296451 σ T' k j)) :
    Finsupp.weight (wt σ T') (w301825 (w296451 σ T' k) ν) < 4 * k * T' := by
  rw [w344183]
  have w220495 : ∀ j : Fin m, w301825 (w296451 σ T' k) ν j * wt σ T' j ≤ k * T' - 1 := by
    intro j
    rw [w591371]
    have hν := (ν j).isLt
    unfold w296451 at hν
    unfold wt
    split_ifs at hν ⊢ with h
    · omega
    · have : (ν j : ℕ) ≤ k - 1 := by omega
      calc (ν j : ℕ) * T' ≤ (k - 1) * T' := Nat.mul_le_mul_right _ this
        _ = k * T' - T' := by rw [Nat.sub_mul, one_mul]
        _ ≤ k * T' - 1 := by omega
  have hs := Finset.sum_le_card_nsmul Finset.univ _ _ (fun j _ => w220495 j)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have w602379 : 1 ≤ k * T' := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : m * (k * T' - 1) ≤ 4 * (k * T' - 1) := Nat.mul_le_mul_right _ hm
  have e : 4 * k * T' = 4 * (k * T') := by ring
  rw [e]
  omega

theorem w320888 (σ T' k : ℕ) {m : ℕ} (hσ : σ ≤ m) :
    Fintype.card ((j : Fin m) → Fin (w296451 σ T' k j)) = k ^ m * T' ^ σ := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  show ∏ i : Fin m, (if (i : ℕ) < σ then k * T' else k) = _
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < σ then k * T' else k) m]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hσ
  rw [Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range σ, (if x < σ then k * T' else k) = (k * T') ^ σ := by
    rw [Finset.prod_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx), Finset.prod_const,
      Finset.card_range]
  have h2 : ∏ x ∈ Finset.range r, (if σ + x < σ then k * T' else k) = k ^ r := by
    rw [Finset.prod_congr rfl fun x _ => if_neg (by omega), Finset.prod_const, Finset.card_range]
  rw [h1, h2, mul_pow, pow_add]
  ring

end

end w733392.w556726.w047935
