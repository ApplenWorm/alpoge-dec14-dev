import Mathlib
import P.M55539
import P.M78991

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w649762

open w733392.w556726 w733392.w556726.Z Module

noncomputable section

variable {l : ℂ} (Λ : v885827 l)

theorem w200681 {i : Fin 4} (hi : (i : ℕ) < 2) : Λ.w683382 i = Λ.L1 := by
  simp [v885827.w683382, hi]

theorem w667009 {i : Fin 4} (hi : ¬ (i : ℕ) < 2) : Λ.w683382 i = Λ.L2 := by
  simp [v885827.w683382, hi]

theorem w185052 (j : Fin 4) {t : ℂ} (ht : t ∈ (Λ.w683382 j).lattice) :
    Pi.single j t ∈ Λ.w156585 := by
  rw [v885827.w156585, AddSubgroup.mem_pi]
  intro i _
  by_cases hij : i = j
  · subst hij; simpa using ht
  · simp [hij]

theorem w250749 {J : Finset (Fin 4)} {x : Fin 4 → ℂ} (hx : x ∈ w736387 Λ J) (i : Fin 4) :
    x i ∈ (Λ.w683382 i).lattice := by
  have h1 : x ∈ Λ.w156585 := (AddSubgroup.mem_inf.mp hx).1
  rw [v885827.w156585, AddSubgroup.mem_pi] at h1
  exact h1 i (Set.mem_univ i)

theorem w783438 (hN : Λ.N ≠ 0) : (Λ.M.det : ℂ) ≠ 0 := by
  have : Λ.M.det ≠ 0 := fun h => hN (by simp [v885827.N, h])
  exact_mod_cast this

theorem w927768 (u : Fin 2 → ℂ) :
    Matrix.toLin' Λ.w309980 u = ![(Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1,
      (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1, u 0, u 1] := by
  funext k
  fin_cases k <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, v885827.w309980, Fin.sum_univ_two]

theorem w837059 (m K s : ℕ) (hs : 1 ≤ s) (h : m * (K ^ 2 + 1) ^ s ≤ K ^ 3) : m ≤ K := by
  have h1 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ s := Nat.le_self_pow (by omega) _
  have h2 : m * (K ^ 2 + 1) ≤ K ^ 3 := le_trans (Nat.mul_le_mul_left _ h1) h
  by_contra hc
  push Not at hc
  have : (K + 1) * (K ^ 2 + 1) ≤ m * (K ^ 2 + 1) := Nat.mul_le_mul_right _ hc
  nlinarith

theorem w369051 (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (v : Fin 4 → ℂ) (w961853 : v ≠ 0) (w002246 : v ∈ Λ.w925005) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (v799669 J) (ℂ ∙ v)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ w736387 Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  let f : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then ‖v k‖ ^ 2 else (Λ.N : ℝ) * ‖v k‖ ^ 2
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ 0⟩
  have w029106 : ∀ k, f k = 0 → v k = 0 := by
    intro k hk
    simp only [f] at hk
    split_ifs at hk
    · simpa using hk
    · have : ‖v k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
  have w001537 : ∀ k, 0 ≤ f k := fun k => by
    simp only [f]; split_ifs <;> positivity
  have w361038 : v j ≠ 0 := by
    intro w361038
    apply w961853
    funext k
    apply w029106
    have h1 := hj k (Finset.mem_univ k)
    have h2 : f j = 0 := by simp [f, w361038]
    linarith [w001537 k]
  set J := Finset.univ.erase j with w513829
  have w138800 : j ∉ J := Finset.notMem_erase j _
  have w924582 : ∀ y : Fin 4 → ℂ, y j = 0 → y ∈ v799669 J := by
    intro y hy k hk
    have : k = j := by
      by_contra hkj
      exact hk (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    rw [this, hy]
  have hc : IsCompl (v799669 J) (ℂ ∙ v) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
      have : a * v j = 0 := by simpa using hx j w138800
      rcases mul_eq_zero.mp this with h | h
      · rw [h, zero_smul]
      · exact absurd h w361038
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨x - (x j / v j) • v, w924582 _ ?_, (x j / v j) • v,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), by abel⟩
      simp [w361038]
  have w424751 : ∀ x, proj hc x = x - (x j / v j) • v := by
    intro x
    apply w604747 hc (w924582 _ (by simp [w361038]))
    rw [sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hWV : ¬ Λ.w925005 ≤ ℂ ∙ v := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [w857708, finrank_span_singleton w961853] at this
    omega
  have hs := w815583 Λ hc hWV
  have w380577 : J.card = 3 := by
    rw [w513829, Finset.card_erase_of_mem (Finset.mem_univ j)]; rfl
  obtain ⟨m, hm1, w944736, w062960⟩ := w986759 Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [w380577] at w944736
  have w895501 := w837059 m K _ hs w944736
  obtain ⟨u, hu⟩ := w002246
  rw [w927768] at hu
  have w733208 : v 0 = (Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have w501216 : v 1 = (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have w206100 : v 2 = u 0 := by rw [← hu]; rfl
  have w377627 : v 3 = u 1 := by rw [← hu]; rfl
  have w557112 := w783438 Λ hN
  have w077111 : ∃ i : Fin 4, ((i : ℕ) < 2 ↔ ¬ (j : ℕ) < 2) ∧ v i ≠ 0 := by
    by_cases w723305 : (j : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : v 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : v 3 = 0 := hno 3 (by simp <;> omega)
      apply w961853
      rw [w206100] at h2
      rw [w377627] at h3
      funext k
      fin_cases k
      · simp [w733208, h2, h3]
      · simp [w501216, h2, h3]
      · simp [w206100, h2]
      · simp [w377627, h3]
    · by_contra hno
      push Not at hno
      have h0 : v 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : v 1 = 0 := hno 1 (by simp <;> omega)
      apply w961853
      rw [w733208] at h0
      rw [w501216] at h1
      rw [Matrix.det_fin_two] at w557112
      push_cast at w557112
      have hu0 : u 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * h0 - (Λ.M 0 1 : ℂ) * h1
        exact (mul_eq_zero.mp this).resolve_left w557112
      have hu1 : u 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * h1 - (Λ.M 1 0 : ℂ) * h0
        exact (mul_eq_zero.mp this).resolve_left w557112
      funext k
      fin_cases k
      · simp [w733208, hu0, hu1]
      · simp [w501216, hu0, hu1]
      · simp [w206100, hu0]
      · simp [w377627, hu1]
  obtain ⟨i, hib, w731994⟩ := w077111
  have hij : i ≠ j := by
    rintro rfl
    tauto
  have hβ : ∀ t ∈ (Λ.w683382 j).lattice, ((m : ℂ) * v i / v j) * t ∈ (Λ.w683382 i).lattice := by
    intro t ht
    have := w250749 Λ (w062960 _ (w185052 Λ j ht)) i
    rw [w424751] at this
    have e : (((m : ℂ) • ((Pi.single j t : Fin 4 → ℂ) - ((Pi.single j t : Fin 4 → ℂ) j / v j) • v) :
        Fin 4 → ℂ) i) =
        -(((m : ℂ) * v i / v j) * t) := by
      simp [Pi.single_apply, hij]
      ring
    rw [e] at this
    simpa using (Λ.w683382 i).lattice.neg_mem this
  have w713276 : ((m : ℂ) * v i / v j) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this w731994) w361038
  have hfi := hj i (Finset.mem_univ i)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left w895501 2
  by_cases w723305 : (j : ℕ) < 2
  · have w114827 : ¬ (i : ℕ) < 2 := fun h => (hib.mp h) w723305
    rw [w200681 Λ w723305, w667009 Λ w114827] at hβ
    obtain ⟨k, hk⟩ := w739847 Λ hN hE _ hβ
    have w532320 : k ≠ 0 := by rintro rfl; exact w713276 (by rw [hk]; simp)
    simp only [f, if_pos w723305, if_neg w114827] at hfi
    exact le_trans (w604681 m Λ.N k _ _ w361038 hk.symm w532320 hfi) hmm
  · have w114827 : (i : ℕ) < 2 := hib.mpr w723305
    rw [w667009 Λ w723305, w200681 Λ w114827] at hβ
    obtain ⟨k, hk, w624311⟩ := w035309 Λ hE _ hβ
    have w532320 : k ≠ 0 := by rintro rfl; exact w713276 (by rw [hk]; simp)
    simp only [f, if_neg w723305, if_pos w114827] at hfi
    exact le_trans (w078103 m Λ.N k _ _ w361038 hk.symm w532320 w624311 (Nat.one_le_iff_ne_zero.mpr hN) hfi) hmm

end

end w733392.w556726.w649762

namespace w733392.w556726.w649762

open w733392.w556726 w733392.w556726.Z Module

noncomputable section

variable {l : ℂ} (Λ : v885827 l)

theorem w831392 (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (k : Fin 4) (t : ℂ) :
    ℓ (Pi.single k t) = t * ℓ (Pi.single k 1) := by
  have : (Pi.single k t : Fin 4 → ℂ) = t • Pi.single k 1 := by
    funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [this, map_smul, smul_eq_mul]

theorem w139033 (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (x : Fin 4 → ℂ) :
    ℓ x = ∑ k, x k * ℓ (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => w831392 ℓ k (x k)

theorem w133533 (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (hℓ : ℓ ≠ 0) (hW : Λ.w925005 ≤ LinearMap.ker ℓ) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (v799669 J) (LinearMap.ker ℓ)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ w736387 Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  set c : Fin 4 → ℂ := fun k => ℓ (Pi.single k 1) with w839225
  have w099914 : ∀ x, ℓ x = ∑ k, x k * c k := w139033 ℓ
  let g : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then (Λ.N : ℝ) * ‖c k‖ ^ 2 else ‖c k‖ ^ 2
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hg0 : ∀ k, g k = 0 → c k = 0 := by
    intro k hk
    simp only [g] at hk
    split_ifs at hk
    · have : ‖c k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
    · simpa using hk
  have w189015 : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs <;> positivity
  have hci : c i ≠ 0 := by
    intro hci
    apply hℓ
    refine LinearMap.ext fun x => ?_
    rw [w099914]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := hi k (Finset.mem_univ k)
    have h2 : g i = 0 := by simp [g, hci]
    rw [hg0 k (by linarith [w189015 k]), mul_zero]
  have hw1 := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.w309980) ![1, 0])
  have w503105 := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.w309980) ![0, 1])
  rw [LinearMap.mem_ker, w099914, w927768] at hw1 w503105
  simp [Fin.sum_univ_four] at hw1 w503105
  have w557112 := w783438 Λ hN
  rw [Matrix.det_fin_two] at w557112
  push_cast at w557112
  have w077111 : ∃ j : Fin 4, ((j : ℕ) < 2 ↔ ¬ (i : ℕ) < 2) ∧ c j ≠ 0 := by
    by_cases w114827 : (i : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : c 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : c 3 = 0 := hno 3 (by simp <;> omega)
      rw [h2] at hw1
      rw [h3] at w503105
      have hc0 : c 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * hw1 - (Λ.M 1 0 : ℂ) * w503105
        exact (mul_eq_zero.mp this).resolve_left w557112
      have hc1 : c 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * w503105 - (Λ.M 0 1 : ℂ) * hw1
        exact (mul_eq_zero.mp this).resolve_left w557112
      apply hci
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hc0
      · exact hc1
    · by_contra hno
      push Not at hno
      have h0 : c 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : c 1 = 0 := hno 1 (by simp <;> omega)
      rw [h0, h1] at hw1 w503105
      simp at hw1 w503105
      apply hci
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · exact hw1
      · exact w503105
  obtain ⟨j, w246939, hcj⟩ := w077111
  have hij : j ≠ i := by
    rintro rfl
    tauto
  set J : Finset (Fin 4) := {i} with w513829
  have w924582 : ∀ y : Fin 4 → ℂ, (∀ k, k ≠ i → y k = 0) → y ∈ v799669 J := by
    intro y hy k hk
    exact hy k (by simpa [w513829] using hk)
  have w523213 : ∀ x : Fin 4 → ℂ, x ∈ v799669 J → ℓ x = x i * c i := by
    intro x hx
    rw [w099914, Finset.sum_eq_single i]
    · intro k _ hki
      rw [hx k (by simpa [w513829] using hki), zero_mul]
    · simp
  have hc : IsCompl (v799669 J) (LinearMap.ker ℓ) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxk
      rw [LinearMap.mem_ker, w523213 x hx] at hxk
      have hxi : x i = 0 := (mul_eq_zero.mp hxk).resolve_right hci
      funext k
      by_cases hki : k = i
      · rw [hki, hxi]; rfl
      · exact hx k (by simpa [w513829] using hki)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨(ℓ x / c i) • Pi.single i 1, w924582 _ ?_,
        x - (ℓ x / c i) • Pi.single i 1, ?_, by abel⟩
      · intro k hk; simp [hk]
      · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
        simp only [c] at hci ⊢
        field_simp
        ring
  have w424751 : ∀ x, proj hc x = (ℓ x / c i) • Pi.single i 1 := by
    intro x
    apply w604747 hc (w924582 _ (fun k hk => by simp [hk]))
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    simp only [c] at hci ⊢
    field_simp
    ring
  have hs := w575875 Λ hc hW
  obtain ⟨m, hm1, w944736, w062960⟩ := w986759 Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [hs, pow_zero, mul_one, w513829, Finset.card_singleton, pow_one] at w944736
  have hβ : ∀ t ∈ (Λ.w683382 j).lattice, ((m : ℂ) * c j / c i) * t ∈ (Λ.w683382 i).lattice := by
    intro t ht
    have := w250749 Λ (w062960 _ (w185052 Λ j ht)) i
    rw [w424751, w831392] at this
    have e : (((m : ℂ) • ((t * ℓ (Pi.single j 1) / c i) • (Pi.single i 1 : Fin 4 → ℂ)) :
        Fin 4 → ℂ) i) = ((m : ℂ) * c j / c i) * t := by
      simp [c]
      ring
    rwa [e] at this
  have w713276 : ((m : ℂ) * c j / c i) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this hcj) hci
  have w163131 := hi j (Finset.mem_univ j)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left w944736 2
  by_cases w114827 : (i : ℕ) < 2
  · have w723305 : ¬ (j : ℕ) < 2 := fun h => (w246939.mp h) w114827
    rw [w667009 Λ w723305, w200681 Λ w114827] at hβ
    obtain ⟨k, hk, w624311⟩ := w035309 Λ hE _ hβ
    have w532320 : k ≠ 0 := by rintro rfl; exact w713276 (by rw [hk]; simp)
    simp only [g, if_neg w723305, if_pos w114827] at w163131
    exact le_trans (w078103 m Λ.N k _ _ hci hk.symm w532320 w624311 (Nat.one_le_iff_ne_zero.mpr hN) w163131) hmm
  · have w723305 : (j : ℕ) < 2 := w246939.mpr w114827
    rw [w200681 Λ w723305, w667009 Λ w114827] at hβ
    obtain ⟨k, hk⟩ := w739847 Λ hN hE _ hβ
    have w532320 : k ≠ 0 := by rintro rfl; exact w713276 (by rw [hk]; simp)
    simp only [g, if_pos w723305, if_neg w114827] at w163131
    exact le_trans (w604681 m Λ.N k _ _ hci hk.symm w532320 w163131) hmm

end

end w733392.w556726.w649762

namespace w733392.w556726.w649762

open w733392.w556726 w733392.w556726.Z Module

noncomputable section

variable {l : ℂ} (Λ : v885827 l)

theorem w762283 (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (m : ℕ) (x : ℤ) (hx : ∀ t ∈ Λ.L1.lattice, ((m : ℂ) * x / Λ.M.det) * t ∈ Λ.L2.lattice) :
    Λ.M.det ∣ (m : ℤ) * x := by
  obtain ⟨k, hk⟩ := w739847 Λ hN hE _ hx
  have hd := w783438 Λ hN
  refine ⟨k, ?_⟩
  rw [div_eq_iff hd] at hk
  have : (((m : ℤ) * x : ℤ) : ℂ) = ((Λ.M.det * k : ℤ) : ℂ) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hk]; ring
  exact Int.cast_injective this

theorem w648199 (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (v799669 J) Λ.w925005) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.w156585, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ w736387 Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hd := w783438 Λ hN
  have w223204 : (Λ.M.det : ℂ) = (Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  set Δ : ℂ := (Λ.M.det : ℂ) with hΔ
  set a : ℂ := (Λ.M 0 0 : ℂ)
  set b : ℂ := (Λ.M 0 1 : ℂ)
  set c : ℂ := (Λ.M 1 0 : ℂ)
  set d : ℂ := (Λ.M 1 1 : ℂ)
  set J : Finset (Fin 4) := {2, 3} with w513829
  have w924582 : ∀ y : Fin 4 → ℂ, y 0 = 0 → y 1 = 0 → y ∈ v799669 J := by
    intro y h0 h1 k hk
    fin_cases k
    · exact h0
    · exact h1
    · exact absurd (by simp [w513829]) hk
    · exact absurd (by simp [w513829]) hk
  have w012153 : ∀ u : Fin 2 → ℂ, ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1] ∈ Λ.w925005 := by
    intro u
    have := LinearMap.mem_range_self (Matrix.toLin' Λ.w309980) u
    rwa [w927768] at this
  have hc : IsCompl (v799669 J) Λ.w925005 := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxW
      obtain ⟨u, hu⟩ := hxW
      rw [w927768] at hu
      have h0 : a * u 0 + b * u 1 = 0 := by rw [← hx 0 (by simp [w513829]), ← hu]; rfl
      have h1 : c * u 0 + d * u 1 = 0 := by rw [← hx 1 (by simp [w513829]), ← hu]; rfl
      have hu0 : u 0 = 0 := by
        have : Δ * u 0 = 0 := by rw [w223204]; linear_combination d * h0 - b * h1
        exact (mul_eq_zero.mp this).resolve_left hd
      have hu1 : u 1 = 0 := by
        have : Δ * u 1 = 0 := by rw [w223204]; linear_combination a * h1 - c * h0
        exact (mul_eq_zero.mp this).resolve_left hd
      rw [← hu]
      funext k
      fin_cases k <;> simp [hu0, hu1]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      set u : Fin 2 → ℂ := ![(d * x 0 - b * x 1) / Δ, (-(c * x 0) + a * x 1) / Δ]
      refine Submodule.mem_sup.mpr ⟨x - ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1],
        w924582 _ ?_ ?_, _, w012153 u, by abel⟩
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [w223204]; ring
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [w223204]; ring
  have hs := w575875 Λ hc le_rfl
  obtain ⟨m, hm1, w944736, w062960⟩ := w986759 Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  have w380577 : J.card = 2 := by rw [w513829]; rfl
  rw [hs, pow_zero, mul_one, w380577] at w944736
  have w831488 : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.w683382 0).lattice := fun t ht => by
    rw [w200681 Λ (by decide)]; exact ht
  have w724209 : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.w683382 1).lattice := fun t ht => by
    rw [w200681 Λ (by decide)]; exact ht
  have w347809 : (Λ.w683382 2) = Λ.L2 := w667009 Λ (by decide)
  have w789047 : (Λ.w683382 3) = Λ.L2 := w667009 Λ (by decide)
  have hp0 : ∀ t : ℂ, proj hc (Pi.single 0 t) = ![0, 0, -(d * t / Δ), c * t / Δ] := by
    intro t
    apply w604747 hc (w924582 _ rfl rfl)
    have := w012153 ![d * t / Δ, -(c * t / Δ)]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [w223204] <;> ring
  have hp1 : ∀ t : ℂ, proj hc (Pi.single 1 t) = ![0, 0, b * t / Δ, -(a * t / Δ)] := by
    intro t
    apply w604747 hc (w924582 _ rfl rfl)
    have := w012153 ![-(b * t / Δ), a * t / Δ]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [w223204] <;> ring
  have w672845 : ∀ i j, Λ.M.det ∣ (m : ℤ) * Λ.M i j := by
    intro i j
    apply w762283 Λ hN hE m
    intro t ht
    have h0 := w062960 _ (w185052 Λ 0 (w831488 t ht))
    have h1 := w062960 _ (w185052 Λ 1 (w724209 t ht))
    rw [hp0] at h0
    rw [hp1] at h1
    have w058862 := w250749 Λ h0 2
    have w177847 := w250749 Λ h0 3
    have w903376 := w250749 Λ h1 2
    have w227430 := w250749 Λ h1 3
    rw [w347809] at w058862 w903376
    rw [w789047] at w177847 w227430
    simp at w058862 w177847 w903376 w227430
    fin_cases i <;> fin_cases j
    · convert w227430 using 1; simp only [a, Δ]; simp; ring
    · convert w903376 using 1; simp only [b, Δ]; simp; ring
    · convert w177847 using 1; simp only [c, Δ]; simp; ring
    · convert w058862 using 1; simp only [d, Δ]; simp; ring
  have h1 := w852065 Λ (m : ℤ) Λ.M.det w672845
  have h2 : (Λ.N : ℤ) ∣ (m : ℤ) := Int.natAbs_dvd.mpr h1
  have h3 : Λ.N ∣ m := Int.natCast_dvd_natCast.mp h2
  exact le_trans (Nat.le_of_dvd (by omega) h3) w944736

end

end w733392.w556726.w649762

namespace w733392.w556726.Z

open w733392.w556726 w733392.w556726.w649762 Module

theorem w084788 : w276141 := by
  intro l Λ D V hV hE H
  classical
  by_cases hN : Λ.N = 0
  · rw [hN]; exact Nat.zero_le _
  set K := 144 * D with w423438
  have hK : 1 ≤ K := by
    by_contra hK0
    have w463027 : K = 0 := by omega
    obtain ⟨w847787, h0⟩ := w777993 V
    have w632629 : w847787.card ≠ 0 := by
      intro hc
      rw [Finset.card_eq_zero] at hc
      subst hc
      apply hV
      have := h0.sup_eq_top
      rwa [w796361, bot_sup_eq] at this
    have := H w847787 h0 {0}
      (fun γ hγ => ⟨0, Λ.w156585.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [w463027] at this
    simp [zero_pow w632629] at this
  suffices h2 : Λ.N ≤ K ^ 2 from le_trans h2 (Nat.pow_le_pow_right hK (by norm_num))
  by_cases hWV : Λ.w925005 ≤ V
  · by_cases hVW : V ≤ Λ.w925005
    · obtain rfl : V = Λ.w925005 := le_antisymm hVW hWV
      exact w648199 Λ hN hE K H
    · obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.mpr hV)
      have hlt : Λ.w925005 < V := lt_of_le_of_ne hWV (fun h => hVW (h ▸ le_rfl))
      have h3 : 3 ≤ finrank ℂ V := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        rw [w857708] at this
        omega
      have w441061 : LinearMap.ker ℓ ≠ ⊤ := fun h => hℓ (LinearMap.ker_eq_top.mp h)
      have h4 : finrank ℂ (LinearMap.ker ℓ) ≤ 3 := by
        have := Submodule.finrank_lt w441061
        simp at this
        omega
      have w833412 : V = LinearMap.ker ℓ := Submodule.eq_of_le_of_finrank_le hle (by omega)
      subst w833412
      exact w133533 Λ hN hE ℓ hℓ hWV K H
  · obtain ⟨w847787, h0⟩ := w777993 V
    have hs := w815583 Λ h0 hWV
    have hb := H w847787 h0 {0}
      (fun γ hγ => ⟨0, Λ.w156585.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [Finset.card_singleton, one_mul] at hb
    have w846345 : 3 ≤ w847787.card := by
      by_contra hlt
      push Not at hlt
      have h1 : K ^ w847787.card ≤ K ^ 2 := Nat.pow_le_pow_right hK (by omega)
      have h2 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ sig Λ h0 := Nat.le_self_pow (by omega) _
      omega
    have hdim := Submodule.finrank_add_eq_of_isCompl h0
    rw [w394898, Module.finrank_fin_fun] at hdim
    have hV1 : finrank ℂ V ≤ 1 := by omega
    have w225447 : Λ.w925005 ⊓ V ≠ ⊥ := by
      intro hbot
      rw [w260061 Λ h0 hbot] at hb
      have w984489 : w847787.card ≤ 4 := by
        have := Finset.card_le_univ w847787
        simpa using this
      have h1 : K ^ w847787.card ≤ K ^ 4 := Nat.pow_le_pow_right hK w984489
      nlinarith
    obtain ⟨v, w242532, w961853⟩ := (Submodule.ne_bot_iff _).mp w225447
    have w012497 : v ∈ V := (Submodule.mem_inf.mp w242532).2
    have w002246 : v ∈ Λ.w925005 := (Submodule.mem_inf.mp w242532).1
    have w833412 : V = ℂ ∙ v := by
      symm
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr w012497)
      rw [finrank_span_singleton w961853]
      exact hV1
    subst w833412
    exact w369051 Λ hN hE v w961853 w002246 K H

end w733392.w556726.Z
