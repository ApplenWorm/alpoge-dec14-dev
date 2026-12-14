import P.M12966

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

namespace w938478

private theorem w796526 {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {w : η → WittVector p S} (hm : Monotone (w714333 p K n w)) {c c' : ℝ} {a : WittVector p S}
    (h : w130144 p K n w c a) (hc : c ≤ c') : w130144 p K n w c' a := by
  intro j hj
  refine hm ?_ (h j hj)
  have : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  calc c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by ring
    _ ≤ c' * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := mul_le_mul_of_nonneg_right hc this
    _ = c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by ring

private theorem w244727 {n j : ℕ} (hj : j < n) (f : Fin n → ℕ) :
    ∑ k : Fin n with j ≤ k.val, f k = f ⟨j, hj⟩ + ∑ k : Fin n with j + 1 ≤ k.val, f k := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have h : f ⟨j, hj⟩ = ∑ k : Fin n, if k = ⟨j, hj⟩ then f k else 0 := by simp
  rw [h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  by_cases h1 : k = j
  · subst h1; simp
  · have h2 : (⟨k, hk⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h => h1 (Fin.mk.inj h)
    by_cases h3 : j ≤ k
    · have h4 : j + 1 ≤ k := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ j + 1 ≤ k := by omega
      simp [h2, h3, h4]

end w938478

open w938478 in
theorem w406751 : w938478 := by
  intro w862524 w274997 w807590 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j hC hΓ hk hj₁ hjs w225853
  have w978956 : j < s + r := by omega
  obtain ⟨hmono, -, -, -, hint, w081924, hmul, -⟩ := w862524 p K (m + 1) η S w
  obtain ⟨M, hM1, hM2, hMs⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨j + 1, by omega⟩ hC
  set ν := P.w046266 z (j + 1) with hν
  change M * ν = 1 at hM1
  change ν * M = 1 at hM2
  set a := M * P.w046266 z j with w112074
  have hcol : ν * a = P.w046266 z j := by rw [w112074, ← Matrix.mul_assoc, hM2, Matrix.one_mul]
  have w579418 : ∀ c : ℕ, w130144 p K (m + 1) w c (0 : WittVector p S) := fun c => by
    have h0 := hint 0
    rw [Int.cast_zero] at h0
    exact w796526 hmono h0 (Nat.cast_nonneg _)
  have hsum : ∀ (c : ℕ) (f : Fin s ⊕ Fin r → WittVector p S), (∀ l, w130144 p K (m + 1) w c (f l)) →
      w130144 p K (m + 1) w c (∑ l, f l) := fun c f hf =>
    Finset.sum_induction f (w130144 p K (m + 1) w c) (fun x y hx hy => (w081924 c x y hx hy).1) (w579418 c)
      fun l _ => hf l
  have hx := hC.elements.1
  have w023342 : ∀ l i, w130144 p K (m + 1) w (g + g : ℕ) (P.w046266 z j l i) := by
    intro l i
    have hfr : w130144 p K (m + 1) w g (P.v761929 z j l i) := by
      unfold w308973.v761929
      split_ifs
      · exact (hx l).2 _
      · have h1 := hint 1
        rw [Int.cast_one] at h1
        exact w796526 hmono h1 (Nat.cast_nonneg _)
      · exact w579418 g
    exact hmul g g _ _ (hx l).1 hfr
  have ha : ∀ i k, w130144 p K (m + 1) w ((g + 2) ^ 3 + (g + g) : ℕ) (a i k) := by
    intro i l
    rw [w112074, Matrix.mul_apply]
    exact hsum _ _ fun l' => hmul _ _ _ _ (hMs i l') (w023342 l' l)
  set A : Finset (Fin (s + r)) := (Finset.univ.filter fun i : Fin (s + r) => j ≤ i.val)ᶜ with hA
  have hpat : ∀ i k, i ∉ A → k ∈ A → a i k = 0 := by
    intro i k hi hk
    simp only [hA, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hk
    have w918327 : ∀ l, P.w046266 z j l k = ν l k := by
      intro l
      have c1 : (k : ℕ) < j ∧ (k : ℕ) < s := ⟨hk, by omega⟩
      have c2 : (k : ℕ) < j + 1 ∧ (k : ℕ) < s := ⟨by omega, by omega⟩
      simp only [hν, w308973.w046266, w308973.v761929, c1, c2, and_self, dite_true]
    have h : a i k = (M * ν) i k := by simp only [w112074, Matrix.mul_apply, w918327]
    rw [h, hM1, Matrix.one_apply_ne]
    intro hik
    subst hik
    omega
  have w720652 : ∀ I : v174850 fun _ : Fin (s + r) => m + 1,
      ∑ i : Fin (s + r) with j ≤ i.val, w731930 p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      P.w405588 p m T (j + 1) I := by
    intro I hd
    by_cases w446455 : ∃ k, T * p ^ m ≤ w731930 p I k
    · exact Or.inl w446455
    push Not at w446455
    by_cases hb : ∑ k : Fin (s + r) with j + 1 ≤ k.val, w731930 p I k + P.y (j + 1) * p ^ m <
        (s + r - (j + 1)) * T * p ^ m
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr ?_)
    push Not at hb
    rw [w244727 w978956] at hd
    have hN : (s + r - j) * T * p ^ m = (s + r - (j + 1)) * T * p ^ m + T * p ^ m := by
      rw [show s + r - j = (s + r - (j + 1)) + 1 by omega]
      ring
    rw [hN] at hd
    have hd' : w731930 p I ⟨j, w978956⟩ + P.y j * p ^ m ≤ T * p ^ m + P.y (j + 1) * p ^ m := by omega
    have hnum := hC.w849280.2.2.2.2.2.1 ⟨j, w978956⟩ hj₁ hjs
    simp only at hnum
    set σ := P.σ (j + 1)
    have hmem : (⟨j, w978956⟩ : Fin (s + r)) ∈ Finset.univ := Finset.mem_univ _
    have hE : ∑ k ∈ Finset.univ.erase ⟨j, w978956⟩, σ k * w731930 p I k ≤
        ∑ k ∈ Finset.univ.erase ⟨j, w978956⟩, σ k * (T * p ^ m) :=
      Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (w446455 k).le
    have hS1 := (Finset.add_sum_erase Finset.univ (fun k => σ k * w731930 p I k) hmem).symm
    have hS2 : (∑ k, σ k) * (T * p ^ m) = σ ⟨j, w978956⟩ * (T * p ^ m) +
        ∑ k ∈ Finset.univ.erase ⟨j, w978956⟩, σ k * (T * p ^ m) := by
      rw [Finset.sum_mul]
      exact (Finset.add_sum_erase _ (fun k => σ k * (T * p ^ m)) hmem).symm
    have w242643 := Nat.mul_le_mul_left (σ ⟨j, w978956⟩) hd'
    have w683593 := Nat.mul_le_mul_right (p ^ m) hnum
    rw [hS1]
    nlinarith
  have w635002 : ∀ I : v174850 fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
      ∑ i ∈ Aᶜ, w731930 p I i < (s + r - j) * T * p ^ m - P.y j * p ^ m → (w578634 p m z.x ν Q).coeff I ∈ 𝔅 := by
    intro I hI hd
    rw [hA, compl_compl] at hd
    exact w225853 ⟨I, hI, w720652 I (by omega), rfl⟩
  intro I hI w387345
  have h := w807590 w862524 w274997 p m Γ (θ' + 1) ((g + 2) ^ 3 + (g + g)) ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S
    (Fin s ⊕ Fin r) (Fin (s + r)) η Q z.x ν a A w 𝔅 hΓ ha hpat w635002 I hI (by rw [hA, compl_compl]; omega)
  rw [hcol] at h
  refine mul_le_mul' le_rfl (hmono ?_) h
  have hθ : θ' + 1 ≤ g + k + 2 := by omega
  have hn : 2 ≤ g + k + 2 := by omega
  have h3 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : g + g ≤ (g + k + 2) ^ 3 := by
    have e : (g + k + 2) ^ 3 = (g + k + 2) * (g + k + 2) * (g + k + 2) := by ring
    have h5 : 2 * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) := Nat.mul_le_mul_right _ hn
    have w911673 : (g + k + 2) * (g + k + 2) ≤ (g + k + 2) * (g + k + 2) * (g + k + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc : (g + 2) ^ 3 + (g + g) ≤ (g + k + 2) ^ 4 := by
    have : (g + k + 2) ^ 4 = (g + k + 2) * (g + k + 2) ^ 3 := by ring
    nlinarith
  have hb : ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
    calc ((g + 2) ^ 3 + (g + g)) * (θ' + 1) ≤ (g + k + 2) ^ 4 * (g + k + 2) := Nat.mul_le_mul hc hθ
      _ = (g + k + 2) ^ 5 := by ring
  exact_mod_cast hb

end w439130.w078010
