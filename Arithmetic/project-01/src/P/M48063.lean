import Mathlib
import P.M16618

set_option autoImplicit false
namespace w230523

private def w144726 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
    (ω : ι → ℤ) (n : ℕ) : Submodule ℂ (Fin r → ℂ) where
  carrier := {ξ | ∀ j : ℤ, ∀ a ∈ L, ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w011396 ω + w011396 a) = 0}
  add_mem' := by
    intro ξ ζ hξ hζ j a ha
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hξ j a ha,
      hζ j a ha, add_zero]
  zero_mem' := by
    intro j a ha
    simp
  smul_mem' := by
    intro c ξ hξ j a ha
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      hξ j a ha, mul_zero]

private lemma w506231 {ι : Type} (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
    (L : AddSubgroup (ι → ℤ)) (ω : ι → ℤ) (n : ℕ) :
    w144726 r f L ω (n + 1) ≤ w144726 r f L ω n := by
  intro ξ hξ j a ha
  have h := hξ (2 * j) a ha
  have w167635 : ((2 * j : ℤ) : ℝ) / 2 ^ (n + 1) = (j : ℝ) / 2 ^ n := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [w167635] at h
  exact h

theorem w348219 : v191352 → w771673 → w790561 := by
  intro hA1 w133273 ι _ _ E J r f L N ω W hN hL hf hW hξ
  set V := w144726 r f L ω
  have hanti : Antitone V := antitone_nat_of_succ_le (w506231 r f L ω)
  have w713276 : ∀ n, V n ≠ ⊥ := by
    intro n h
    obtain ⟨ξ, w218222, w270489⟩ := hξ n
    have hmem : ξ ∈ V n := w270489
    rw [h, Submodule.mem_bot] at hmem
    exact w218222 hmem
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ n, Module.finrank ℂ (V n₀) ≤ Module.finrank ℂ (V n) := by
    obtain ⟨n₀, h⟩ := Nat.sInf_mem (Set.range_nonempty fun n => Module.finrank ℂ (V n))
    refine ⟨n₀, fun n => ?_⟩
    have h' : Module.finrank ℂ (V n₀) = _ := h
    rw [h']
    exact Nat.sInf_le ⟨n, rfl⟩
  have w264725 : ∀ n, V n₀ ≤ V n := by
    intro n
    have hmax : V (max n n₀) = V n₀ :=
      Submodule.eq_of_le_of_finrank_le (hanti (le_max_right n n₀)) (hn₀ _)
    exact hmax ▸ hanti (le_max_left n n₀)
  obtain ⟨ξ, w276298, w218222⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (w713276 n₀)
  obtain ⟨W', hW', w579418⟩ := w133273 ι E J (fun p => ∑ i, ξ i * f i p) L N ω hN hL
    ((hA1 ι E J).2.2 r ξ f hf) (fun n j a ha => w264725 n w276298 j a ha)
  exact ⟨ξ, w218222, fun x hx => w579418 x (hW.2 hW' hx)⟩

end w230523
