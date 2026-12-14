import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w850828

open Module IntermediateField

theorem w741775 (a b c : ℤ) (h : ∀ l : ℕ, (l : ℤ) * a ≤ l * b + c) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have hl := h (c.toNat + 1)
  have hc : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  push_cast at hl
  nlinarith

section
variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]

theorem w767017 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (m : ℕ) :
    max 1 (a ^ m) = (max 1 a) ^ m := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ zero_le h)]

theorem mono (w592180 : w508443) (w498694 : v510282 k K) {ψ : K} (hψ : Transcendental k ψ)
    {m M : ℕ} (h : m ≤ M) : w146028 k ψ m ≤ w146028 k ψ M := by
  have hs := (w592180 k K w498694 ψ hψ).2.2.2.1
  intro f hf
  rw [hs] at hf ⊢
  intro W hW
  exact (hf W hW).trans (pow_le_pow_right₀ (le_max_left _ _) h)

theorem comp (w592180 : w508443) (w498694 : v510282 k K) {ψ φ : K} (hψ : Transcendental k ψ)
    (hφ : Transcendental k φ) {m : ℕ} (hm : φ ∈ w146028 k ψ m) (l : ℕ) :
    w146028 k φ l ≤ w146028 k ψ (m * l) := by
  have hs := (w592180 k K w498694 ψ hψ).2.2.2.1
  have ht := (w592180 k K w498694 φ hφ).2.2.2.1
  rw [hs] at hm
  intro f hf
  rw [ht] at hf
  rw [hs]
  intro W hW
  refine (hf W hW).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ zero_le (max_le (one_le_pow₀ (le_max_left _ _)) (hm W hW)) l

theorem w067289 (w592180 : w508443) (w498694 : v510282 k K) {ψ : K} (hψ : Transcendental k ψ)
    {m : ℕ} (hm : 0 < m) (l : ℕ) : w146028 k (ψ ^ m) l = w146028 k ψ (m * l) := by
  have hs := (w592180 k K w498694 ψ hψ).2.2.2.1
  have ht := (w592180 k K w498694 (ψ ^ m) (hψ.pow hm)).2.2.2.1
  ext f
  rw [hs, ht]
  refine forall_congr' fun W => imp_congr_right fun _ => ?_
  rw [map_pow, w767017, pow_mul]

theorem fin (e : w900437) (hsep : w281528) (w592180 : w508443) (w498694 : v510282 k K) {ψ : K}
    (hψ : Transcendental k ψ) (m : ℕ) : FiniteDimensional k (w146028 k ψ m) := by
  have : FiniteDimensional k⟮ψ⟯ K := (hsep k K w498694).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ this
  have hd : 0 < finrank k⟮ψ⟯ K := Module.finrank_pos
  set M := c.toNat + m + 1 with hM
  have h1 := hc M
  rw [abs_le] at h1
  have hc' : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hpos : 0 < finrank k (w146028 k ψ M) := by
    have hd' : (1 : ℤ) ≤ finrank k⟮ψ⟯ K := by exact_mod_cast hd
    have : (0 : ℤ) < finrank k (w146028 k ψ M) := by
      push_cast [hM] at h1
      nlinarith
    exact_mod_cast this
  have := Module.finite_of_finrank_pos hpos
  exact Submodule.finiteDimensional_of_le (mono w592180 w498694 hψ (by omega : m ≤ M))

end

theorem v044035 : w771664 := by
  intro e hsep w592180 k K _ _ _ _ w498694 ψ m hψ
  have w167712 : FiniteDimensional k⟮ψ⟯ K := (hsep k K w498694).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ w167712
  refine ⟨fin e hsep w592180 w498694 hψ m, fun hm => ?_, fun φ w584886 hφ => ?_⟩
  · have w680730 := hψ.pow hm
    have : FiniteDimensional k⟮ψ ^ m⟯ K := (hsep k K w498694).1 _ w680730
    obtain ⟨c', hc'⟩ := e.slope k K _ w680730 this
    have key : ∀ l : ℕ, |((finrank k⟮ψ ^ m⟯ K : ℤ) - m * finrank k⟮ψ⟯ K) * l| ≤ c + c' := by
      intro l
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [w067289 w592180 w498694 hψ hm l] at h2
      rw [abs_le] at h1 h2 ⊢
      push_cast at h1 h2
      constructor <;> nlinarith
    have a1 := w741775 (finrank k⟮ψ ^ m⟯ K) (m * finrank k⟮ψ⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    have a2 := w741775 (m * finrank k⟮ψ⟯ K) (finrank k⟮ψ ^ m⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    exact_mod_cast le_antisymm a1 a2
  · have : FiniteDimensional k⟮φ⟯ K := (hsep k K w498694).1 φ hφ
    obtain ⟨c', hc'⟩ := e.slope k K φ hφ this
    have a := w741775 (finrank k⟮φ⟯ K) (m * finrank k⟮ψ⟯ K) (c + c') (by
      intro l
      have := fin e hsep w592180 w498694 hψ (m * l)
      have h0 : finrank k (w146028 k φ l) ≤ finrank k (w146028 k ψ (m * l)) :=
        Submodule.finrank_mono (comp w592180 w498694 hψ hφ w584886 l)
      have w918091 : (finrank k (w146028 k φ l) : ℤ) ≤ finrank k (w146028 k ψ (m * l)) := by
        exact_mod_cast h0
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [abs_le] at h1 h2
      push_cast at h1 h2
      nlinarith)
    exact_mod_cast a

end w850828

theorem w850828 : w771664 := w850828.v044035

end w439130.w285463
