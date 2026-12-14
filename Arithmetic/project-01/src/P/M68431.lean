import P.M91146
import P.M25754
import P.M06476
import P.M82723

namespace w123946.w878712

open Complex ComplexConjugate NumberField w217432 v790910 w242173 w242173.K
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : w340002 →+* ℂ}

open w561525 w825139 Matrix in
theorem v537254 {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : V n → ℂ} (h : w421579 Ω) (h' : w421579 Ω') (hm : Even m) (hF : w750543 Ω 1 F) (hF' : w750543 Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, v159054 1 ((m : ℝ) • w502884 l) F = F) (hl' : ∀ l, v159054 1 ((m : ℝ) • w502884 l) F' = F')
    (T : V n →ₗ[ℝ] V n) (Λ : AddSubgroup (V n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (w502884 l) = w502884 (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (w502884 l) = (m : ℝ) • w502884 l' → ∃ l'', w502884 l = (m : ℝ) • w502884 l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (T a) (T b)))
    (h₅ : ∀ l, w502884 l ∈ Λ) (h₆ : ∀ b : w529675 n m, v749107 b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (w385834 Ω a) = d * w385834 Ω' (T a) := by
  have k : (Fintype.card (w529675 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((w502575 (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := w451127 h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := w827110 b
  have hu' : (m : ℝ) • T (v749107 b) = w502884 (u + (2 : ℤ) • U u) := by rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := w274201 h' hm hF' hl' hu'
  choose r hr using fun c : w529675 n m => v040221 (m := m) (up c + (2 : ℤ) • U (up c))
  choose w hw using fun c => hr c 0
  simp only [show up (0 : w529675 n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (up c + (-1 : ℤ) • up c') (w c + (-1 : ℤ) • w c') (by
      rw [w240570, w586524, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [w240570, w586524]
      push_cast
      module)
    rw [← Int.cast_natCast, ← w586524] at hl
    exact w143355 (l := l) (by rw [← w913576 hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (w385834 Ω a) = c * c₁ * w385834 Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - v749107 b))
    have e' := congrFun hc' (T (a - v749107 b))
    rw [w825139.Q, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => ex (-2 * sym (T (v749107 b)) (w502884 (up c))) • S (up c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ => (w825139.w443008 hm hl' hu' (up (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [P, S, v159054, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (w714227 (sym (T (v749107 b)) (T (a - v749107 b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (up l))
    rw [map_neg, map_add, w985354, w985354, w728276, w728276, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), w158689, map_zpow₀, map_neg,
      map_one, ← w158689, w001669 (s := ((up l + (2 : ℤ) • U (up l)).1 ⬝ᵥ
        (up l + (2 : ℤ) • U (up l)).2 : ℤ)) (t := ((up l).1 ⬝ᵥ (up l).2 : ℤ))
        ((up l).1 ⬝ᵥ (U (up l)).2 + (U (up l)).1 ⬝ᵥ (up l).2 + 2 * ((U (up l)).1 ⬝ᵥ (U (up l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end w123946.w878712
