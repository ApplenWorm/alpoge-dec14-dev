import P.M60607
import P.M86570
import P.M09816
import P.M47105
import P.M18799

namespace w595962.v240081

open w242173.K w123946 Matrix w544855

theorem w249164 : w695760 := by
  intro g k Γ X U ν top w366876 hU
  obtain ⟨e, he, hW⟩ := w432881 X.w499241 _ hU
  obtain ⟨⟨δ, δ₀, hδ⟩, u, hu, w219420⟩ := w695760.w175901 he top hW
  obtain ⟨F₁, F₂, h₁, h₂, z₁, n₁, n₂⟩ := w695760.w340495 X.w499241 (y := v382633 u) fun l hl =>
    hu (w441890.2 ⟨l, w225778 (by rw [hl, w135044])⟩)
  have int : ∀ m, ∃ m₁ m₂, (δ : ℝ) • (w502884 m - e (w502884 m)) = w502884 m₁ ∧ (δ : ℝ) • e (w502884 m) = w502884 m₂ := fun m => by
    obtain ⟨m', hm'⟩ := hδ m
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hm'
    refine ⟨(δ : ℤ) • m + (-1 : ℤ) • m', m', ?_, hm'⟩
    rw [w561525.w240570, w561525.w586524, w561525.w586524, ← hm', smul_sub]
    push_cast
    module
  have c₀ : ν * δ ≠ 0 := mul_ne_zero w366876 δ₀
  have parts : ∀ l ∈ X.lattice, (∃ m, ((ν * δ : ℕ) : ℝ) • (v382633 l - e (v382633 l)) = w502884 m) ∧
      ∃ m, ((ν * δ : ℕ) : ℝ) • e (v382633 l) = w502884 m := by
    intro l hl
    obtain ⟨m, rfl⟩ := w441890.1 (X.le hl)
    obtain ⟨m₁, m₂, hm₁, hm₂⟩ := int m
    rw [w135044]
    refine ⟨⟨(ν : ℤ) • m₁, ?_⟩, (ν : ℤ) • m₂, ?_⟩
    · rw [w561525.w586524, ← hm₁, Nat.cast_mul, mul_smul, Int.cast_natCast]
    · rw [w561525.w586524, ← hm₂, Nat.cast_mul, mul_smul, Int.cast_natCast]
  refine ⟨2 * (ν * δ), mul_ne_zero two_ne_zero c₀, even_two_mul _,
    fun x => F₁ (((ν * δ : ℕ) : ℝ) • (x - e x)) * F₂ (((ν * δ : ℕ) : ℝ) • e x), fun h0 => ?_,
    w695760.w613592 X.w499241 he _ h₁ h₂ parts, fun x v w573381 hx => ?_⟩
  · have w229224 : ((ν * δ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c₀
    have := congrFun h0 (((ν * δ : ℕ) : ℝ)⁻¹ • v382633 u)
    simp only [map_smul, w219420, smul_zero, sub_zero, smul_inv_smul₀ w229224, Pi.zero_apply] at this
    exact mul_ne_zero n₁ n₂ this
  · obtain ⟨l, hl, hl'⟩ := w595962.w544855.w030019.1 hx
    obtain ⟨m₀, rfl⟩ := w441890.1 (X.le hl)
    obtain ⟨m₁, -, hm₁, -⟩ := int m₀
    have ev : e v = v := (hW v).2 w573381
    have key : ((ν * δ : ℕ) : ℝ) • (x - e x) = w502884 m₁ := by
      rw [← hm₁, ← w135044, hl', map_sub, map_nsmul, ev, ← Nat.cast_smul_eq_nsmul ℝ ν x,
        ← Nat.cast_smul_eq_nsmul ℝ ν (e x), Nat.cast_mul]
      module
    have z := congrFun (h₁.2 _ (w361434 m₁)) 0
    simp only [v159054, w135044, zero_add, z₁] at z
    show F₁ _ * F₂ _ = 0
    rw [key, (mul_eq_zero.1 z).resolve_left (w561525.w714227 _), zero_mul]

end w595962.v240081
