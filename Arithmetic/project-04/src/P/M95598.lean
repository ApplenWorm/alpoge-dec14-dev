import P.M69038
import P.M38533

set_option autoImplicit false
noncomputable section
namespace w803620.w475470
open Submodule Set
theorem w102136 : w803620.w108477 := by
  intro Ω R _ _ _ _ _ κ _ _ y D w357546 M x θ e N w457948 τ _ δ V m ρ hδ fg m0
  have o : 1 ∈ v657442 Ω x := subset_span (w457948.mem (.inl rfl))
  have w247127 : 1 ∈ w850611 Ω (D ·) x := by
    have : ∀ b : Option κ, ∃ i, x i = b.elim 1 y := fun b => w457948.mem (by
      cases b
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    choose J w513829 using this
    exact subset_span ⟨J, w756253 (D ·) (x ∘ J) (w513829 none) (fun a => (D a).map_one_eq_zero) fun a b => (congrArg (D a) (w513829 (some b))).trans (w357546.dual a b)⟩
  obtain ⟨c, d, d0, d1, h⟩ := w411932 x rfl o w457948.top w457948.ne δ hδ fg
  obtain ⟨l, hl⟩ : ∃ l, l = ρ * (Fintype.card κ + 1) + 3 * c * ρ := ⟨_, rfl⟩
  have b : ∀ i ≤ ρ, c * (3 * (ρ - i)) + 3 * c * i ≤ m * l - i * m * (Fintype.card κ + 1) := fun i hi => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' m0
    rw [Nat.add_sub_cancel_left, hl]
    refine Nat.le_sub_of_add_le (Nat.le.intro (k := (m + 1) * t * (Fintype.card κ + 1) + m * (3 * c * (i + t))) ?_)
    ring
  refine ⟨l, fun i => (v657442 Ω x ^ (3 * c * i)).map (LinearMap.mulLeft Ω (θ ^ (m * l) * d ^ (3 * (ρ - i)))), hl ▸ Nat.le_add_right _ _, ?_, ?_,
    d ^ (3 * (ρ - 0)), w097175 o (pm d1 _) (((Nat.le_add_right _ _).trans (b 0 (Nat.zero_le _))).trans (Nat.sub_le _ _)), pow_ne_zero _ d0, 1, w802905 o _, mul_one _⟩
  · rintro i hi v w573381 _ ⟨u, hu, rfl⟩
    have e1 : 3 * (ρ - i) = 3 * (ρ - (i + 1)) + 3 := by omega
    have := h (m * l) (3 * (ρ - (i + 1))) (3 * c * i) v w573381 u hu
    rw [← e1, ← Nat.mul_succ] at this
    exact this
  · rintro i hi _ ⟨u, hu, rfl⟩
    have := mul_mem_mul (mul_mem_mul (mem_span_singleton_self (R := Ω) (θ ^ (m * l))) (w802905 w247127 (i * m))) (w097175 o (v817012 (pm d1 (3 * (ρ - i))) hu) (b i hi))
    rw [mul_one, ← mul_assoc] at this
    exact this
end w803620.w475470
