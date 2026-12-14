import Mathlib
set_option autoImplicit false

namespace w249175.P.w885523
variable {B : Type} [AddCommGroup B] {O : AddSubgroup B}

theorem v054060 (sep : ∀ x : B, (∀ k : ℕ, ∃ y ∈ O, x = 2 ^ k • y) → x = 0) {T : B →+ B} (h : ∀ x ∈ O, ∃ y ∈ O, T x = x + 4 • y)
    (step : ∀ x ∈ O, ∀ y ∈ O, ∀ c : ℕ, T x = x + c • y → ∃ z ∈ O, c • y = (c * 2) • z) : ∀ x ∈ O, T x = x := fun x hx => by
  refine sub_eq_zero.1 (sep _ fun k => ?_)
  induction k with
  | zero =>
    obtain ⟨y, hy, e⟩ := h x hx
    exact ⟨4 • y, O.nsmul_mem hy 4, by rw [e, pow_zero, one_smul, add_sub_cancel_left]⟩
  | succ k ih =>
    obtain ⟨y, hy, e⟩ := ih
    obtain ⟨z, hz, f⟩ := step x hx y hy _ (sub_eq_iff_eq_add'.1 e)
    exact ⟨z, hz, by rw [e, f, pow_succ]⟩

theorem w410811 (w589363 : ∀ x : B, 2 • x = 0 → x = 0) (sep : ∀ x : B, (∀ k : ℕ, ∃ y ∈ O, x = 2 ^ k • y) → x = 0) (n : ℕ) :
    n ≠ 0 → ∀ T : B →+ B, (∀ x ∈ O, ∃ y ∈ O, T x = x + 4 • y) → (∀ x, T^[n] x = x) → ∀ x ∈ O, T x = x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro n0 T h hn
  have st : ∀ x ∈ O, T x ∈ O := fun x hx => by
    obtain ⟨y, hy, e⟩ := h x hx
    exact e ▸ O.add_mem hx (O.nsmul_mem hy 4)
  refine v054060 sep h fun x hx y hy c e => ?_
  obtain ⟨y', hy', e'⟩ := h y hy
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have sq : T (T x) = x := ih m (by omega) (by omega) (T.comp T) (fun x hx => by
      obtain ⟨y, hy, e⟩ := h x hx
      exact ⟨y + T y, O.add_mem hy (st y hy), by
        rw [AddMonoidHom.comp_apply, e, map_add, map_nsmul, e, smul_add, add_assoc]⟩) (fun x => by
      have := hn x
      rwa [Function.iterate_mul] at this) x hx
    rw [e, map_add, map_nsmul, e, e'] at sq
    refine ⟨-y', O.neg_mem hy', sub_eq_zero.1 (w589363 _ ?_)⟩
    rw [← sub_eq_zero.2 sq]
    module
  · have it : ∀ j : ℕ, ∃ z ∈ O, T^[j] x = x + c • (j • y + 2 • z) := fun j => by
      induction j with
      | zero => exact ⟨0, O.zero_mem, by simp⟩
      | succ j ih =>
        obtain ⟨z, hz, f⟩ := ih
        refine ⟨(2 * j) • y' + T z, O.add_mem (O.nsmul_mem hy' _) (st z hz), ?_⟩
        rw [Function.iterate_succ_apply', f, map_add, map_nsmul, map_add, map_nsmul, map_nsmul, e, e']
        module
    obtain ⟨z, hz, f⟩ := it (2 * m + 1)
    rw [hn] at f
    refine ⟨-(m • y + z), O.neg_mem (O.add_mem (O.nsmul_mem hy m) hz), sub_eq_zero.1 ?_⟩
    rw [← sub_eq_zero.2 f.symm]
    module

theorem w117377 {t : ℚ} (h : ∀ k : ℕ, ∃ z : ℤ, t = 2 ^ k • (z : ℚ)) : t = 0 := by
  by_contra t0
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |t| (one_lt_two (α := ℚ))
  obtain ⟨z, e⟩ := h k
  have z0 : z ≠ 0 := fun w => t0 (by simp [e, w])
  have : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs z0
  rw [e, nsmul_eq_mul, abs_mul, Nat.cast_pow, Nat.cast_ofNat, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ k)] at hk
  nlinarith [(by positivity : (0 : ℚ) < 2 ^ k)]

end w249175.P.w885523
