import P.M18246
import P.M02019
import P.M37746

set_option autoImplicit false
noncomputable section
namespace w399838.w814828.w882135
open Matrix w581521 w581521.w380013 w581521.w476069 w581521.L
open w581521.Lie (v298013)

theorem v500975 (w292208 : w983227) {n l : ℕ} {H : w692049.w555103 n l} (σ : Std H) : ∃ f : w427199 n ℂ → Fin n → Fin n,
    ∀ g g', v298013 H.L g → v298013 H.L g' → f g = f g' → g * g'⁻¹ ∈ G H ⊤ ⊤ := by
  obtain ⟨_, -, nb, -⟩ := w292208 n l H σ
  obtain ⟨c1, -, h1⟩ := σ.w858857
  obtain ⟨c2, h2⟩ := w427502 (H := H)
  have u : ∀ c : ℕ, IsUnit (c.factorial : ℂ) := fun c => (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨γ, δ⟩ := h1 c1 le_rfl ℂ (u _)
  have a : ∀ g : w427199 n ℂ, ∃ f : Fin n → Fin n, v298013 H.L g → ∃ (w : v011509.w189449 l) (s s' : w427199 n ℂ), (∀ b, H.wt (f b) = w (H.wt b)) ∧
      w897359 H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := fun g => by
    refine (em (v298013 H.L g)).elim (fun h => ?_) fun h => ⟨id, fun a => (h a).elim⟩
    obtain ⟨g', e⟩ := h.1.exists_right_inv
    obtain ⟨w, w247127, s, s', s1, s2⟩ := γ.w610807 δ (h2 c2 le_rfl ℂ (u _)) h.2 e
    choose f hf using w247127.1
    exact ⟨f, fun _ => ⟨w, s, s', hf, s1, s2⟩⟩
  choose f hf using a
  refine ⟨f, fun g g' h h' e => ?_⟩
  obtain ⟨w, s, s', p, q, r⟩ := hf g h
  obtain ⟨v, t, t', p', q', r'⟩ := hf g' h'
  obtain rfl : w = v := σ.w973791 fun b => (p b).symm.trans (e ▸ p' b)
  obtain ⟨rfl, rfl⟩ := w897359.v584265 δ (fun b => ⟨_, p b⟩) q q'
  obtain ⟨k, w747348, w583709, -⟩ := γ.w086024 r'
  have := (nb s ⟨IsUnit.of_mul_eq_one _ q.inv, q.hm⟩).2 _ (mul_mem r w747348)
  rwa [inv_eq_right_inv q.inv, ← mul_assoc, ← mul_assoc, q.inv, one_mul, mul_assoc,
    ← inv_eq_right_inv (show g' * (k * s') = 1 by rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, w583709])] at this
theorem w611971 (w292208 : w983227) : w994463 := fun n l H σ R b s => by
  obtain ⟨f, hf⟩ := v500975 w292208 σ
  obtain ⟨_, -, nb, -⟩ := w292208 n l H σ
  refine ⟨(n ^ n).factorial, w693945.up (w693945.w249014 b (w693945.w857491 (j := 0) b s.1 s.1)), Nat.factorial_pos _, fun g h => ⟨?_, (nb g h).2⟩,
    fun g => (finFunctionFinEquiv (f g)).castLE (Nat.self_le_factorial _), fun g g' h h' e =>
      hf g g' h h' (finFunctionFinEquiv.injective (Fin.castLE_injective _ e))⟩
  have w857491 : ∀ i, v298013 H.L (g ^ i) := fun i => ⟨h.1.pow i, i.rec ((pow_zero g).symm ▸ w762015) fun i a => (pow_succ g i).symm ▸ w954675.mul a h.2⟩
  have k : ∀ i j, i < j → j ≤ n ^ n → f (g ^ j) = f (g ^ i) → g ^ (n ^ n).factorial ∈ G H ⊤ ⊤ := fun i j lt le e => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
    have := hf _ _ (w857491 _) (w857491 _) e
    rw [pow_add, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (w857491 i).1)] at this
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (m := d) (n := n ^ n) (by omega) (by omega)
    rw [hc, pow_mul]
    exact pow_mem this c
  obtain ⟨i, j, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n ^ n + 1) => f (g ^ i.1)) (by simp)
  exact ne.lt_or_gt.elim (fun a => k i j a j.is_le e.symm) fun a => k j i a i.is_le e

end w399838.w814828.w882135
