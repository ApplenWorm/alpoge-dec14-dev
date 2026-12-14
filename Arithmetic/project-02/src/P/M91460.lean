module
public import P.M59692

@[expose] public section

noncomputable section
namespace w387988.w430892.w267093

variable {W : Type} [AddCommGroup W]

theorem w882690 {τ : Module.End ℤ W} {w : W} (h : τ w = w) (i : ℕ) : (τ ^ i) w = w := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem w520142 (τ : Module.End ℤ W) (t : W) (i : ℕ) :
    (τ ^ i) t - t = ∑ j ∈ Finset.range i, (τ ^ j) (τ t - t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih, map_sub, ← Module.End.mul_apply, ← pow_succ]
    abel

theorem w690070 {τ : Module.End ℤ W} {p : ℕ} (hτ : ∀ w, p ^ 2 • w = 0 → τ w = w) {k : ℕ} {u : W}
    (hu : p ^ (k + 2) • u = 0) (i : ℕ) : p ^ k • (τ ^ i) u = p ^ k • u := by
  have h : τ (p ^ k • u) = p ^ k • u := hτ _ (by rw [← mul_nsmul', ← pow_add, add_comm]; exact hu)
  rw [← map_nsmul, w882690 h]

theorem w148252 (p : ℕ) (hp : p.Prime) (k : ℕ) : ∀ (τ : Module.End ℤ W), (∀ w, p ^ 2 • w = 0 → τ w = w) →
    ∀ t : W, τ t ≠ t → p ^ (k + 1) • (τ t - t) = 0 → ∃ j : ℕ, (τ ^ j) t ≠ t ∧ p • ((τ ^ j) t - t) = 0 := by
  induction k with
  | zero => intro τ _ t h1 h2; exact ⟨1, by simpa using h1, by simpa using h2⟩
  | succ k ih =>
    intro τ hτ t h1 h2
    by_cases h3 : p ^ (k + 1) • (τ t - t) = 0
    · exact ih τ hτ t h1 h3
    set u := τ t - t with hu
    have hsum : (τ ^ p) t - t = ∑ i ∈ Finset.range p, (τ ^ i) u := w520142 τ t p
    have hk : p ^ k • ((τ ^ p) t - t) = p ^ (k + 1) • u := by
      rw [hsum, Finset.smul_sum, Finset.sum_congr rfl fun i _ => w690070 hτ h2 i, Finset.sum_const,
        Finset.card_range, smul_comm, ← mul_nsmul', pow_succ]
    have w546120 : ∀ w, p ^ 2 • w = 0 → (τ ^ p) w = w := fun w hw => w882690 (hτ w hw) p
    obtain ⟨j, hj1, hj2⟩ := ih (τ ^ p) w546120 t (fun h => h3 (by rw [← hk, h, sub_self, smul_zero]))
      (by
        have e : p ^ (k + 1) • ((τ ^ p) t - t) = p • (p ^ k • ((τ ^ p) t - t)) := by rw [← mul_nsmul', ← pow_succ']
        rw [e, hk, ← mul_nsmul', ← pow_succ']; exact h2)
    exact ⟨p * j, by rwa [pow_mul], by rwa [pow_mul]⟩

end w267093

theorem w326130 : w267093 := by
  intro W _ τ p hp hτ t m h1 h2
  rcases m with _ | m
  · exact absurd (by simpa using h2) (sub_ne_zero.mpr h1)
  · exact w267093.w148252 p hp m τ hτ t h1 h2

end w387988.w430892
