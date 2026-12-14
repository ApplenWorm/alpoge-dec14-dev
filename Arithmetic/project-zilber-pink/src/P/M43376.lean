module
public import P.M63914
public import P.M52190
import P.M26034

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w903466

namespace w169977

theorem w847816 (hR : w327258) : ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519) (Lp : ℕ) (t : v298554 g Lp)
    (L : w169977) (G₀ e₀ ε₀ : ℝ), L.w077896 c sc g t G₀ e₀ ε₀ →
    ∀ (w611616 : ∀ r k, w.w223076 sc.ω (L.w990750 k) sc.n (t.trunc r).w321324 G₀ G₀ e₀ sc.τ ε₀)
      (w473444 : ∀ r k, w.w223076 sc.ω (L.M k) sc.n (t.trunc r).w321324 G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w148614 w (fun r => (t.trunc r).w321324) w473444))
          ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616)) ≤
        L.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := w811660 hR
  exact ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF w611616 w473444 => L.w253970 w t hF L.w641148 L.M w611616 w473444
    (fun j hj => L.w792467 hj.le) (fun j hj => L.w058114 hj.le)
    (fun k hk => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).1)⟩

theorem w272660 (hR : w327258) : ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519) (Lp : ℕ) (t : v298554 g Lp)
    (L : w169977) (G₀ e₀ ε₀ : ℝ), L.w077896 c sc g t G₀ e₀ ε₀ →
    ∀ (w611616 : ∀ r k, w.w223076 sc.ω (L.w990750 k) sc.n (t.trunc r).w321324 G₀ G₀ e₀ sc.τ ε₀) (γ : w328301),
      (∀ k < L.n, w205776 γ (L.X k) = v156606 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * w136914 L.R ω) →
      dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • (γ • L.w612997 w (fun r => (t.trunc r).w321324) w611616)))
          ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616)) ≤
        2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := w811660 hR
  refine ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF w611616 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos L.n with w143865 | hnpos
  · have h0 : L.w612997 w (fun r => (t.trunc r).w321324) w611616 = 0 := by simp [w612997, w143865, w381257]
    rw [h0, w834850]
    simp [w143865]
  obtain ⟨γ₀, w123314, -, -, -, w219494⟩ := L.w244146
  let ν : w.A.M.F → w.A.X L.q₀ := fun y => (w.A.pl L.q₀).v885041 (g.β.toNNReal • y)
  have w704548 : ∀ (h : w328301) (y : w.A.M.F), ν (h • y) = h • ν y := by
    intro h y
    show (w.A.pl L.q₀).v885041 (g.β.toNNReal • h • y) = h • (w.A.pl L.q₀).v885041 (g.β.toNNReal • y)
    rw [(smul_comm h g.β.toNNReal y).symm]
    exact (w.A.w504797 L.q₀ h (g.β.toNNReal • y) 0 v887503.o).1
  let x₀ := L.w612997 w (fun r => (t.trunc r).w321324) w611616
  let S₀ := w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (w398963 (L.w990750 k) (L.small (L.w603930 0) k))
  let S₁ := w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (w398963 (L.w990750 k) (L.small (L.w603930 1) k))
  let P₁ := w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (w205776 γ₀ (w205776 γ (L.X k)))
  have w008460 : L.small (L.w603930 0) = L.small (fun _ => 0) := by
    congr 1
    funext ω
    simp [w603930]
  have w209012 : γ₀ • x₀ = S₀ := by
    show γ₀ • w381257 _ _ = _
    rw [w093033]
    refine w660159 _ fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [(w611616 (L.n - k) k).eqv γ₀ (L.X k) (L.w522353 hk'), w123314 k hk', w008460]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • w381257 _ _ = _
    rw [w093033, w093033]
    refine w660159 _ fun k hk => ?_
    have hu := L.w522353 (Finset.mem_range.1 hk)
    rw [(w611616 (L.n - k) k).eqv γ (L.X k) hu, (w611616 (L.n - k) k).eqv γ₀ _ (hu.w205776 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← w209012, w704548 γ₀ (γ • x₀), w704548 γ₀ x₀, _root_.dist_smul]
  have w740289 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (w381257 (Finset.range L.n) fun k => (w611616 (L.n - k) k).Y (w398963 (L.w990750 k) (L.small (L.w603930 c') k))))
        (ν x₀) ≤ L.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → w131897 → ℤ := fun j => if j = L.n then w136914 L.R else L.small (L.w603930 c') j
    have w573381 : ∀ j < L.n, v j = L.small (L.w603930 c') j := fun j hj => if_neg (by omega)
    have key := L.w253970 w t hF v L.w990750 w611616 w611616
      (fun j hj => by rw [w573381 j hj]; exact L.w125368 hc' hj)
      (fun j hj => by rw [w573381 j hj]; exact L.w554645 hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1 (by rw [w573381 k hk] at h2; exact h2))
    rwa [w660159 (Finset.range L.n) fun k hk => by rw [w573381 k (Finset.mem_range.1 hk)]] at key
  have w850081 : ∀ y : w.A.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).v463997 = 0 := by
    rintro y (rfl | rfl) <;> rw [w560912.w064075, w382996 _ _ fun k hk => ?_, mul_zero]
    · exact (w611616 (L.n - k) k).mean _ ((L.w522353 (Finset.mem_range.1 hk)).w205776 γ |>.w205776 γ₀)
    · exact (w611616 (L.n - k) k).mean _ (L.w125368 (Or.inr rfl) (Finset.mem_range.1 hk))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.w751549.le
  have w247376 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.A.pl L.q₀).w453492 (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    rw [w738729 (w850081 _ (Or.inl rfl)), w738729 (w850081 _ (Or.inr rfl)), w903466.v039638, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (L.w687698 w t hF hnpos w611616 γ γ₀ hγ w219494) g.w751549.le)
  have h1 := w740289 1 (Or.inr rfl)
  have h0 := w740289 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ L.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.w126749.le
  have w144491 : 0 ≤ g.β := g.w751549.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + L.n * g.β / sc.T + L.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * L.n * sc.e * g.β := by nlinarith [mul_nonneg he w144491]
        have e2 : 2 * L.n * g.β / sc.T = L.n * g.β / sc.T + L.n * g.β / sc.T := by ring
        linarith

end w169977
end w883580
