module
public import P.M37773
public import P.M43688
public import P.M91168
public import P.M53327
import P.M25131
import P.M00621
import P.M16660

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.w865716
open w357961 w357961.w080701 w903466 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w847816 (hR : w883580.Field.v690086.w327258 L) : ∃ c : ℕ, ∀ (w : w883580.Field.v690086.w178017 L) (sc : w816080) (g : w566519)
    (p₀ : v921748 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : w865716 (w.v072991 1) w.w809109)
    (C : v887503 g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (w611616 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.w990750 k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀)
      (w473444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.M k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w148614 w (fun r τ' => (C.S r τ').w321324) w473444))
          ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := w811660 hR
  exact ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF w611616 w473444 => w253970 w G C hF G.w641148 G.M w611616 w473444
    (fun j hj => G.w792467 hj.le) (fun j hj => G.w058114 hj.le)
    (fun k hk => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).1)⟩

theorem w272660 (hR : w883580.Field.v690086.w327258 L) : ∃ c : ℕ, ∀ (w : w883580.Field.v690086.w178017 L) (sc : w816080) (g : w566519)
    (p₀ : v921748 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : w865716 (w.v072991 1) w.w809109)
    (C : v887503 g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (w611616 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc.ω τ' (G.w990750 k) sc.n (C.S r τ').w321324 G₀ G₀ e₀ sc.τ ε₀)
      (γ : w328301),
      (∀ k < G.n, w205776 γ (G.X k) = w.w425505 1 (G.X k) fun o => G.v911147 k * w.w623945 1 G.R o) →
      dist ((w.v485645 p₀).v885041 (g.β.toNNReal • (γ • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)))
          ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := w811660 hR
  refine ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF w611616 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with w143865 | hnpos
  · have h0 : G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616 = 0 := by simp [w612997, w143865, w381257]
    rw [h0, w834850]
    simp [w143865]
  obtain ⟨γ₀, w123314, -, -, -, w219494⟩ := G.w244146
  let ν : w.W.M.F → (w.v485645 p₀).T.tow738040.X := fun y => (w.v485645 p₀).v885041 (g.β.toNNReal • y)
  have w704548 : ∀ (h : w328301) (y : w.W.M.F), ν (h • y) = (w.w167406 p₀).w640331 h (ν y) := by
    intro h y
    show (w.v485645 p₀).v885041 (g.β.toNNReal • h • y) = (w.w167406 p₀).w640331 h ((w.v485645 p₀).v885041 (g.β.toNNReal • y))
    rw [w058570.v050755, ← w058570.w527087]
    exact w.tov166225.w275783 p₀ h (g.β.toNNReal • y)
  let x₀ := G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616
  let S₀ := w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 : ℕ × (L ≃ₐ[ℚ] L) =>
    (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (G.w990750 w212697.1) (G.small (G.w603930 0) w212697.1 o)
  let S₁ := w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 : ℕ × (L ≃ₐ[ℚ] L) =>
    (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (G.w990750 w212697.1) (G.small (G.w603930 1) w212697.1 o)
  let P₁ := w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 : ℕ × (L ≃ₐ[ℚ] L) =>
    (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y (w205776 γ₀ (w205776 γ (G.X w212697.1)))
  have w008460 : G.small (G.w603930 0) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [w603930]
  have w209012 : γ₀ • x₀ = S₀ := by
    show γ₀ • w381257 _ _ = _
    rw [w093033]
    refine w660159 fun w212697 w648381 => ?_
    have hk' : w212697.1 < G.n := Finset.mem_range.1 (Finset.mem_product.1 w648381).1
    rw [(w611616 (G.n - w212697.1) w212697.1 w212697.2).eqv γ₀ (G.X w212697.1) (G.w522353 hk'), w123314 w212697.1 hk', w008460]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • w381257 _ _ = _
    rw [w093033, w093033]
    refine w660159 fun w212697 w648381 => ?_
    have hu := G.w522353 (Finset.mem_range.1 (Finset.mem_product.1 w648381).1)
    rw [(w611616 (G.n - w212697.1) w212697.1 w212697.2).eqv γ (G.X w212697.1) hu, (w611616 (G.n - w212697.1) w212697.1 w212697.2).eqv γ₀ _ (hu.w205776 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← w209012, w704548 γ₀ (γ • x₀), w704548 γ₀ x₀]
    exact (((w.w167406 p₀).w733720 γ₀).dist_eq _ _).symm
  have w740289 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 : ℕ × (L ≃ₐ[ℚ] L) =>
        (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y fun o => w909024 (w.v072991 1) (G.w990750 w212697.1) (G.small (G.w603930 c') w212697.1 o)))
        (ν x₀) ≤ G.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → w131897 → 𝓞 L := fun j =>
      if j = G.n then fun o => w136914 (w.v072991 1) (G.R o) else G.small (G.w603930 c') j
    have w573381 : ∀ j < G.n, v j = G.small (G.w603930 c') j := fun j hj => if_neg (by omega)
    have key := w253970 w G C hF v G.w990750 w611616 w611616
      (fun j hj => by rw [w573381 j hj]; exact G.w125368 hc' hj)
      (fun j hj => by rw [w573381 j hj]; exact G.w554645 hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1
        (by rw [w573381 k hk] at h2; exact h2))
    rwa [w660159 fun w212697 w648381 => by
      rw [w573381 w212697.1 (Finset.mem_range.1 (Finset.mem_product.1 w648381).1)]] at key
  have w850081 : ∀ y : w.W.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).v463997 = 0 := by
    rintro y (rfl | rfl) <;> rw [w560912.w064075, w382996 _ _ fun w212697 w648381 => ?_, mul_zero]
    · exact (w611616 _ _ _).v463997 w (((G.w522353 (Finset.mem_range.1 (Finset.mem_product.1 w648381).1)).w205776 γ).w205776 γ₀)
    · exact (w611616 _ _ _).v463997 w (G.w125368 (Or.inr rfl) (Finset.mem_range.1 (Finset.mem_product.1 w648381).1))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.w751549.le
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by
    have := (w.v072991 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have w264370 : ∀ k < G.n, v780494 (fun o => w.w623945 1 (w205776 γ₀ (w.w425505 1 (G.X k) fun o => G.v911147 k * w.w623945 1 G.R o)) o ≠
      G.small (w.w623945 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
    intro k hk
    refine (w219494 k hk).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (0 : ℝ) ≤ 2 * G.n := by positivity
    nlinarith
  have w247376 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.v485645 p₀).w453492 (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    have w829029 : ∀ y : w.W.M.F, y.v463997 = 0 → y.w219048 = y := fun y hy => by
      unfold w560912.w219048
      rw [hy, neg_zero, w560912.w352774]
    rw [w829029 _ (w850081 _ (Or.inl rfl)), w829029 _ (w850081 _ (Or.inr rfl)), w903466.v039638, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (w687698 w G C hF hnpos w611616 γ γ₀ hγ w264370) g.w751549.le)
  have h1 := w740289 1 (Or.inr rfl)
  have h0 := w740289 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.w126749.le
  have w144491 : 0 ≤ g.β := g.w751549.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he w144491]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end w883580.Field.w865716
