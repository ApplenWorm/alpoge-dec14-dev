import P.M55112

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w818897 (g M : ℕ) : Prop := ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ w499241 g, ∃ τ' u, w180751 σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def w411328 (g M : ℕ) : Prop := ∀ (τ : ℂ → w300491 g) (c₀ : w529675 g M), w676963 τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, w814753 M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, w496948 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ v460018 𝔩 (τ 0)) ∧
    ∀ a b, w890648 a (w536605 τ) → w890648 b (fun t => v455516 M c₀ (τ t)) → w457948 𝔩 (τ 0) + 1 ≤ a + b
def w210368 (g M : ℕ) (c : ℝ) : Prop := ∀ (V : Set (w300491 g)) (ε : ℝ), v556251 (w500648 M) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (w300491 g)) (v : w300491 g → w662671 g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ v354052 c p ∧ w746031 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → w300491 g) (w : ℂ → w662671 g ℂ),
      w676963 τ ∧ w750543 (w536605 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ w890648 1 (w536605 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ w746031 (w t) (τ t)
def w657551 : Prop := ∀ g (c : ℝ), 0 < c → w143928 fun M => w210368 g M c
theorem w703008 (h : w859593) : w657551 := fun g c hc =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b V ε hV hε => h₁ M a b V c ε hV hc hε⟩
def w245002 (M : ℕ) (p : w300491 g) : Set (w300491 g) := w059429 (w006465 g M) (v232593 (v804134 p))
def w146679 (M : ℕ) (S : Set (w300491 g)) (N : ℕ) : Prop :=
  ∃ (𝔥 : Lie g) (τ : w300491 g), w668408 𝔥 τ ∧ v699124 (𝔥 : Set (v460876 g ℚ)) N ∧ S = w059429 (w006465 g M) (v232593 𝔥)
def w882505 (M : ℕ) : ℂ := ex (1 / (2 * M ^ 2))
def v665522 (τ : w300491 g) : v460876 g ℂ := (-I) • toC (w040329 τ)
def Over (Γ : Subgroup (w467740 g)) (M : ℕ) : Prop := ∀ γ : w467740 g, w217070 M γ.1 1 → γ ∈ Γ

def w744651 : Prop := ∀ g M, 0 < M → w818897 g M →
  (∀ σ : ℂ ≃+* ℂ, σ (w882505 M) = w882505 M → ∀ p ∈ w499241 g, ∃ p' u, w180751 σ p p' u ∧ F.v089376 (w499241 g) (w814753 M) σ p p') ∧
  ∀ p : w300491 g, w296332 p → ∀ c₀ c, v455516 M c₀ p c ∈ F.w340002
def w321718 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 →
  (∀ S, w733592 (w006465 g M) S ↔ ∃ (𝔥 : Lie g) (τ : w300491 g), w668408 𝔥 τ ∧ S = w059429 (w006465 g M) (v460018 𝔥 τ)) ∧
  (∀ S, w733592 (w006465 g M) S → ∀ γ : w467740 g, w733592 (w006465 g M) (v089970 γ.1 '' S)) ∧
  ∀ p ∈ w499241 g, IsLeast {S | w733592 (w006465 g M) S ∧ p ∈ S} (w245002 M p) ∧ dim (w500648 M) (w245002 M p) = sd p ∧
    ∀ N, w146679 M (w245002 M p) N ↔ ∃ 𝔥 : Lie g, w668408 𝔥 p ∧ w457948 𝔥 p = sd p ∧ v699124 (𝔥 : Set (v460876 g ℚ)) N
def w611102 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → w818897 g M →
  F.Spec (w499241 g) (w814753 M) (w733592 (w006465 g M)) (w245002 M) (w146679 M) (w882505 M)
def w412175 : Prop := ∀ (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] [CharZero E] (n : ℕ) (s : Fin n → Ω)
  (P : Fin n → MvPolynomial (Fin n) E), (∀ i, aeval s (P i) = 0) →
    (Matrix.of fun i j => aeval s (pderiv j (P i))).det ≠ 0 → ∀ i, IsAlgebraic E (s i)
def w240694 : Prop := ∀ (κ κ' : Type) [Fintype κ] (r : ℕ) (s : ℂ → κ → ℂ) (f : ℂ → κ' → ℂ), w750543 s → w750543 f → w890648 r s →
  (∀ n, (κ' ≃ Fin n) → w890648 (r + n) fun t => Sum.elim (s t) (f t)) ∧
  ((∀ j, ∃ P : Polynomial (MvPolynomial κ ℂ), (∃ t ∈ Metric.ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t j) = 0) → w890648 r f)
def w491145 : Prop := ∀ (κ ι : Type) [Fintype κ] (m r : ℕ) (w : ℂ → κ → ℂ) (s : ℂ → Fin m → ℂ)
  (E : ι → MvPolynomial (κ ⊕ Fin m) ℂ) (U : Submodule ℂ (Fin m → ℂ)), w750543 w → w750543 s → w890648 r w →
  (∀ i, ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (Sum.elim (w t) (s t)) (E i) = 0) →
  (∀ y, (∀ i, deriv (fun e : ℂ => eval (Sum.elim (w 0) (s 0 + e • y)) (E i)) 0 = 0) → y ∈ U) →
    w890648 (r + Module.finrank ℂ U) s
def w670964 : Prop := ∀ g, ∀ τ₀ ∈ w499241 g, (∀ s, w596062 τ₀ s * v665522 τ₀ = w596062 τ₀ s ∧ v665522 τ₀ * w596062 τ₀ s = -w596062 τ₀ s) ∧
  (∀ s ∈ w739387 τ₀, ∀ w, w746031 w (w840275 τ₀ s) →
    w805591 τ₀ * (1 - w596062 τ₀ s) * v987712 w (v665522 τ₀ + (2 : ℂ) • w596062 τ₀ s) * (1 + w596062 τ₀ s) * w073643 τ₀ = 0) ∧
  ∀ (𝔥 : Lie g) N v, w668408 𝔥 τ₀ → v547096 𝔥 N v → v987712 (v.map (Int.cast : ℤ → ℂ)) (v665522 τ₀) = (N : ℂ) • v665522 τ₀ ∧
    ∀ s : w300491 g, s.IsSymm →
      w805591 τ₀ * (v987712 (v.map (Int.cast : ℤ → ℂ)) (w596062 τ₀ s) - (N : ℂ) • w596062 τ₀ s) * w073643 τ₀ = 0 → s ∈ slice 𝔥 τ₀
def v999912 : Prop := ∀ g (𝔥 𝔩 : Lie g) N (v : w662671 g ℤ) (τ : ℂ → w300491 g) (w : ℂ → w662671 g ℂ), w750543 (w536605 τ) → w750543 (w536605 w) →
  w890648 1 (w536605 w) → w 0 = v.map (Int.cast : ℤ → ℂ) → v547096 𝔥 N v → w668408 𝔥 (τ 0) → w496948 𝔩 (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ v460018 𝔩 (τ 0) ∧ w746031 (w t) (τ t)) →
    w890648 (1 + Module.finrank ℂ ↥(slice 𝔩 (τ 0) ⊓ slice 𝔥 (τ 0))) (w536605 τ)
def w074002 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → w411328 g M → ∀ (V : Set (w300491 g)) (𝔥 : Lie g) N (v : w662671 g ℤ) (τ : ℂ → w300491 g)
  (w : ℂ → w662671 g ℂ), v556251 (w500648 M) V → w676963 τ → w750543 (w536605 w) → w890648 1 (w536605 w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → v547096 𝔥 N v → w668408 𝔥 (τ 0) → w457948 𝔥 (τ 0) = sd (τ 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ w746031 (w t) (τ t)) → F.v383889 (w499241 g) (w814753 M) (w245002 M) V (τ 0)
def w561525 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ (γ : w467740 g) (V : Set (w300491 g)) p, V ⊆ w499241 g → p ∈ w499241 g →
  F.v383889 (w499241 g) (w814753 M) (w245002 M) (v089970 γ.1 '' V) (v089970 γ.1 p) → F.v383889 (w499241 g) (w814753 M) (w245002 M) V p
def w276988 : Prop := ∀ g M 𝒯 (c : ℝ), w816164 g M 𝒯 → w411328 g M → 0 < c →
  (∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ)) → w210368 g M c →
  F.v347552 (w499241 g) (w814753 M) (w245002 M) (w146679 M)

def w784697 : Prop := ∀ g (y : w613553 g → ℚ) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ w499241 g,
  (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖w456816 τ y‖ ≤ C
def w468293 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∃ e : ℕ, 0 < e ∧
  (∀ (Γ : Subgroup (w467740 g)) k f, Over Γ M → w232148 Γ k f → w429824 M (2 * e * k) fun τ => f τ ^ e) ∧
  ∀ k (P : MvPolynomial (w529675 g M) ℂ), P.IsHomogeneous k →
    w232148 (w006465 g M) (e * k) fun τ => eval (w814753 M τ) P ^ (2 * e)
def w814888 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ b (u : w300491 g → ℂ), w429824 M b u →
  v556251 (w500648 M) {τ ∈ w499241 g | u τ = 0}
def w902830 : Prop := ∀ g (Γ Γ' : Subgroup (w467740 g)) k h, Γ'.FiniteIndex → w232148 Γ' k h →
  ∃ f ∈ w382262 Γ, ∀ τ ∈ w499241 g, f τ = 0 ↔ ∃ γ ∈ Γ, h (v089970 γ.1 τ) = 0
def w305157 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ Γ : Subgroup (w467740 g), Over Γ M →
  ∀ W, v556251 (w382262 Γ) W ↔ v556251 (w500648 M) W ∧ w059429 Γ W = W
def w961524 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ Γ : Subgroup (w467740 g), Over Γ M →
  F.w755641 (w499241 g) (w500648 M) (w733592 (w006465 g M)) → w485932 (w500648 M) (w006465 g M) →
    v006856 (w382262 Γ) Γ ∧ w485932 (w382262 Γ) Γ ∧ w912452 (w382262 Γ) Γ

theorem w143928.v873474 {P Q : ℕ → Prop} (h : w143928 P) (h' : w143928 Q) : w143928 fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M hM hd =>
    ⟨h₁ M hM ((Dvd.intro b rfl).trans hd), h₂ M hM ((Dvd.intro_left a rfl).trans hd)⟩⟩

theorem w887455 (hR : w883958) (hL : w089537) (hG : w496287) (hA : w468798) (hC : w657551) (hX : w650551) (mod : v824674) (w410494 : w321718)
    (w684822 : w611102) (w748634 : w276988) (w042049 : F.w645496) (w836759 : F.w099475) (w922847 : w961524) : w789668 := by
  intro g Γ ⟨N, hN, hΓ⟩
  obtain ⟨c, hc, w418967⟩ := hR g
  obtain ⟨M₀, h₀, h⟩ := ((((hL g).v873474 (hG g)).v873474 (hA g)).v873474 (hC g c hc)).v873474 (hX g)
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, w040329⟩ := h (M₀ * N) (Nat.mul_pos h₀ hN) (Dvd.intro N rfl)
  have hs := w684822 g _ 𝒯 l ga
  have hm := mod g _ 𝒯 l
  refine w922847 g _ 𝒯 l Γ (fun γ hγ => hΓ γ fun i j => dvd_trans ?_ (hγ i j)) (w042049 _ _ _ _ _ _ _ _ _ hm hs).1
    (w836759 _ _ _ _ _ _ _ _ _ hm hs ?_ (w748634 g _ 𝒯 c l as hc w418967 co))
  · exact Int.natCast_dvd_natCast.2 (Dvd.intro_left M₀ rfl)
  · obtain ⟨c', k, hk⟩ := w040329
    refine ⟨c', k, fun d p hp hd => ?_⟩
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
    exact ⟨n, h4, (((w410494 g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

end w810138
