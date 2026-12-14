import P.M97857
import P.M89388

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val NumberField
open scoped Classical NNReal

theorem w867436 (hN : w179186) (g : ℕ) :
    ∃ n₀ n₁ : ℕ, 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧ ∃ A : ℕ, w670288 g n₀ n₁ A := by
  obtain ⟨n₀, n₁, h0, h1, h2, A, hA⟩ := hN g
  refine ⟨n₀, n₁, h0, h1, h2, ⌈A⌉₊, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  obtain ⟨S, M, P, h3, h4⟩ := hA L Ω F t ht X β hg2 s b hb hg r ν u ξ G q δ θ hδ hθ hξ hc ε hε
  refine ⟨S, M, P, h3, h4.trans ?_⟩
  have : A * δ ≤ (⌈A⌉₊ : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.le_ceil A) hδ
  linarith

theorem w789272 : w517584 := by
  intro hN hL hS hF g n hg
  obtain ⟨n₀, n₁, h0, h1, h2, A', hA'⟩ := w867436 hN g
  obtain ⟨N, A₀, hA₀, hSt⟩ := hS g n n₀ n₁ hg h0 h1
  have w674138 := fun (m s n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (ε : ℝ) (hm : 2 ≤ m) (hε : 0 < ε) =>
    hF g n n₀ n₁ A' N ((N + 1) ^ 2) m s n' A₀ ε p hA₀ hA' hm hε
  refine ⟨n₀, n₁, N, A₀, h0, h1, h2,
    fun m s n' p ε => if h : 2 ≤ m ∧ 0 < ε then Classical.choose (w674138 m s n' p ε h.1 h.2) else 0, ?_⟩
  intro F K _ _ _ _ _ _ C w333139
  obtain ⟨L, X, s, b, e, hX, w898539⟩ := hSt F K C w333139
  have w365556 : w514595 X s 1 ((N + 1) ^ 2) := (w576804 hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch w365556).1 w333139 hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch w365556).2 f hf
  refine ⟨X, s, b, e, V, w898539, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T w512847 => (hV.2 E T w512847).2.ge⟩, ?_⟩
  intro m hm r n' p u hu ε hε
  have key := Classical.choose_spec (w674138 m s n' p ε hm hε) F K C L X b e r u f Z V hX le_rfl hV w898539.height hu
  beta_reduce
  rw [dif_pos ⟨hm, hε⟩]
  exact key

end w439130.w893729.v999155
