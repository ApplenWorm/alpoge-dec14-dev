import P.M32657
import P.M50603
set_option autoImplicit false

noncomputable section
namespace w803620.w142994
open IntermediateField w955610 w740347.w196953.J Set

theorem w566004 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w824676 : w803620.w999701) (eta : w803620.w584885) (w107538 : w803620.w951829) (w641148 : w803620.w710439) (w225675 : w803620.w876214) : w803620.w164138 := by
  intro k K L _ _ _ _ _ _ _ _ σ ι κ _ _ _ _ z D x M w g w357546 w273546 al M0 w586492 hw hg
  have w292559 : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have w413455 : v021549 k K := w960948 x w357546.fg
  obtain ⟨z₀, b₀⟩ := v072991 K w357546.tb
  obtain ⟨D₀, f₀, -⟩ := (w676138 k K w413455 σ z₀ b₀).1
  have c0 : w707046 D (algebraMap K L ∘ z₀) ≠ 0 := ((w676138 k L w357546.fg σ _ (up b₀)).2 z D w357546).1
  obtain ⟨e, e0, N, w314287, hN⟩ := w225675 K L al _ (div_ne_zero w586492 (pow_ne_zero M c0))
  refine (w641148 k K w413455 σ z₀ D₀ f₀ κ x).2 w273546 (M * e) (mul_pos M0 e0) N w314287 fun w848696 w726233 => ?_
  obtain ⟨h, h0, h1, h2⟩ := top L w848696 x
  rcases w824676 k K w413455 σ z₀ D₀ f₀ w848696 w726233 with a | ⟨u, i, w269440, un⟩
  · obtain ⟨b, hb⟩ := w848696.valuation_surjective (max 1 (w848696.valuation N * ht x w848696))
    obtain ⟨u, u1, w780697⟩ := a b
    exact ⟨u, u1, v122109 (mul_pos M0 e0) (le_max_left _ _) (hb.ge.trans w780697)⟩
  have key : ∀ O : ValuationSubring L, O.comap (algebraMap K L) = w848696 →
      O.valuation (g / w707046 D (algebraMap K L ∘ z₀) ^ M) ≤ O.valuation (algebraMap K L (w707046 D₀ u ^ M / h)) := fun O o => by
    have w444354 : w220459 k O (algebraMap K L ∘ u) i := ⟨up w269440.1, w891295 o w269440.2.1, fun P p0 p1 => w180622 o (w269440.2.2 P p0 p1)⟩
    obtain ⟨w121807, -, -, -, w555825, -⟩ := w102785 k L w357546.fg σ O _ i w444354
    obtain ⟨y, w258636, hy⟩ := hg O w121807
    obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := w676138 k L w357546.fg σ _ w444354.1
    obtain ⟨D₁, f₁, -⟩ := (w676138 k K w413455 σ u w269440.1).1
    rw [(ch z D w357546).2 D₂ f₂ y, w292363 b₀ f₀.dual D u, map_mul, map_mul] at hy
    rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, map_pow]
    refine v395425 hy (fun l => ?_) (h2 O) ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0)) ((Valuation.ne_zero_iff _).2 c0)
    by_cases c : ∀ i, algebraMap K L (w l i) ∈ O
    · obtain ⟨θ, χ, t, w368920⟩ := hw l
      refine (w597286 y fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 ?_).trans (le_max_left _ _)
      obtain ⟨δ₂, r₂⟩ := w744206 (D₂ (τ b))
      obtain ⟨δ₁, r₁⟩ := w744206 (D₁ (τ b))
      have k₁ := w107538 k K w413455 σ w848696 u i δ₁ w269440 un fun a m _ => by
        rw [r₁]
        exact v959090 f₁.dual w848696 _ a m
      rw [← r₂]
      refine eta K L O θ χ δ₂ (w368920 O w121807.2 c) ?_ (y b) (t.ge trivial) (w258636 b)
      rintro _ ⟨a, rfl⟩ m
      rw [r₂, v163401 w269440.1 f₁.dual D₂ f₂.dual, ← r₁]
      exact (v509008 o).2 (k₁ a trivial ((v509008 o).1 m))
    · exact v798554 o un.2.2 c ((w555825 D₂ f₂ y).2 w258636)
  have fin := hN w848696 _ key
  rw [map_div₀, map_pow, h1] at fin
  exact ⟨u, (w102785 k K w413455 σ w848696 u i w269440).2.1, v224196 e0 (le_max_left _ _) fin⟩

end w803620.w142994
