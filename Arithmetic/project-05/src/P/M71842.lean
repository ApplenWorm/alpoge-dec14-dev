module
public import P.M17639
public import P.M96904

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

def w399481 : Prop := ∀ q t : ℕ, 3 ≤ q → ∃ A : ℝ, 0 ≤ A ∧ w439130.w000119.w706379 1 q (1 / ((t : ℝ) + 1)) A

theorem w741161 (hH : w860407) (hS : w954789) (hC : w188367)
    (hE : w783681) (hT : w253928) (hR : w049638) (hQ : w057223) (h : w399481) : w445975 := by
  intro n t hn
  obtain ⟨A, hA, hF⟩ := h (n + 1) t (by omega)
  exact ⟨A, hA, w029809 hH hS hC hE hT hR hQ (by omega) hF⟩

theorem w490254 (h : w399481) (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 ≤ A ∧ w439130.w000119.w706379 1 (3 * r + 1) (1 / 4) A := by
  obtain ⟨A, hA, hF⟩ := h (3 * r + 1) 3 (by omega)
  refine ⟨A, hA, ?_⟩
  convert hF using 2
  norm_num

open scoped Classical in
theorem w487319 (hH : w860407) (hS : w954789) (hC : w188367)
    (hE : w783681) (hT : w253928) (hR : w049638) (hQ : w057223) (w962639 : w751630)
    (h3 : w845796) (hW : w053390) (hM : w771062) (w904687 : w488559) (w641307 : w921904)
    (hK : w100153) (h : w399481) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card : ℝ) -
          w387988.w345138.w466056 f 2 * X| ≤ C * (X : ℝ) ^ (1 - η) := by
  intro f hsep
  have w725415 : ∀ X : ℕ, ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card = w341782 f 2 X := by
    intro X
    unfold w341782
    congr 1
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => w641307 _
  rw [← w904687 f hsep 2 le_rfl]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · refine ⟨1, one_pos, 0, fun X _ => ?_⟩
    rw [w725415, hK f hsep h0 2 le_rfl X, sub_self, abs_zero, zero_mul]
  · obtain ⟨A, -, hF⟩ := w490254 h f.natDegree hr
    obtain ⟨C, hC'⟩ := w395221 hH hS hC hE hT hR hQ w962639 h3 hW hM hsep hr le_rfl hF
    exact ⟨w042680 f.natDegree A / 2, by unfold w042680; positivity, C, fun X _ => by rw [w725415]; exact hC' X⟩

theorem w493634 (hH : w860407) (hS : w954789) (hC : w188367)
    (hE : w783681) (hT : w253928) (hR : w049638) (hQ : w057223) (w962639 : w751630)
    (h3 : w845796) (hW : w053390) (hP : w956621) (hK : w595232) (hL : w952626)
    (h : w399481) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
      (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
        {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  intro f hsep hloc
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · exact hK f hsep h0 hloc
  · obtain ⟨A, -, hF⟩ := w490254 h f.natDegree hr
    exact w419111 hH hS hC hE hT hR hQ w962639 h3 hW hP hsep hr (hL f hloc) hF

end w439130.w859866
