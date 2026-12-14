import P.M69038
import P.M81997

set_option autoImplicit false
noncomputable section
namespace w803620.w185610
open GT w955610 w740347.w196953.J Submodule Set

theorem v452872 (w769232 : w803620.w762566) (w641148 : w803620.w710439) : w803620.w811516 := by
  classical
  intro Ω R _ _ _ _ fg κ _ _ y D w357546 gt
  obtain ⟨Z₀, w512847⟩ := id fg
  obtain ⟨m, m0, g, w586492, hg⟩ := (w641148 Ω R fg κ y D w357546 Z₀ Subtype.val).1 gt
  have reg : ∀ j : Option Z₀, w161820 D m (fun _ => 1) (g * j.elim 1 Subtype.val) := by
    intro j O d
    obtain ⟨u, k, l⟩ := hg O d
    refine ⟨u, k, ?_⟩
    have a : O.valuation (j.elim 1 Subtype.val) ≤ ht (Subtype.val : Z₀ → R) O := by
      rcases j with _ | j
      · exact (map_one O.valuation).trans_le (le_max_left _ _)
      · exact (Finset.le_sup (f := fun i : Z₀ => O.valuation i.1) (Finset.mem_univ j)).trans (le_max_right _ _)
    have b : ht (Subtype.val : Z₀ → R) O ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
    rw [map_mul]
    exact (mul_le_mul' l a).trans_eq ((mul_right_comm _ _ _).trans (congrArg (· * O.valuation (w707046 D u) ^ m) (inv_mul_cancel₀ b)))
  obtain ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩ := v537254 (w707046 D) (q := Fintype.card κ + 1) m0 (fun _ x => w850611 Ω (D ·) x) (fun M x t u t0 r => by
    choose J w513829 using r
    exact subset_span ⟨J, (congrArg (v778588 (D ·)) (funext w513829)).trans (w367182 D t0 u)⟩) y w512847 w586492 fun j O o => w769232 Ω R fg κ y D w357546 m m0 _ (reg j) O o
  exact ⟨M, x, θ, e, N, h1, h2, h3, h4, h5⟩
end w803620.w185610
