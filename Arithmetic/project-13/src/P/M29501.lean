import P.M00409
import P.M87647

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w178017
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

theorem w734501 : w469415 := by
  intro n σ _ _ α γ w713276 a ha k p _ _ W η Λ 𝒥 l hK hη w018422 hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, w749115, parts⟩ := w550942.w607179 w713276 ha
  have dep : ∀ (l : Λ) m, w499190 (fun j => w550942.w946033 η Λ a (α, l, j)) (m + 1) ≤
      w499190 (fun j => w550942.w946033 η Λ a (γ, l, j)) m := fun l m => by
    rw [w550942.w389800, w550942.w389800]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, w158275 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (w550942.v532100 E α γ (w342176 (N v))) (w550942.w946033 η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := w550942.w950199 (N v)
    simpa only [one_mul, w550942.w172087] using w550942.w949576 hE w713276 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := w550942.v768555 hs
  simp only [label]
  rw [w550942.w172087, w550942.w172087, w550942.w949576 hE w713276 𝒥 hβ hχ dep,
      w550942.w232714 𝒥 hE, w749115,
    w550942.w436899 hN fun t => 𝒥.comb (w550942.v532100 E α γ t) (w550942.w946033 η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := w550942.w871798 𝒥 hE w713276 hK hη w018422 hl (b := w550942.w946033 η Λ b)
    (fun l m => by simp only [w550942.w938749, w550942.w389800, hb, sub_self]) hc (parts η Λ)
        (card.symm ▸ hp) s
  have size := (w550942.w857473 (Finset.univ.map ⟨_, hN⟩) _ s).trans
      (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    w550942.w252958 𝒥 (w550942.w418397 hE w713276 t) hη w018422 hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, w080701.lo η x ^ 2 * w080701.v489123 η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (w550942.w837667 hη w018422)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := w550942.w266498 (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (w550942.w281221 hη w018422 hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end w439130.E.w178017
