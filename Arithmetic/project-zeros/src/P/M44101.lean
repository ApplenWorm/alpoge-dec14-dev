module

public import P.M42797
import P.M03889
import P.M12953

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w122755

variable {I : Finset w656522} {j : ℕ} {g : Equiv.Perm (v257026 w656522)}

theorem w314343 (x : w142571 w656522) : w162415 (x.move g) = w162415 x := by
  have hi : Function.Injective (v973332.move g) := (w359708.w627128 g).injective
  have h : w947874 (x.move g) = w947874 x := funext fun E => by
    simp only [w947874, w142571.move, hi.eq_iff]
  unfold w162415; rw [h]

private theorem w833274 {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have key : ∀ {f f' : A → B}, (∀ a a', f a = f a' ↔ f' a = f' a') →
      #(univ.image f) ≤ #(univ.image f') := fun {f f'} h => by
    refine card_le_card_of_surjOn (Function.extend f' f id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact ⟨f' a, by simp, Function.FactorsThrough.extend_apply (fun a a' e => (h a a').2 e) id a⟩
  exact (key h).antisymm (key fun a a' => (h a a').symm)

variable {e : w731238 I j ≃ w731238 I j}
  (he : ∀ (Y : v973332 w656522) ω ω', (e ω).w501155 (Y.move g) = (e ω').w501155 (Y.move g) ↔ ω.w501155 Y = ω'.w501155 Y)
include he

theorem w927276 (Y : v973332 w656522) : w856124 (Y.move g) I j = w856124 Y I j := by
  have h : univ.image (w731238.w501155 (Y.move g) ∘ e) = univ.image (w731238.w501155 (Y.move g)) := by
    rw [← image_image, image_univ_equiv]
  rw [w856124, w856124, ← h]
  exact congrArg (fun n : ℕ => Real.log n) (w833274 (he Y))

theorem w635623 (x : w142571 w656522) : ((w928243 I j (x.move g)).v663963 e).Eqv (w928243 I j x) := by
  have hw : w514920 (x.move g) I j = w514920 x I j := by simp only [w514920, w142571.move, w927276 he]
  have hb := w314343 (g := g) x
  have d₁ := (w765066.w451212 I j (x.move g) (w162415 (x.move g))).v663963 e
  have d₂ := w765066.w451212 I j x (w162415 x)
  refine ⟨w765066.w597003 d₁ d₂ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.ge),
    w765066.w597003 d₂ d₁ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.le)⟩
  all_goals rcases l with _ | u
  exacts [.inl rfl, .inr ⟨some ⟨u, hb ▸ u.2⟩, rfl⟩, congrArg e (h none rfl),
    (he (x u) β β').2 (h (some ⟨u, hb ▸ u.2⟩) rfl), .inl rfl, .inr ⟨some ⟨u, hb.symm ▸ u.2⟩, rfl⟩,
    e.injective (h none rfl), (he (x u) β β').1 (h (some ⟨u, hb.symm ▸ u.2⟩) rfl)]

end w357961.v174784.w122755
