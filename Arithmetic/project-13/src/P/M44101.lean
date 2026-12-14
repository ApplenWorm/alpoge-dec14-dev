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
  have h : w947874 (x.move g) = w947874 x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (w359708.w627128 g).injective.eq_iff)
  rw [w162415, w162415, h]

private theorem w833274 {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : w731238 I j ≃ w731238 I j}
  (he : ∀ (Y : v973332 w656522) ω ω', (e ω).w501155 (Y.move g) = (e ω').w501155 (Y.move g) ↔ ω.w501155 Y = ω'.w501155 Y)
include he

theorem w927276 (Y : v973332 w656522) : w856124 (Y.move g) I j = w856124 Y I j := by
  rw [w856124, w856124, ← w833274 (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem w710515 (x : w142571 w656522) : w514920 (x.move g) I j = w514920 x I j := by
  simp only [w514920, w142571.move, w927276 he]

theorem w635623 (x : w142571 w656522) : ((w928243 I j (x.move g)).v663963 e).Eqv (w928243 I j x) := by
  have hw : ((w936871 I j (x.move g) (w162415 x)).v663963 e).w579066 = (w936871 I j x (w162415 x)).w579066 :=
    congrArg Neg.neg (w710515 he x)
  rw [w928243, w928243, w314343]
  refine ⟨w765066.w597003 ((w765066.w451212 ..).v663963 e) (w765066.w451212 ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    w765066.w597003 (w765066.w451212 ..) ((w765066.w451212 ..).v663963 e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end w357961.v174784.w122755
