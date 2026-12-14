module

public import P.M66759

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J w613442 T T' ι : Type} [Fintype J] [Fintype w613442] [Fintype T] [Fintype T']
  {A : w617791 x w} {w859874 : w547491 J w613442 T x w} (w368920 : w613442 ↪ T) (em : w704268 x ↪ Fin w) (e : (Option (w492462 x) ⊕ w227138 x) ⊕ T ↪ T')

lemma w603658 (r : Bool × w433119 x w → ι) : w516496 (x * w) fun z : ι → F => w702952 fun q => z (r q) := by
  simpa [w702952] using w624417 fun k : w433119 x w => w722664 (.v910903 (r (false, k))) (.v910903 (r (true, k))) (.v910903 (r (true, k)))
    fun a b _ => a = b

lemma w932217 (hA : ∀ b, w516496 s (A b)) (c : Bool ⊕ w613442 → ι) (u : w018871 x w → ι) (σ : w681938 x w → ι) (y : w433119 x w → ι)
    (t : Bool × w433119 x w → ι) : w516496 (200 * (s + x * w + card (w018871 x w) + card (w681938 x w))) fun z : ι → F =>
      v054334 A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, w516496 s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .v910903 _)
  exact w550935 (w242364 (.v910903 _) (w242364 (.v910903 _) (a _) ((a _).mul (w603658 t)))
    ((w782360 (w174327 (fun _ => .v910903 _) fun _ => .const _) (w174327 (fun _ => .v910903 _) fun _ => .const _)).mul (w603658 t)))
    (by omega)

lemma w735370 {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    w516496 (card Q) fun z => v777704 ((fun q => z (f q)) = g z) := by
  refine (w624417 (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => w279204 funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [w722664 (.v910903 (f q)) (.v910903 (f q)) (.v910903 (f q)) fun a _ _ => a = 0,
    w722664 (.v910903 (f q)) (.v910903 a) (.v910903 b) fun a b c => a = b * c]

lemma w302251 (hA : ∀ b, w516496 s (A b)) (hL : ∀ κ, w516496 s' (w859874 κ)) :
    w516496 (card (Bool × w559729 J x) + (card (Bool × w559729 J x) +
      (card J * (200 * (s + x * w + card (w018871 x w) + card (w681938 x w))) + card (w227138 x) * s'))) (w169090 A w859874) := by
  refine (w735370 _ ?_).mul ((w735370 (ι := w091238 J w613442 T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((w613196 fun j => w932217 (ι := w091238 J w613442 T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (w613196 fun κ : w227138 x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .v910903 _

lemma w969488 (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, w988864 (i + 1) (i + 1 + 1) (w859874 κ y) ∧ w225675 D (w859874 κ y) ≤ 2 ^ s') (z : w091238 J w613442 T x w → F) :
    w988864 i (i + 2) (w169090 A w859874 z) ∧ w225675 D (w169090 A w859874 z) ≤ 2 ^ (card J * (2 * s) + card (w227138 x) * s') := by
  refine ⟨(w849728.v777704 _).f670928.mul ((w849728.v777704 _).f670928.mul (((w797484 hA _ _).1.mono le_rfl (by omega)).mul
    (w988864.v227210 fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [w169090, mul_comm, w656333, mul_comm (v777704 _), pow_add]
  exact w153362 (w153362 (w162205.trans (mul_le_mul (w797484 hA _ _).2 (w536514 fun κ => (hL ..).2)
    (w603083 ..) (by positivity))) _) _

lemma w092514 (q : w031389 J x × ((Bool ⊕ T') ⊕ Fin w)) : w843220 fun z : w091238 J w613442 T x w → F => v153280 w368920 em e z q := by
  have : Nonempty (w091238 J w613442 T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine w645708 e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .v910903 _
    | exact w843220.v740925 (fun _ => .v910903 _) fun _ => .const _

end
end w357961.v810778.w787142
