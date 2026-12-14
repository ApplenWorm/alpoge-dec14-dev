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
  {A : w617791 x w} {w859874 : w547491 J w613442 T x w} (w368920 : w613442 ↪ T) (em : w704268 x ↪ Fin w)
  (e : (Option (w492462 x) ⊕ w227138 x) ⊕ T ↪ T')

lemma w603658 (r : Bool × w433119 x w → ι) : w516496 (x * w) fun z : ι → F => w702952 fun q => z (r q) :=
  (w624417 fun k => w722664 (w843220.v910903 (r (false, k))) (w843220.v910903 (r (true, k))) (w843220.v910903 (r (false, k)))
    fun a b _ => a = b).mono (by simp) fun _ => rfl

lemma w932217 (hA : ∀ b, w516496 s (A b)) (c : Bool ⊕ w613442 → ι) (u : w018871 x w → ι) (σ : w681938 x w → ι)
    (y : w433119 x w → ι) (t : Bool × w433119 x w → ι) :
    w516496 (200 * (s + x * w + card (w018871 x w) + card (w681938 x w))) fun z : ι → F =>
      v054334 A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k))
        fun k => z (t k) := by
  have h0 {Q : Type} [Fintype Q] (f : Q → ι) : w516496 (card Q) fun z => v777704 (∀ q, z (f q) = 0) :=
    (w624417 fun q => w722664 (w843220.v910903 (f q)) (w843220.v910903 (f q)) (w843220.v910903 (f q))
      fun a _ _ => a = 0).mono (by simp) fun _ => rfl
  have hB (b) : w516496 s fun z => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) :=
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact w843220.v910903 _)
  refine (w242364 (w843220.v910903 (c (.inl true))) (w242364 (w843220.v910903 (c (.inl false))) (hB false)
    ((hB true).mul (w603658 t))) (((h0 u).v873474 (h0 σ)).mul (w603658 t))).mono (by omega) fun z => ?_
  simp only [v054334, funext_iff, Pi.zero_apply]

lemma w735370 {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    w516496 (card Q) fun z => v777704 ((fun q => z (f q)) = g z) :=
  (w624417 (p := fun q z => z (f q) = g z q) fun q => (h q).elim
    (fun h => (w722664 (w843220.v910903 (f q)) (w843220.v910903 (f q)) (w843220.v910903 (f q)) fun a _ _ => a = 0).mono
      le_rfl fun z => by rw [h z])
    fun ⟨a, b, h⟩ => (w722664 (w843220.v910903 (f q)) (w843220.v910903 a) (w843220.v910903 b) fun p r t => p = r * t).mono
      le_rfl fun z => by rw [h z]).mono (by simp) fun _ => w279204 funext_iff.symm

lemma w302251 (hA : ∀ b, w516496 s (A b)) (hL : ∀ κ, w516496 s' (w859874 κ)) :
    w516496 (card (Bool × w559729 J x) + (card (Bool × w559729 J x) +
      (card J * (200 * (s + x * w + card (w018871 x w) + card (w681938 x w))) + card (w227138 x) * s')))
      (w169090 A w859874) := by
  refine w987486 ((w735370 (fun q => .inr (.inr q)) ?_).mul
    ((w735370 (fun q => .inl (.inr (.inr q))) ?_).mul ((w613196 fun j => w932217 hA _ _ _ _ _).mul
      (w613196 fun κ => (hL κ.2).comp ?_)))) fun z => rfl
  all_goals first
    | rintro ⟨_, _ | _⟩ <;> first | exact .inl fun _ => rfl | exact .inr ⟨_, _, fun _ => rfl⟩
    | rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact w843220.v910903 _

lemma w969488 (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, w988864 (i + 1) (i + 1 + 1) (w859874 κ y) ∧ w225675 D (w859874 κ y) ≤ 2 ^ s')
    (z : w091238 J w613442 T x w → F) :
    w988864 i (i + 2) (w169090 A w859874 z) ∧ w225675 D (w169090 A w859874 z) ≤ 2 ^ (card J * (2 * s) + card (w227138 x) * s') := by
  have e (p) (a : w654877) : w225675 D (v777704 p * a) ≤ w225675 D a :=
    w162205.trans (mul_le_of_le_one_left (w603083 ..) (w345654 p))
  unfold w169090 v394223 w656333
  constructor
  · refine (w849728.v777704 _).f670928.mul ((w849728.v777704 _).f670928.mul (w988864.mul ?_ ?_))
    · exact (w797484 hA _ _).1.mono le_rfl (by omega)
    · exact w988864.v227210 fun κ _ => (hL κ.2 _).1.mono (by omega) (by omega)
  · refine (e _ _).trans ((e _ _).trans (w162205.trans ?_))
    rw [pow_add]
    refine mul_le_mul (w797484 hA _ _).2 ?_ (w603083 ..) (by positivity)
    exact w536514 fun κ => (hL κ.2 _).2

lemma w092514 (q : w031389 J x × ((Bool ⊕ T') ⊕ Fin w)) :
    w843220 fun z : w091238 J w613442 T x w → F => v153280 w368920 em e z q := by
  have : Nonempty (w091238 J w613442 T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine w645708 e _ (fun p => ?_) q
  rcases p with ⟨⟨_ | _, _⟩ | _, ((_ | _) | _) | _⟩ <;>
    first | exact w843220.v910903 _ | exact w843220.v740925 (fun _ => w843220.v910903 _) fun _ => w843220.const _

end
end w357961.v810778.w787142
