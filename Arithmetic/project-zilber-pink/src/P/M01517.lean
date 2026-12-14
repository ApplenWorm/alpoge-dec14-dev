import P.M76765
import P.M86607
import P.M73320
import P.M94339
import P.M09601
import P.M26016
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150 Over)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p}
theorem w215284 {w534445 : ℕ} {w531310 : w399838.Y.w632472} {Q : ∀ {n l : ℕ}, w692049.w555103 n l → ℕ → w476069.v574918 l → Prop} (h : w476069.w461842 (w185926 := w534445) (Sₜ := w531310) Q) : w386815 (w185926 := (Nat.mul 30 (Nat.add (w399838.Y.v836415 1) w534445))) (Sₜ := w531310) fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem w919610 {w534445 : ℕ} {w531310 : w399838.Y.w632472} {Q : ∀ (_ : ℕ) {n l : ℕ}, w692049.w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop} (h : w453426 (w185926 := w534445) (Sₜ := w531310) Q) :
    w386815 (w185926 := (Nat.mul 810000 (Nat.add (w399838.Y.v836415 2) w534445))) (Sₜ := w531310) fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := w581521.w380013.X.w386815.up ( (w215284 h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ v387606 l (w858843 e.tow681938)⟩)
theorem w468030 {w534445 : ℕ} {w531310 : w399838.Y.w632472} {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : w921096 (w185926 := w534445) (Sₜ := w531310) Q) : w386815 (w185926 := (Nat.mul 30 (Nat.add (w399838.Y.v836415 1) w534445))) (Sₜ := w531310) fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h g.tow681938; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem w561659 {w534445 : ℕ} {w531310 : w399838.Y.w632472} {Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop} (h : w786381 (w185926 := w534445) (Sₜ := w531310) Q) : w386815 (w185926 := (Nat.mul 30 (Nat.add (w399838.Y.v836415 1) w534445))) (Sₜ := w531310) fun e => ∃ c, Q e c :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
theorem w422338 (ty : w372996) (nat : w123242) (w656176 : w186554) (fb : w010274) (w : w460388) : w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) w613442 := w581521.w380013.X.w386815.up ( ((w919610 (w990750.w422338 ty nat w656176)).v873474 ((w919610 fb).v873474
  (w215284 w476069.w931625))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (w638869 w l j h)).2.1⟩)
variable {L L' d : ℕ} {a : w289150 e.w 𝒞 e.s L} {b : w289150 e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : w427199 e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : w427199 D.n ℚ}
namespace w613442
variable (κ : w613442 e)
include κ
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : w544874 p I π) (m : v974137 (Ideal.span {π}) x x')
include P m
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end
section
variable (P : w590302 p A) (l : Lift p φ)
include P l
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : w940399 D D d α) (o : Over a b η g α)
include hb c h o
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end w613442
theorem w083906 (k : w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) w613442) : w223634 := w581521.w380013.w786381.up ( k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.w056275 ha P l hb c h o, fun _ _ _ _ P m => κ.w714372 ha P m hb o⟩)
end w581521.w380013.X
