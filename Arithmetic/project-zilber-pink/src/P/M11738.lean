import P.M28900
import P.M86607
import P.M75325
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150 Over)
open w692049 (w277309)
open w476069.w413174 (w147120)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L M N N' d : ℕ} {r : w682062 e.toLoc} {𝔞 : w691908 r N}
  {P P' Q Q' : w300491 e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : w427199 e.s.N A}
theorem w452280 (k : w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) w613442) (aut : w476069.w271660) : w386815 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) w322545 := w581521.w380013.X.w386815.up ( (k.v873474 ((w215284 aut).v873474 (w215284 w476069.w931625))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := w638869 (e := e) κ.w644784 l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.w113447 κ.w518100).v224196
  have w := u _ o
  have w' := u ℂ (w638869 κ.w644784 l j fun _ => trivial)
  rw [(v _ ⊤ (w638869 κ.w644784 l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (w638869 κ.w644784 l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (w835229 (Λ := ⊤)).1
  have q : ∀ {δ : w427199 e.s.N ℤ} {k k₀ : w427199 e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (w179757 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, w147120 j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (w147120 j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact w766342 (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀)
namespace w613442
variable (κ : w613442 e)
include κ
variable (w599590 : w084715 e)
include w599590
end w613442
theorem w044926 (κ : w613442 e) (w042884 : w491688 (rfl : w030203 = w386815 (w185926 := _) (Sₜ := _) _) e) (s : 𝔞.v568754 P Q) {g} (u : g ∈ w476069.G e.H ⊤ ⊤) :
    ∃ 𝔟 : w691908 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.v568754 (P.v099498 g) (Q.v099498 g) := by
  have w : ∀ h G, e.w696482 ⊤ 𝔞.b h G → e.w696482 ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (w567620 κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, w196953 P h 𝔞.b → w196953 (P.v099498 g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (w042884.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (w567620 κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, w731638, w969539, z, k, z', k', w120277, w393090, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', w911472 t g, w911472 t' g, g1, g2, w731638, w969539, z, k, z', k', w120277, w393090, ⟨T.1, w351016 T.2 g⟩,
    ⟨T'.1, (w567620 κ u N).symm ▸ w351016 T'.2 g⟩, l⟩
end w581521.w380013.X
