import P.M97992
import P.M55862

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.w175992
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253
open w581521.w243304.Q (w722621)
open w581521.LT.A (B)
open w581521.w234091 (w892880 w277309 w680328 w776185)
open w581521.w933418 (w014786 v083616)
open w581521.Top.w782741 (w544209)
variable {Φ : ℕ → ℕ} {S : w911996}
theorem w714008 (f670928 : w399838.M.w612598 Φ) {D : w063846} {R : ℕ} (s : w399838.w224615 D R) :
    ∃ E, w823596 D E ∧ (∀ x, w564480 D x ↔ E *ᵥ x = x) ∧ w399838.M.w912200 (Φ R) fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, w140793⟩ := w240050.w620167.ex D
  obtain ⟨sq, w986238, -⟩ := w240050.w620167.w720830 D e w140793
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have w382967 : ∀ y, r e *ᵥ v337716 y = v337716 (e *ᵥ y) := fun y => (w801708 e y).symm
  replace w986238 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := w986238
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, w550753, (w986238 x).1, (w986238 x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    w399838.M.w423463 (w399838.M.w376479 fun i => w399838.M.w376479 fun j => w399838.M.w288929 ((f670928 D R e s w140793).1 i j)) fun p v _ h i j =>
      sub_mem (w838845 v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => w128633 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [w063846.w046811, ← w140793.1 y t, ← w382967, ← (w986238 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (w986238 x).2, ← mulVec_mulVec, show (Pi.single i 1 : w295602 D.n ℂ) = v337716 (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [v337716, q], w382967, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (w605519 _ _).trans (neg_eq_zero.2 (h y t))) (w140793.2 _).1
theorem w380065 (g : w399838.w265480 Φ) (pc : w234091.w516496) (w924829 : F.w311857) (w130284 : w234091.w825489) (w072722 : w909851) (w331580 : w399838.M.w453791 Φ) (w249014 : w399838.M.w481760 Φ S) (f670928 : w399838.M.w612598 Φ)
    (w902116 : w399838.M.w802107 Φ) (sub : w399838.M.w329620 Φ) (rc : w399838.M.w579120 Φ S) (w559951 : w399838.M.w988264 Φ S) : w399838.M.w220669 (w399838.w733626 Φ) S := by
  rintro D C c 𝔱 R - w774495
  have ch := g.v157470 w774495.1.1
  have nR : D.n ≤ R := w774495.1.2.1.1
  have b := w774495.2.1
  obtain ⟨d, d1, d0, G⟩ := w902116 D c 𝔱 R w774495
  obtain ⟨E, ce, kl, w430807⟩ := w714008 f670928 w774495.1
  choose D₁ w141602 φ z l s _ using fun U : {U // w014786 c 𝔱 U} => sub D c 𝔱 R w774495 U U.2
  have mk := w399838.M.w376479 fun U => w399838.M.w423463 (w331580.v817048 (Φ (Φ R))) (fun p v _ h σ t =>
    (w249014 (D₁ U) _ 3 (Φ R) (s U).1 w399838.M.w043570 (w072722 _ _ _ (l U).one.1.1).1 (s U).2.2.1 σ (h σ t)).2.1) le_rfl
  have r := fun U => rc _ _ _ _ (l U).one.1 rfl (s U)
  have o : w954675 D.L (1 : w427199 D.n ℚ) ∧ ∀ a, w776185 D c a → v083616 1 *ᵥ LT.A.v083616 a = LT.A.v083616 a := ⟨fun x => by simp, fun a _ => by rw [w501138, one_mulVec]⟩
  have a := w399838.M.w675419 (w399838.M.w675419 mk w430807) (w399838.M.w675419 (w399838.M.w330143 d0) (w399838.M.w330143 three_pos))
  refine ⟨⟨w399838.M.w423463 (w399838.M.w675419 (w399838.M.w675419 a (w399838.M.w736680 (w399838.M.w336578 g (Φ R) D.n d0))) (w399838.M.w376479 fun U => (r U).1))
      (fun p v hp ⟨⟨⟨⟨mk, w430807⟩, dp, _⟩, al⟩, h⟩ M w243174 σ u F m => w412269 hp b G dp m ce kl w430807 o.1 o.2 (mul_pos w243174.1 d0) fun U t => ?_) (by omega),
    w399838.M.w157990 (w399838.M.w531484 (w399838.M.w531484 (w399838.M.w748473 fun U => (r U).2) (w399838.M.w373280 (Φ (Φ R)))) (w399838.M.w809396 a))
      (fun p v hp ⟨⟨h, sp⟩, ⟨mk, w430807⟩, dp, w042049⟩ M j w335936 => ?_) (by omega)⟩,
    w399838.M.w157990 (w399838.M.w531484 (w399838.M.w748473 fun U => w559951 _ _ _ _ (l U).one.1 rfl (s U)) (w399838.M.w809396 a))
      (fun p v hp ⟨h, ⟨mk, _⟩, dp, _⟩ σ u π F m e => w097175 hp b G dp m ?_ fun U t => ?_) (by omega)⟩
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, w040962 (l _) w924829 w130284 pc m₁ m (by simpa using ⟨w243174.1, d0⟩), h _ _ (w658188 hp (by
      simpa using LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (w544209 (l ⟨U, t⟩).w384715.2.1))) (w722621 w243174 al)) σ u₁ F m₁⟩
  · have M0 := mul_pos (Nat.pos_of_ne_zero (n := M) (by rintro rfl; exact hp.one_lt.ne' (by simpa using w335936))) d0
    have w314287 := mul_pos M0 (pow_pos hp.pos j)
    refine ⟨fun σ u F m => w412269 hp b G dp m ce kl w430807 o.1 o.2 M0 fun U t => ?_, fun δ ty σ u F m =>
      w412269 hp b G dp m ce kl w430807 ty.1.choose_spec.2.1.1 (fun _ => w046201 hp w042049 b ty) M0 fun U t => ?_⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
      exact ⟨_, _, _, _, 1, _, l ⟨U, t⟩, by simp, w040962 (l _) w924829 w130284 pc m₁ m w314287, (h ⟨U, t⟩ _ j (w335936.mul_left dp)).1 σ u₁ F m₁⟩
    · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inr ⟨sp, F⟩)
      obtain ⟨δ₁, t₁, e⟩ := v163401 (l ⟨U, t⟩) ty
      exact ⟨_, _, _, _, δ₁, _, l ⟨U, t⟩, e, w040962 (l _) w924829 w130284 pc m₁ m w314287, (h ⟨U, t⟩ _ j (w335936.mul_left dp)).2 δ₁ t₁ σ u₁ F m₁⟩
  · have : π ≠ 0 := by
      rintro rfl
      exact hp.ne_zero (by simpa [Nat.sub_ne_zero_of_lt hp.one_lt] using e)
    rw [div_mul_div_cancel₀ this, div_self ((map_ne_zero σ).2 this)]
  · obtain ⟨u₁, m₁⟩ := mk ⟨U, t⟩ σ (.inl F)
    exact ⟨_, _, _, _, _, l ⟨U, t⟩, w040962 (l _) w924829 w130284 pc m₁ m hp.pos, h _ σ u₁ π F m₁ e⟩

end w581521.w243304.w175992
