module

public import P.M07125
public import P.M21460

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace w357961.w080701.Top
open w903466

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X]
theorem w714819 {x y : X} (hx : w225675 x ^ 2 ≤ w530770 x y) (hy : w225675 y ^ 2 ≤ w530770 x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [v758105]
  linarith
variable [v767560 X]
theorem w387179 (x y : X) : w530770 x (x ⊞₂ y) = w225675 x ^ 2 + w530770 x y := by
  rw [w530770, w909958, w809199]; ring
theorem w865419 {x y z : X} (hx : w530770 x (y ⊞₂ z) ≤ w530770 x y + w530770 x z) (hy : w530770 y (x ⊞₂ z) ≤ w530770 y x + w530770 y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, w530770 w x + w530770 w y + w530770 w z ≤ w530770 (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [w828581 w x (y ⊞₂ z), w828581 w y z, w044525 w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [w206583] at h₁ h₂ h₃
  have h₄ := w828581 (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := w828581 (x ⊞₂ (y ⊞₂ z)) x z
  refine w714819 ?_ ?_ <;> rw [w909958, w909958] <;> linarith [w044525 y x, w044525 z x, w044525 z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M} (Q : w960669 a)

def v728589 : ℝ := w225675 (Q.F (e p 0)) ^ 2
theorem w211348 {d : v954643 p} (hd : d ≠ 0) : w225675 (Q.F d) ^ 2 = v728589 Q := by
  obtain ⟨g, hg, -⟩ := w084357 (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.w062493 g _ (v107074 0), w696799.w392085, w438667, v728589]
theorem w448288 {u v : v954643 p} (hu : u ≠ 0) (w573381 : v ≠ 0) : 0 ≤ w530770 (Q.F u) (Q.F v) := by
  by_cases h : u ∈ v532100 v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.w306921 r v (left_ne_zero_of_smul hu), w206583]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := w149267 w573381 h
    rw [← Q.w062493 g _ (v107074 0), ← Q.w062493 g _ (v107074 1), w696799.w392085, w696799.w392085, w314965, Q.w365569]
theorem flat {u v : v954643 p} (w573381 : v ≠ 0) (hu : u ∉ v532100 v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := w149267 w573381 hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (w864331 p 0) h
  rw [← map_add, ← Q.w062493 g _ ne, ← Q.w062493 g _ (v107074 0), ← Q.w062493 g _ (v107074 1), w696799.w392085, w696799.w392085, w696799.w392085,
    ← w127528, ← w127528, Q.w357752]

inductive w745122 : w467740 p → M.F → Prop
  | bot : w745122 ⊥ 0
  | step {B x d} : w745122 B x → d ∉ B → w745122 (v532100 d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : w467740 p} {x y ξ : M.F} {d : v954643 p}
theorem w475423 (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem w225766 (Q : w960669 a) (B : w467740 p) [FiniteDimensional (ZMod p) B] : ∃ x, w745122 Q B x :=
  w123433 (P := fun B => ∃ x, w745122 Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace w745122
theorem fin (h : w745122 Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : w745122 Q B x) (g : w921064 p) : w745122 Q (B.map g.1.toLinearMap) (a.w392085 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, w696799.w392085, w608777]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, w696799.w392085, w127528]
    change w745122 Q _ (a.w392085 g _ ⊞₂ a.w392085 g _)
    rw [Q.w062493 g _ (w475423 hd)]
    exact ih.step (by simpa using hd)
theorem v144756 (h : w745122 Q B x) {g : w921064 p} (hg : ∀ v ∈ B, g.1 v = v) : a.w392085 g x = x := by
  induction h with
  | bot => exact w608777 _ _
  | step _ hd ih =>
    rw [w696799.w392085, w127528]
    change a.w392085 g _ ⊞₂ a.w392085 g _ = _
    rw [Q.w062493 g _ (w475423 hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v w573381 => hg v (mem_sup_right w573381)]
theorem w713211 (h : w745122 Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ w530770 ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ w530770 ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [w452498 hd]
    linarith [w828581 ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (w475423 hd)]
theorem w792217 (h : w745122 Q B x) (hd : d ≠ 0) : 0 ≤ w530770 (Q.F d) x := by
  simpa using h.w713211 fun u _ hu => w448288 Q hd hu

variable (hQ : Q.w518530)
include hQ
theorem w775305 (h : w745122 Q B x) (hd : d ∉ B) : w530770 (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.w792217 (w475423 hd))
  obtain ⟨g, rfl, w278090⟩ := w084357 hd
  have := hQ _ (w278090.mono fun n hn => (h.map g⁻¹).v144756 hn)
  rwa [← w314965 (a.hom g) (a.w553964 g Unit), ← w696799.w392085, ← w696799.w392085, ← w696799.w444935, mul_inv_cancel, w696799.w312175,
    Q.w062493 g _ (v107074 0)] at this
theorem w803044 (h : w745122 Q B x) : w225675 x ^ 2 = v728589 Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [w909958, w452498 hd, ih, h.w775305 hQ hd, w211348 Q (w475423 hd)]
    ring
theorem swap {u v : v954643 p} (h : w745122 Q C x) (hu : u ∉ C) (w573381 : v ∉ v532100 u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => w573381 (mem_sup_right h)
  have u0 := w475423 hu
  have v0 := w475423 w573381
  refine w865419 ?_ ?_
  · rw [(h.step hu).w775305 hQ w573381]
    exact add_nonneg (w448288 Q v0 u0) (h.w792217 v0)
  · rw [(h.step hv').w775305 hQ (w921504 hu w573381)]
    exact add_nonneg (w448288 Q u0 v0) (h.w792217 u0)
private theorem w931513 (h : w745122 Q B x) (lines : ∀ u ∈ B, u ≠ 0 → v728589 Q ≤ w530770 x (Q.F u)) (h' : w745122 Q B y) :
    x = y := w714819 (h.w803044 hQ ▸ h'.w713211 lines) (h'.w803044 hQ ▸ h'.w713211 lines)
theorem w836883 (h : w745122 Q B x) : ∀ d ∈ B, d ≠ 0 → v728589 Q ≤ w530770 x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, w573381⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (w452498 w573381).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := w475423 w573381
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [w044525]
  obtain rfl | w575353 := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [w828581 (Q.F u) (Q.F v) x, w448288 Q d0 v0, lines u hu d0, w044525 x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.w306921 r v w575353, w387179, w211348 Q v0, h.w775305 hQ w573381, add_zero]
  by_cases hB : B ≤ v532100 u
  · obtain rfl : B = v532100 u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.w931513 hQ lines (w745122.bot.step (by simpa using u0)), w360789, ← Q.w306921 r v w575353,
      ← flat Q u0 (by simpa [smul_mem_iff _ w575353] using w573381), w387179, w211348 Q d0]
    exact le_add_of_nonneg_right (w448288 Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, w699763, w318943⟩ := w261796 hwu
    have split := w337716 hw (w699763 ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := w225766 Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [w699763] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => w573381 h.1
    have dim' : finrank (ZMod p) ↥(v532100 v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(v532100 v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [w452498 hv', w908452 hw (w699763 ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, w318943 u (mem_span_singleton_self u)⟩)) d0
    rw [h.w931513 hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ w573381)]
    linarith [w828581 (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), w448288 Q d0 (w475423 hw'),
      w044525 (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem v633342 (h : w745122 Q B x) (h' : w745122 Q B y) : x = y := h.w931513 hQ (h.w836883 hQ) h'
end w745122

end w357961.w080701.Top
