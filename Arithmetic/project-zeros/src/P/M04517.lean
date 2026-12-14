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
theorem w714819 {x y : X} (hx : w225675 x ^ 2 ≤ w530770 x y) (hy : w225675 y ^ 2 ≤ w530770 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [w903466.v758105 x y, dist_nonneg (x := x) (y := y)])

variable [v767560 X]
theorem w387179 (x y : X) : w530770 x (x ⊞₂ y) = w225675 x ^ 2 + w530770 x y := by
  have h := w903466.v758105 x (x ⊞₂ y)
  rw [w903466.w809199, w903466.w909958] at h
  linarith

theorem w865419 {x y z : X} (hx : w530770 x (y ⊞₂ z) ≤ w530770 x y + w530770 x z)
    (hy : w530770 y (x ⊞₂ z) ≤ w530770 y x + w530770 y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine w714819 ?_ ?_ <;> linarith [w828581 (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z), w828581 x y z,
    w828581 (x ⊞₂ (y ⊞₂ z)) x z, w387179 x (y ⊞₂ z), w828581 y x (y ⊞₂ z), w387179 y z,
    w828581 z x (y ⊞₂ z), w828581 z y z, w206583 z, w909958 x (y ⊞₂ z), w909958 y z,
    w909958 y (x ⊞₂ z), w909958 x z,
    w044525 x y, w044525 x z, w044525 y z, w044525 (x ⊞₂ (y ⊞₂ z)) x, w044525 (x ⊞₂ (y ⊞₂ z)) y,
    w044525 (x ⊞₂ (y ⊞₂ z)) z]

end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}
  (Q : w960669 a)

def v728589 : ℝ := w225675 (Q.F (e p 0)) ^ 2

private theorem w939713 (g : w921064 p) (z w : M.F) : a.w392085 g (z ⊞₂ w) = a.w392085 g z ⊞₂ a.w392085 g w :=
  w127528 _ _ z w


theorem w211348 {d : v954643 p} (hd : d ≠ 0) : w225675 (Q.F d) ^ 2 = v728589 Q := by
  obtain ⟨g, hg, -⟩ := w084357 (B := ⊥) (d := d) (by simpa using hd)
  rw [v728589, ← hg, ← Q.w062493 g _ (v107074 0)]
  exact congrArg (· ^ 2) (w438667 _ _ _)

theorem w448288 {u v : v954643 p} (hu : u ≠ 0) (w573381 : v ≠ 0) : 0 ≤ w530770 (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ v532100 u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.w306921 c u fun hc => w573381 (by simp [hc]), w903466.w206583]
    positivity
  obtain ⟨g, h0, h1⟩ := w149267 hu huv
  rw [← h0, ← h1, ← Q.w062493 g _ (v107074 0), ← Q.w062493 g _ (v107074 1), w044525]
  exact ((w314965 _ _ _ _).trans Q.w365569).ge

theorem flat {u v : v954643 p} (w573381 : v ≠ 0) (hu : u ∉ v532100 v) :
    Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, h0, h1⟩ := w149267 w573381 hu
  have := congrArg (a.w392085 g) Q.w357752
  rwa [w939713, w939713, Q.w062493 g _ fun h => by simpa using congrArg (w864331 p 0) h,
    Q.w062493 g _ (v107074 1), Q.w062493 g _ (v107074 0),
    map_add, h0, h1] at this

inductive w745122 : w467740 p → M.F → Prop
  | bot : w745122 ⊥ 0
  | step {B x d} : w745122 B x → d ∉ B → w745122 (v532100 d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : w467740 p} {x y ξ : M.F} {d : v954643 p}
theorem w475423 (hd : d ∉ B) : d ≠ 0 := by
  rintro rfl
  exact hd (zero_mem _)

theorem w225766 (Q : w960669 a) (B : w467740 p) [FiniteDimensional (ZMod p) B] : ∃ x, w745122 Q B x :=
  w123433 (P := fun D => ∃ x, w745122 Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ =>
    ⟨_, hx.step hd⟩

namespace w745122
theorem fin (h : w745122 Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step => exact Submodule.finiteDimensional_sup _ _

theorem map (h : w745122 Q B x) (g : w921064 p) : w745122 Q (B.map g.1.toLinearMap) (a.w392085 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, show a.w392085 g 0 = 0 from w608777 _ _]; exact .bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, w939713,
      Q.w062493 g d (w475423 hd)]
    exact ih.step fun hm => hd (by obtain ⟨w, hw, w721472⟩ := mem_map.1 hm; rwa [← g.1.injective w721472])

theorem v144756 (h : w745122 Q B x) {g : w921064 p} (hg : ∀ v ∈ B, g.1 v = v) : a.w392085 g x = x := by
  induction h with
  | bot => exact w608777 _ _
  | @step B x d h hd ih =>
    rw [w939713, Q.w062493 g d (w475423 hd), hg d (mem_sup_left (mem_span_singleton_self d)),
      ih fun w hw => hg w (mem_sup_right hw)]

theorem w713211 (h : w745122 Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ w530770 ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ w530770 ξ x := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [w452498 hd, mul_add, mul_one]
    linarith [ht d (mem_sup_left (mem_span_singleton_self d)) (w475423 hd),
      ih fun w hw => ht w (mem_sup_right hw), w828581 ξ (Q.F d) x]

theorem w792217 (h : w745122 Q B x) (hd : d ≠ 0) : 0 ≤ w530770 (Q.F d) x := by
  simpa using h.w713211 fun w _ hw => w448288 Q hd hw

variable (hQ : Q.w518530)
include hQ
theorem w775305 (h : w745122 Q B x) (hd : d ∉ B) : w530770 (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.w792217 (w475423 hd))
  obtain ⟨g, hg, w965006⟩ := w084357 hd
  rw [← hg, ← Q.w062493 g _ (v107074 0), ← w696799.w312175 (a := a) (x := x), ← mul_inv_cancel g,
    w696799.w444935]
  exact (w314965 _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [w965006] with n hn using (h.map g⁻¹).v144756 hn

theorem w803044 (h : w745122 Q B x) : w225675 x ^ 2 = v728589 Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [w909958, ih, w211348 Q (w475423 hd), h.w775305 hQ hd, w452498 hd]
    ring

theorem swap {u v : v954643 p} (h : w745122 Q C x) (hu : u ∉ C) (w573381 : v ∉ v532100 u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hu0 := w475423 hu
  have w961853 := w475423 w573381
  apply w865419
  · rw [(h.step hu).w775305 hQ w573381]
    linarith [w448288 Q w961853 hu0, h.w792217 w961853]
  · rw [(h.step fun w402475 => w573381 (mem_sup_right w402475)).w775305 hQ (w921504 hu w573381)]
    linarith [w448288 Q hu0 w961853, h.w792217 hu0]

private theorem w931513 (h : w745122 Q B x) (lines : ∀ u ∈ B, u ≠ 0 → v728589 Q ≤ w530770 x (Q.F u))
    (h' : w745122 Q B y) :
    x = y := by
  have := h'.w713211 lines
  exact w714819 (by rwa [h.w803044 hQ]) (by rwa [h'.w803044 hQ])

theorem w836883 (h : w745122 Q B x) : ∀ d ∈ B, d ≠ 0 → v728589 Q ≤ w530770 x (Q.F d) := by
  suffices ∀ n, ∀ {B x}, w745122 Q B x → finrank (ZMod p) B = n → ∀ d ∈ B, d ≠ 0 →
      v728589 Q ≤ w530770 x (Q.F d) from this _ h rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro D z h hn w hw hw0
  cases h with
  | bot => exact absurd ((mem_bot _).1 hw) hw0
  | @step B x v h w573381 =>
  have := h.fin
  have w961853 := w475423 w573381
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), w452498 w573381]
    linarith
  have w330328 : ∀ u Y, u ≠ 0 → v728589 Q ≤ w530770 Y (Q.F w) → v728589 Q ≤ w530770 (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY => by
    rw [w044525] at hY ⊢
    linarith [w828581 (Q.F w) (Q.F u) Y, w448288 Q hw0 hu]
  by_cases hwB : w ∈ B
  · exact w330328 v x w961853 (ih _ hlt h rfl _ hwB hw0)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := fun h0 => hwB (by simpa [h0] using ht)
  by_cases w846707 : t = 0
  · rw [w846707, add_zero, Q.w306921 r v hr, w044525, w387179, w211348 Q w961853]
    linarith [h.w792217 w961853]
  by_cases hle : B ≤ v532100 t
  · have hB : B = v532100 t := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    have hx : x = Q.F t := w931513 hQ h (ih _ hlt h rfl) (by
      rw [hB]; simpa [w360789] using w745122.bot.step (Q := Q) (d := t) (by simpa using w846707))
    rw [hx, ← Q.w306921 r v hr,
      ← flat Q w846707 fun hm => hwB (hB ▸ add_mem hm (mem_span_singleton_self t)),
      w044525, w387179, w211348 Q hw0]
    linarith [w448288 Q hw0 w846707]
  obtain ⟨w', w368841, hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := w261796 hwt
  have w018247 : φ w' ≠ 0 := hφ ▸ one_ne_zero
  have hsup := w337716 w368841 w018247
  set D := B ⊓ LinearMap.ker φ
  have : FiniteDimensional (ZMod p) D := Submodule.finiteDimensional_of_le inf_le_left
  have w669210 : w' ∉ D := fun hm => w018247 (mem_inf.1 hm).2
  have w889214 : v ∉ D := fun hm => w573381 (mem_inf.1 hm).1
  obtain ⟨z, hz⟩ := w225766 Q D
  rw [w931513 hQ h (ih _ hlt h rfl) (hsup ▸ hz.step w669210), hz.swap hQ w669210 (by rwa [hsup])]
  refine w330328 w' _ (w475423 w669210) (ih _ ?_ (hz.step w889214) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), w452498 w889214, ← w908452 w368841 w018247]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self v)))
      (mem_sup_right (mem_inf.2 ⟨ht, hφt t (mem_span_singleton_self t)⟩))

theorem v633342 (h : w745122 Q B x) (h' : w745122 Q B y) : x = y :=
  w931513 hQ h (h.w836883 hQ) h'

end w745122

end w357961.w080701.Top
