module

public import P.M07125

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}

theorem w612760 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem w329652 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out : p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, w612760]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
theorem w696799.w566986 {G : Type} [Group G] (a : w696799 G M) (g : G) (x y : M.F) :
    dist (a.w392085 g x) (a.w392085 g y) = dist x y := (w673103 _ _).dist_eq x y

namespace v287062
variable {X Y : v287062 a}
theorem w890334 (X : v287062 a) (g : w921064 p) (s) :
    a.w392085 g (X.w803705 s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (w924615 s)) ⊞₂ X.H (w246182 g (w953457 s))) := by
  rw [← X.w062493 g _ (w888454 s), ← X.w985462 g _ (w155416 s), w803705, w696799.w392085, w919229, w127528]
  rfl
theorem w184603 (s s' : OnePoint (ZMod p)) :
    ∃ g : w921064 p, ∀ X : v287062 a, a.w392085 g (X.w803705 s) = X.w803705 s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := w329652 s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := w329652 s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := w921064.w042195 h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [w890334, e, e', X.w306921 r _ hr, X.w524043 r' _ hr', hs, w803705]⟩
theorem w523684 (X Y : v287062 a) (s s') : dist (X.w803705 s) (Y.w803705 s) = dist (X.w803705 s') (Y.w803705 s') := by
  obtain ⟨g, h⟩ := w184603 (a := a) s s'
  rw [← h, ← h, w696799.w566986]
theorem w220196 (X : v287062 a) (s) : w225675 (X.w803705 s) ^ 2 = w225675 (X.f 0) ^ 2 / 2 := by
  classical
  rw [← w206583, X.w863753.w320822, ite_eq_left rfl, w087324, w206583]
theorem w272639 (X : v287062 a) (s s') : w225675 (X.w803705 s) = w225675 (X.w803705 s') :=
  (sq_eq_sq₀ (w603083 _) (w603083 _)).1 (by rw [w220196, w220196])
theorem v874542.w236224 (h : v874542 X Y) (s) : w530770 (X.w803705 s) (Y.w803705 s) = w087324 X Y / 2 := by
  classical
  rw [h.w320822, ite_eq_left rfl]
theorem v874542.w069370 (h : v874542 X Y) (h0 : w087324 X Y = 0) (s t) : w530770 (X.w803705 s) (Y.w803705 t) = 0 := by
  classical
  rw [h.w320822, h0]
  simp
theorem w538320 (X : v287062 a) : w225675 X.V ^ 2 = 2 * w225675 (X.f 0) ^ 2 := by
  rw [V, w909958, X.w365569, X.w211348 (v107074 1)]
  ring
theorem w218133 (X : v287062 a) (s) : w530770 (X.w803705 s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := w909958 (X.w803705 s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.w354287 s).1, X.w211348 (w888454 s), w220196, w889675, mul_pow, w538320] at h
  push_cast at h
  linarith
theorem w192788 (X Y : v287062 a) (s) :
    dist (X.w803705 s) (Y.w803705 s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e : (w825630 p 0 1).1 (e p 0) = e p 1 := by simp [w825630]
    rw [f, f, ← e, ← X.w062493 _ _ (v107074 0), ← Y.w062493 _ _ (v107074 0), w696799.w566986]
  have h₂ := w933315 (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [w523684 X Y s OnePoint.infty, w803705, w803705, w903466.v039638]
  change _ * dist (X.f 1 ⊞₂ X.h 0) (Y.f 1 ⊞₂ Y.h 0) ≤ _
  push_cast
  linarith
theorem w055130 (ι : ℕ ↪ ℕ) : ∃ g : w921064 p, ∀ (X : v287062 a) s, (X.v163401 ι).w803705 s = a.w392085 g (X.w803705 s) := by
  obtain ⟨g, hg⟩ := w921064.w911203 (p := p) (n := 2) (fun i => e p (ι i)) (fun i => w864331 p (ι i))
    (fun i => w689043 _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have w573381 : ∀ s, g.1 (w924615 s) = w166090 ι (w924615 s) := by
    rintro (_ | s)
    · exact h₁.1.trans (w331788 ι 1).symm
    · change g.1 (e p 0 + s • e p 1) = w166090 ι (e p 0 + s • e p 1)
      rw [map_add, map_add, _root_.map_smul, _root_.map_smul, h₀.1, h₁.1, w331788, w331788]
  have hφ : ∀ s, w246182 g (w953457 s) = w946462 ι (w953457 s) := by
    rintro (_ | s)
    · exact h₀.2.trans (w404810 ι 0).symm
    · change w246182 g (s • w864331 p 0 - w864331 p 1) = w946462 ι (s • w864331 p 0 - w864331 p 1)
      rw [← w404810] at h₀ h₁
      rw [w246182, w946462, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [w890334, w573381, hφ]; rfl⟩
end v287062

end w357961.w080701
