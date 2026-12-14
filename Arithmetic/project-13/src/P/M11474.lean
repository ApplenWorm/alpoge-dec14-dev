module

public import P.M56694
import P.M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w856741
open w903466 v767560 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X Y Z : v287062 a}

theorem w401483 (h : v874542 Z X) (s) : w478944 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.w803705 s) :=
  (X.w816516.w083920.1 (h.w341521 s).1).v391426 _
theorem w943334 (h : v874542 Z X) : w478944 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    w478944 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  obtain ⟨-, f₀, h₁⟩ := h.w341521 (0 : ZMod p)
  obtain ⟨-, f₁, h₀⟩ := h.w341521 OnePoint.infty
  rw [w066559] at f₀
  rw [w063900] at h₁
  exact ⟨((X.w816516.w083920.1 (X.w816516.w867545 f₀ f₁)).v391426 _).smul _,
    ((X.w816516.w083920.1 (X.w816516.w867545 h₀ h₁)).v391426 _).smul _⟩

def w340722 (Z X : v287062 a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem w634530 (h : v874542 Z X) (s t) :
    Z.F (w924615 s) ⊞₂ X.H (w953457 t) = (Z.w803705 s ⊞₂ X.w803705 t) ⊞₂ w340722 Z X := by
  rw [← (Z.w354287 s).1, ← (X.w354287 t).2]
  exact w478944.w593003 (Z.w816516.smul _) (X.w816516.smul _).symm (w401483 Z.w863753 s) (w401483 h.symm t)
    (w401483 h s).symm (w401483 X.w863753 t).symm (w943334 h).1.symm

theorem w514747 (h : v874542 Z X) {s t} (hst : s ≠ t) :
    (Z.F (w924615 s) ⊞₂ X.H (w953457 t)) ⊞₂ (Z.F (w924615 t) ⊞₂ X.H (w953457 s)) = w340722 Z X ⊞₂ w340722 Z X := by
  obtain ⟨w224517, par⟩ := w710409 (X.w816516.smul (1 / 2)).symm (Z.w816516.smul (1 / 2)) (w943334 h).1.symm
    (w943334 h).2.symm
  have w403448 := fun s t => w478944.box w224517 (par _ (w401483 h s).symm (w401483 Z.w863753 s))
    (par _ (w401483 X.w863753 t).symm (w401483 h.symm t))
  have zero := (w710409 (X.w447189 hst.symm) (Z.w447189 hst) (w623530 h hst).symm (w623530 h hst.symm)).1
  rw [w634530 h, w634530 h, w340722,
    w478944.w593003 w224517 w224517 (w403448 s t) (w403448 t s) (w403448 s t) (w403448 t s) (w216329 w224517), zero, w305512]

theorem w118442.w284285 (hf : w118442 Z X) (h : v874542 Z X) {s t u} (hst : s ≠ t) (w905690 : s ≠ u) :
    Z.F (w924615 s) ⊞₂ X.H (w953457 t) = Z.F (w924615 s) ⊞₂ X.H (w953457 u) := by
  rw [w634530 h, w634530 h, hf s t u hst w905690]

theorem w127982 {d : v954643 p} {φ φ' : w042895 p} (hφ : w736061 p φ) (hφ' : w736061 p φ') (hd : φ d = 1)
    (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : w921064 p, g.1 (e p 0) = d ∧ w246182 g (w864331 p 0) = φ ∧ w246182 g (w864331 p 0 - w864331 p 1) = φ' := by
  have hψ : w736061 p (φ - φ') := ⟨sub_ne_zero.2 ne, by
    filter_upwards [hφ.2, hφ'.2] with n h₁ h₂
    simp [h₁, h₂]⟩
  obtain ⟨v, w573381⟩ := LinearMap.surjective_of_ne_zero hψ.1 1
  obtain ⟨g, hg⟩ := w921064.w911203 ![d, v - φ v • d] ![φ, φ - φ'] (by simp [Fin.forall_fin_two, hφ, hψ])
    (by simpa [Fin.forall_fin_two, hd, hd'] using w573381)
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  rw [w246182, LinearMap.sub_comp]
  exact (congrArg₂ (· - ·) (hg 0).2 (hg 1).2).trans (sub_sub_cancel φ φ')

theorem w118442.v489398 (hf : w118442 Z X) (h : v874542 Z X) {d : v954643 p} {φ φ' : w042895 p} (hφ : w736061 p φ)
    (hφ' : w736061 p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) : Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.w524043 _ φ (inv_ne_zero hd), ← X.w524043 _ φ' (inv_ne_zero hd')]
  by_contra ne
  obtain ⟨g, h₀, h₁, h₂⟩ := w127982 (d := d) (hφ.smul (inv_ne_zero hd)) (hφ'.smul (inv_ne_zero hd'))
    (by simp [hd]) (by simp [hd']) fun e => ne (by rw [e])
  have key := congrArg (a.w392085 g) (hf.w284285 h w080019 zero_ne_one')
  rw [w939713, w939713, Z.w062493 g _ (w888454 _), X.w985462 g _ (w155416 _), X.w985462 g _ (w155416 _),
    w066559, w232867, h₀] at key
  exact ne (h₁ ▸ h₂ ▸ key)

def w883037 (d : v954643 p) : w042895 p := Classical.epsilon fun φ => w736061 p φ ∧ φ d ≠ 0
theorem w197613 {d : v954643 p} (hd : d ≠ 0) : w736061 p (w883037 d) ∧ w883037 d d ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := w871280 ![d] (by simpa using hd)
  exact Classical.epsilon_spec (p := fun φ => w736061 p φ ∧ φ d ≠ 0)
    ⟨φ 0, hφ 0, by simpa using (h 0 0).trans_ne one_ne_zero⟩
def w610675 (Z X : v287062 a) (d : v954643 p) : M.F := Z.F d ⊞₂ X.H (w883037 d)

section w960669
variable (hf : w118442 Z X) (h : v874542 Z X)
include hf h
theorem w118442.w161979 {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hd : φ d ≠ 0) :
    w610675 Z X d = Z.F d ⊞₂ X.H φ := by
  have hd' := w197613 (d := d) fun e => hd (by rw [e, map_zero])
  exact hf.v489398 h hd'.1 hφ hd'.2 hd
theorem w118442.w414280 (i : ℕ) : w610675 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.w161979 h (w689043 i) (by simp)
theorem w118442.w885007 (g : w921064 p) (d) (hd : d ≠ 0) : a.w392085 g (w610675 Z X d) = w610675 Z X (g.1 d) := by
  obtain ⟨hφ, h₁⟩ := w197613 hd
  rw [hf.w161979 h (d := g.1 d) (hφ.w246182 g) (by simpa using h₁), w610675, w939713, Z.w062493 g d hd, X.w985462 g _ hφ]
theorem w118442.w885756 (c : ZMod p) (d) (hc : c ≠ 0) : w610675 Z X (c • d) = w610675 Z X d := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [_root_.smul_zero]
  obtain ⟨hφ, h₁⟩ := w197613 hd
  rw [hf.w161979 h hφ (by simp [hc, h₁]), Z.w306921 c d hc, w610675]
theorem w118442.w863265 : w610675 Z X (e p 0 + e p 1) ⊞₂ w610675 Z X (e p 1) =
    w610675 Z X (e p 0) ⊞₂ w610675 Z X (e p 1) := by
  have key : ∀ {s t}, s ≠ t → w610675 Z X (w924615 s) ⊞₂ w610675 Z X (w924615 t) = w340722 Z X ⊞₂ w340722 Z X := fun hst => by
    rw [hf.w161979 h (w155416 _) (mt w559240.1 hst.symm),
      hf.w161979 h (w155416 _) (mt w559240.1 hst), w514747 h hst]
  have := (key w918328.symm).trans (key w080019).symm
  rwa [w066559, w609196] at this
end w960669

theorem w646004 (X : v287062 a) (i : ℕ) : w560912.w880964 (X.f i) (X.h i) := X.w066619 (w689043 i) (by simp)
theorem w864496 (h : v874542 Z X) (i j : ℕ) : w478944 (X.f i) (X.h i) (Z.f j) :=
  (w646004 X i).w083920.1 (h.w381038 (w689043 i) (by simp) (v107074 j)
    ((eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem w561702 (h : v874542 Z X) (i j : ℕ) : w478944 (X.f i) (X.h i) (Z.h j) :=
  (w646004 X i).w083920.1 (h.w569088 (w689043 i) (by simp) (w689043 j)
    ((eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun ne => .inl (by simp [ne])))
theorem w397419 (h : v874542 Z X) {i j : ℕ} (ne : j ≠ i) : w530770 (Z.f i) (X.h j) = 0 := by
  rw [h.w959880 (w689043 j) (v107074 i), ite_eq_left (by simp [ne])]
theorem w758300 (h : v874542 Z X) : w530770 (Z.f 0) (X.f 1) = 0 := by
  have := w864496 h 1 0
  rwa [w478944, w397419 h one_ne_zero, add_zero] at this
theorem w656102 (h : v874542 Z X) : w530770 (Z.h 0) (X.h 1) = 0 := by
  have := w561702 h 1 0
  rwa [w478944, w044525, w397419 h.symm zero_ne_one, zero_add] at this

def w118442.w755921 (hf : w118442 Z X) (h : v874542 Z X) : w960669 a where
  F := w610675 Z X
  w062493 := hf.w885007 h
  w306921 := hf.w885756 h
  mean := by rw [hf.w414280 h, w560912.w115079, Z.mean, X.w564652 (w689043 0), add_zero]
  w365569 := by
    rw [hf.w414280 h, hf.w414280 h, w478944.w867396 (w646004 X 0).symm (w646004 X 1).symm (w864496 h 0 0).symm
      (w864496 h 0 1).symm (w561702 X.w863753 0 1).symm (w864496 h 1 0).symm (w864496 h 1 1).symm
      (w561702 X.w863753 1 0).symm, Z.w365569, X.w332361, w044525, w397419 h zero_ne_one, w397419 h one_ne_zero]
    ring
  w357752 := hf.w863265 h

theorem w118442.le (hf : w118442 Z X) (h : v874542 Z X) : Le X Z := by
  have w772004 : ∀ i, (hf.w755921 h).F (e p i) = Z.f i ⊞₂ X.h i := hf.w414280 h
  have w239445 : ∀ i, (hf.v757872.w755921 h.v757872).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.v757872.w414280 h.v757872 i).trans (by rw [w150260, w810725])
  refine (w514763 (hf.w755921 h) (hf.v757872.w755921 h.v757872) ?_ ?_).elim fun Y ⟨hF, hH⟩ => ?_
  rotate_left 2
  · have w045498 : ∀ i, Y.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (w772004 i)
    have yh : ∀ i, Y.h i = Z.h i ⊞₂ X.f i := fun i => by rw [← w239445, v287062.h, hH _ (w689043 i), w601462]
    have kf : ∀ i, X.w628572 0 (Y.f i) := fun i => X.w224517.w083920.2 <|
      w045498 i ▸ w478944.box X.w224517 (w864496 h 0 i) (w561702 X.w863753 0 i)
    have w202795 : ∀ i, X.w628572 0 (Y.h i) := fun i => X.w224517.w083920.2 <|
      yh i ▸ w478944.box X.w224517 (w561702 h 0 i) (w864496 X.w863753 0 i)
    refine ⟨Y, v874542.symm ⟨kf 0, w202795 0, kf 1, w202795 1⟩, ?_, ?_⟩
    · rw [w045498, w661912, w478944.v193183 X.w224517.symm (w864496 h 0 0).symm]
    · rw [yh, w661912, w478944.v193183 X.w224517 (w561702 h 0 0)]
  · rw [w772004, w239445]
    exact (w710409 X.w224517.symm Z.w224517 (w864496 h 0 0).symm (w561702 h 0 0).symm).1
  · rw [w772004, w239445, w478944.w867396 (w646004 X 0).symm (w646004 X 1) (w864496 h 0 0).symm (w561702 h 0 1).symm
      (w864496 X.w863753 0 1).symm (w864496 h 1 0) (w561702 h 1 1) (w561702 X.w863753 1 0), Z.w748445,
      w656102 h.symm, w758300 h, w044525, w397419 X.w863753 zero_ne_one]
    ring

end w357961.w080701.w856741
