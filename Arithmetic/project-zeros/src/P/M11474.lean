module

public import P.M56694
import P.M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w856741
open w903466 v767560 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}
  {X Y Z : v287062 a}

theorem w401483 (h : v874542 Z X) (s) :
    w478944 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') (Z.w803705 s) :=
  (X.w816516.w083920.1 (h.w341521 s).1).v391426 _

theorem w943334 (h : v874542 Z X) :
    w478944 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V) ∧
    w478944 ((1 / 2 : ℝ≥0) • X.V) ((1 / 2 : ℝ≥0) • X.V') ((1 / 2 : ℝ≥0) • Z.V') := by
  have k := fun s => (h.w341521 s).2
  have w806917 := X.w816516.w867545 (k ((0 : ZMod p) : OnePoint (ZMod p))).1 (k OnePoint.infty).1
  have w757921 := X.w816516.w867545 (k OnePoint.infty).2 (k ((0 : ZMod p) : OnePoint (ZMod p))).2
  simp only [w066559, w063900] at w806917 w757921
  exact ⟨((X.w816516.w083920.1 w806917).smul _).v391426 _,
    ((X.w816516.w083920.1 w757921).smul _).v391426 _⟩

def w340722 (Z X : v287062 a) : M.F := (1 / 2 : ℝ≥0) • Z.V ⊞₂ (1 / 2 : ℝ≥0) • X.V'

theorem w634530 (h : v874542 Z X) (s t) :
    Z.F (w924615 s) ⊞₂ X.H (w953457 t) = (Z.w803705 s ⊞₂ X.w803705 t) ⊞₂ w340722 Z X := by
  rw [← (Z.w354287 s).1, ← (X.w354287 t).2, w478944.w593003 (Z.w816516.smul _)
    (X.w816516.symm.smul _) (w401483 Z.w863753 s) (w401483 h.symm t) (w401483 h s).symm
    (w401483 X.w863753 t).symm (w943334 h).1.symm, w340722]

theorem w514747 (h : v874542 Z X) {s t} (hst : s ≠ t) :
    (Z.F (w924615 s) ⊞₂ X.H (w953457 t)) ⊞₂ (Z.F (w924615 t) ⊞₂ X.H (w953457 s)) =
      w340722 Z X ⊞₂ w340722 Z X := by
  have o : w340722 Z X ⊞₂ ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V) = 0 :=
    (w710409 (X.w816516.symm.smul _) (Z.w816516.smul _) (w943334 h).1.symm (w943334 h).2.symm).1
  have k : ∀ s t, w478944 (w340722 Z X) ((1 / 2 : ℝ≥0) • Z.V' ⊞₂ (1 / 2 : ℝ≥0) • X.V)
      (Z.w803705 s ⊞₂ X.w803705 t) := fun s t =>
    (w710409 (X.w816516.symm.smul _) (Z.w816516.smul _) (w943334 h).1.symm (w943334 h).2.symm).2 _
      (w478944.box (X.w816516.smul _) (w401483 h s) (w401483 X.w863753 t)).symm
      (w478944.box (Z.w816516.smul _) (w401483 Z.w863753 s) (w401483 h.symm t))
  rw [w634530 h, w634530 h, w478944.w593003 o o (k s t) (k t s) (k s t) (k t s) (w216329 o),
    (w710409 (X.w447189 hst.symm) (Z.w447189 hst) (w901073 h hst.symm) (w623530 h hst.symm)).1,
    w305512]

theorem w118442.w284285 (hf : w118442 Z X) (h : v874542 Z X) {s t u} (hst : s ≠ t) (w905690 : s ≠ u) :
    Z.F (w924615 s) ⊞₂ X.H (w953457 t) = Z.F (w924615 s) ⊞₂ X.H (w953457 u) := by
  rw [w634530 h, w634530 h, hf s t u hst w905690]

theorem w127982 {d : v954643 p} {φ φ' : w042895 p} (hφ : w736061 p φ) (hφ' : w736061 p φ')
    (hd : φ d = 1) (hd' : φ' d = 1) (ne : φ ≠ φ') :
    ∃ g : w921064 p, g.1 (e p 0) = d ∧ w246182 g (w864331 p 0) = φ ∧
      w246182 g (w864331 p 0 - w864331 p 1) = φ' := by
  obtain ⟨v, w573381⟩ := DFunLike.ne_iff.1 (sub_ne_zero.2 ne)
  obtain ⟨w, hw⟩ : ∃ w, φ w - φ' w = 1 := ⟨((φ - φ') v)⁻¹ • v, by
    rw [← LinearMap.sub_apply, map_smul, smul_eq_mul, inv_mul_cancel₀ w573381]⟩
  obtain ⟨g, hg⟩ := w921064.w911203 ![d, w - φ w • d] ![φ, φ - φ'] (fun i => by
      fin_cases i
      exacts [hφ, ⟨sub_ne_zero.2 ne, (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩])
    fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hd, hd']
      linear_combination hw
  refine ⟨g, (hg 0).1, (hg 0).2, ?_⟩
  simpa [LinearMap.sub_comp] using congrArg₂ (· - ·) (hg 0).2 (hg 1).2

theorem w118442.v489398 (hf : w118442 Z X) (h : v874542 Z X) {d : v954643 p} {φ φ' : w042895 p}
    (hφ : w736061 p φ) (hφ' : w736061 p φ') (hd : φ d ≠ 0) (hd' : φ' d ≠ 0) :
    Z.F d ⊞₂ X.H φ = Z.F d ⊞₂ X.H φ' := by
  rw [← X.w524043 _ φ (inv_ne_zero hd), ← X.w524043 _ φ' (inv_ne_zero hd')]
  by_cases hc : (φ d)⁻¹ • φ = (φ' d)⁻¹ • φ'
  · rw [hc]
  obtain ⟨g, h₀, h₁, h₂⟩ := w127982 (d := d) (hφ.smul (inv_ne_zero hd))
    (hφ'.smul (inv_ne_zero hd')) (by simp [hd]) (by simp [hd']) hc
  have key := hf.w284285 h w080019 (zero_ne_one' (p := p))
  have e₁ : X.H ((φ d)⁻¹ • φ) = a.w392085 g (X.H (w953457 OnePoint.infty)) :=
    (congrArg X.H h₁.symm).trans (X.w985462 g (w953457 OnePoint.infty) (w155416 _)).symm
  have e₂ : X.H ((φ' d)⁻¹ • φ') = a.w392085 g (X.H (w953457 ((1 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [X.w985462 g _ (w155416 _), w232867]; exact congrArg X.H h₂.symm
  rw [w066559] at key; rw [e₁, e₂, ← h₀, ← Z.w062493 g _ (v107074 0), ← w939713, ← w939713, key]

def w883037 (d : v954643 p) : w042895 p := Classical.epsilon fun φ => w736061 p φ ∧ φ d ≠ 0
theorem w197613 {d : v954643 p} (hd : d ≠ 0) : w736061 p (w883037 d) ∧ w883037 d d ≠ 0 := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hd
  exact Classical.epsilon_spec (p := fun φ : w042895 p => w736061 p φ ∧ φ d ≠ 0)
    ⟨w864331 p n, w689043 n, hn⟩

def w610675 (Z X : v287062 a) (d : v954643 p) : M.F := Z.F d ⊞₂ X.H (w883037 d)

section w960669
variable (hf : w118442 Z X) (h : v874542 Z X)
include hf h
theorem w118442.w161979 {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hd : φ d ≠ 0) :
    w610675 Z X d = Z.F d ⊞₂ X.H φ :=
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd (map_zero φ)
  hf.v489398 h (w197613 hd₀).1 hφ (w197613 hd₀).2 hd

theorem w118442.w414280 (i : ℕ) : w610675 Z X (e p i) = Z.f i ⊞₂ X.h i :=
  hf.w161979 h (w689043 i) (by simp)

theorem w118442.w885007 (g : w921064 p) (d) (hd : d ≠ 0) :
    a.w392085 g (w610675 Z X d) = w610675 Z X (g.1 d) := by
  obtain ⟨hφ, w366310⟩ := w197613 hd
  rw [w610675, w939713, Z.w062493 g d hd, X.w985462 g _ hφ]
  exact (hf.w161979 h (hφ.w246182 g) (by simpa using w366310)).symm

theorem w118442.w885756 (c : ZMod p) (d) (hc : c ≠ 0) : w610675 Z X (c • d) = w610675 Z X d := by
  by_cases hd : d = 0
  · rw [hd, _root_.smul_zero]
  obtain ⟨hφ, w366310⟩ := w197613 hd
  rw [hf.w161979 h hφ (by simp [w366310, hc]), Z.w306921 c d hc, w610675]

theorem w118442.w863265 : w610675 Z X (e p 0 + e p 1) ⊞₂ w610675 Z X (e p 1) =
    w610675 Z X (e p 0) ⊞₂ w610675 Z X (e p 1) := by
  have k : ∀ s t, s ≠ t → w610675 Z X (w924615 s) ⊞₂ w610675 Z X (w924615 t) = w340722 Z X ⊞₂ w340722 Z X :=
    fun s t hst => by
      rw [hf.w161979 h (w155416 t) (mt w559240.1 hst.symm),
        hf.w161979 h (w155416 s) (mt w559240.1 hst), w514747 h hst]
  rw [← w609196, ← w066559]
  exact (k _ _ w918328.symm).trans (k _ _ w080019).symm

end w960669

theorem w646004 (X : v287062 a) (i : ℕ) : w560912.w880964 (X.f i) (X.h i) :=
  X.w066619 (w689043 i) (by simp)

theorem w864496 (h : v874542 Z X) (i j : ℕ) : w478944 (X.f i) (X.h i) (Z.f j) := by
  refine (w646004 X i).w083920.1 (h.w381038 (w689043 i) (by simp) (v107074 j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [hij])]

theorem w561702 (h : v874542 Z X) (i j : ℕ) : w478944 (X.f i) (X.h i) (Z.h j) := by
  refine (w646004 X i).w083920.1 (h.w569088 (w689043 i) (by simp) (w689043 j) ?_)
  rcases eq_or_ne i j with rfl | hij
  exacts [.inr ⟨1, (_root_.one_smul _ _).symm⟩, .inl (by simp [Ne.symm hij])]

theorem w397419 (h : v874542 Z X) {i j : ℕ} (ne : j ≠ i) : w530770 (Z.f i) (X.h j) = 0 := by
  rw [h.w959880 (w689043 j) (v107074 i)]; simp [ne]

theorem w758300 (h : v874542 Z X) : w530770 (Z.f 0) (X.f 1) = 0 :=
  h.w414083 (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using congrArg (w864331 p 0) hst, by simpa using congrArg (w864331 p 1) hst⟩)

theorem w656102 (h : v874542 Z X) : w530770 (Z.h 0) (X.h 1) = 0 :=
  h.w318104 (w689043 0) (w689043 1) (LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa using LinearMap.congr_fun hst (e p 0),
      by simpa using LinearMap.congr_fun hst (e p 1)⟩)

def w118442.w755921 (hf : w118442 Z X) (h : v874542 Z X) : w960669 a where
  F := w610675 Z X
  w062493 := hf.w885007 h
  w306921 := hf.w885756 h
  mean := by rw [hf.w414280 h, w560912.w115079, Z.mean, X.w564652 (w689043 0), add_zero]
  w365569 := by
    rw [hf.w414280 h, hf.w414280 h, w478944.w867396 (w646004 X 0).symm (w646004 X 1).symm
      (w864496 h 0 0).symm (w864496 h 0 1).symm (w561702 X.w863753 0 1).symm (w864496 h 1 0).symm
      (w864496 h 1 1).symm (w561702 X.w863753 1 0).symm, Z.w365569, X.w332361, w044525,
      w397419 h zero_ne_one, w397419 h one_ne_zero]; ring
  w357752 := hf.w863265 h

theorem w118442.le (hf : w118442 Z X) (h : v874542 Z X) : Le X Z := by
  have hQ : ∀ i, (hf.w755921 h).F (e p i) = Z.f i ⊞₂ X.h i := hf.w414280 h
  have hQ' : ∀ i, (hf.v757872.w755921 h.v757872).F (e p i) = Z.h i ⊞₂ X.f i := fun i =>
    (hf.v757872.w414280 h.v757872 i).trans (by rw [w150260, w810725])
  have o : w560912.w880964 (Z.f 0 ⊞₂ X.h 0) (Z.h 0 ⊞₂ X.f 0) :=
    (w710409 (w646004 X 0).symm Z.w224517 (w864496 h 0 0).symm (w561702 h 0 0).symm).1
  obtain ⟨D, hF, hH⟩ := w514763 (hf.w755921 h) (hf.v757872.w755921 h.v757872)
    (by rw [hQ, hQ']; exact o)
    (by
      rw [hQ, hQ', w478944.w867396 (w646004 X 0).symm (w646004 X 1) (w864496 h 0 0).symm
        (w561702 h 0 1).symm (w864496 X.w863753 0 1).symm (w864496 h 1 0) (w561702 h 1 1)
        (w561702 X.w863753 1 0), Z.w748445, w656102 h.symm, w758300 h, w044525 (X.h 0),
        w397419 X.w863753 zero_ne_one]; simp)
  have hD : ∀ i, D.f i = Z.f i ⊞₂ X.h i := fun i => (hF _).trans (hQ i)
  have hD' : ∀ i, D.h i = Z.h i ⊞₂ X.f i := fun i => by
    show D.H (w864331 p i) = _; rw [hH _ (w689043 i), w601462, hQ']
  have k : ∀ z, w478944 (Z.f 0) (Z.h 0) z → w478944 (X.h 0) (X.f 0) z → D.w628572 0 z := fun z hz hx => by
    show w560912.w746031 (D.f 0) (D.h 0) z; rw [hD, hD']
    exact o.w083920.2
      ((w710409 (w646004 X 0).symm Z.w224517 (w864496 h 0 0).symm (w561702 h 0 0).symm).2 _ hx hz)
  refine ⟨D, ⟨k _ (w864496 h.symm 0 0) (w864496 X.w863753 0 0).symm,
    k _ (w561702 h.symm 0 0) (w561702 X.w863753 0 0).symm, k _ (w864496 h.symm 0 1)
    (w864496 X.w863753 0 1).symm, k _ (w561702 h.symm 0 1) (w561702 X.w863753 0 1).symm⟩, ?_, ?_⟩
  · rw [hD, w661912 (X.f 0), w478944.v193183 (w646004 X 0).symm (w864496 h 0 0).symm]
  · rw [hD', w661912 (X.h 0), w478944.v193183 (w646004 X 0) (w561702 h 0 0)]

end w357961.w080701.w856741
