module

public import P.M65106
public import P.M74226
import P.M59060
import P.M95458
import P.M65867
import P.M33384
import P.M65838

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K}
structure v287062 (a : w696799 (w921064 p) M) where
  F : v954643 p → M.F
  H : w042895 p → M.F
  w062493 : ∀ (g : w921064 p) d, d ≠ 0 → a.w392085 g (F d) = F (g.1 d)
  w985462 : ∀ (g : w921064 p) φ, w736061 p φ → a.w392085 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  w306921 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  w524043 : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).v463997 = 0
  w224517 : w560912.w880964 (F (e p 0)) (H (w864331 p 0))
  w365569 : w530770 (F (e p 0)) (F (e p 1)) = 0
  w748445 : w530770 (F (e p 0)) (H (w864331 p 1)) = 0
  w332361 : w530770 (H (w864331 p 0)) (H (w864331 p 1)) = 0
  w357752 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  w958428 : H (w864331 p 0 + w864331 p 1) ⊞₂ H (w864331 p 1) = H (w864331 p 0) ⊞₂ H (w864331 p 1)
structure w960669 (a : w696799 (w921064 p) M) where
  F : v954643 p → M.F
  w062493 : ∀ (g : w921064 p) d, d ≠ 0 → a.w392085 g (F d) = F (g.1 d)
  w306921 : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).v463997 = 0
  w365569 : w530770 (F (e p 0)) (F (e p 1)) = 0
  w357752 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
namespace v287062
abbrev f (X : v287062 a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : v287062 a) (i : ℕ) : M.F := X.H (w864331 p i)
abbrev w628572 (X : v287062 a) (i : ℕ) (z : M.F) : Prop := w560912.w746031 (X.f i) (X.h i) z
def Eqv (X Y : v287062 a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def v874542 (X Y : v287062 a) : Prop :=
  Y.w628572 0 (X.f 0) ∧ Y.w628572 0 (X.h 0) ∧ Y.w628572 0 (X.f 1) ∧ Y.w628572 0 (X.h 1)
def w803705 (X : v287062 a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (w924615 s) ⊞₂ X.H
    (w953457 s))
abbrev w087324 (X Y : v287062 a) : ℝ := w530770 (X.f 0) (Y.f 0)
def V (X : v287062 a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : v287062 a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : v287062 a}

section w618230
open w705737
variable {u v : v954643 p} {φ ψ : w042895 p}
private theorem w832759 (X : v287062 a) (g : w921064 p) (i : ℕ) : a.w392085 g (X.f i) = X.F (g.1 (e p i)) :=
  X.w062493 g _ (v107074 i)

private theorem w573548 (X : v287062 a) (g : w921064 p) (i : ℕ) : a.w392085 g (X.h i) = X.H (w246182 g (w864331 p
    i)) :=
  X.w985462 g _ (w689043 i)

private structure w492574 (a : w696799 (w921064 p) M) (g : w921064 p) (u v : v954643 p) (φ ψ : w042895 p) : Prop where
  f₀ : ∀ X : v287062 a, X.F u = a.w392085 g (X.f 0)
  f₁ : ∀ X : v287062 a, X.F v = a.w392085 g (X.f 1)
  h₀ : ∀ X : v287062 a, X.H φ = a.w392085 g (X.h 0)
  h₁ : ∀ X : v287062 a, X.H ψ = a.w392085 g (X.h 1)
private theorem w292467 (a : w696799 (w921064 p) M) (h : w196953 u v φ ψ) : ∃ g, w492574 a g u v φ ψ := by
  have h₁ := inv_ne_zero h.w229978
  have h₂ := inv_ne_zero h.w026792
  obtain ⟨g, w586492, g1, w606692, w457809⟩ := w196953.w155074 (u := u) (v := v) (φ := (φ u)⁻¹ • φ) (ψ := (ψ v)⁻¹ •
    ψ)
    ⟨h.w342715.smul h₁, h.w217880.smul h₂, by simp [h.w229978], by simp [h.w026792], by simp [h.eq₁], by simp
      [h.eq₂]⟩
    (by simp [h.w229978]) (by simp [h.w026792])
  exact ⟨g, ⟨fun X => by rw [w832759, w586492], fun X => by rw [w832759, g1],
    fun X => by rw [w573548, w606692, X.w524043 _ _ h₁], fun X => by rw [w573548, w457809, X.w524043 _ _ h₂]⟩⟩

private theorem w175292 (g : w921064 p) (x y : M.F) : w530770 (a.w392085 g x) (a.w392085 g y) = w530770 x y :=
  w314965 _ _ x y

private theorem w241594 (a : w696799 (w921064 p) M) (hu : u ≠ 0) : ∃ g, ∀ X : v287062 a, X.F u = a.w392085 g
    (X.f 0) := by
  obtain ⟨v, φ, ψ, fr⟩ := w574513 hu
  obtain ⟨g, hg⟩ := w292467 a fr
  exact ⟨g, hg.f₀⟩

private theorem w746293 (a : w696799 (w921064 p) M) (hφ : w736061 p φ) :
    ∃ g, ∀ X : v287062 a, X.H φ = a.w392085 g (X.h 0) := by
  obtain ⟨u, v, ψ, fr⟩ := w917310 hφ
  obtain ⟨g, hg⟩ := w292467 a fr
  exact ⟨g, hg.h₀⟩

private theorem w931311 (a : w696799 (w921064 p) M) (hφ : w736061 p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : v287062 a, X.F u = a.w392085 g (X.f 0) ∧ X.H φ = a.w392085 g (X.h 0) := by
  obtain ⟨v, ψ, fr⟩ := w232407 hφ h
  obtain ⟨g, hg⟩ := w292467 a fr
  exact ⟨g, fun X => ⟨hg.f₀ X, hg.h₀ X⟩⟩

end w618230
open w705737

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, hg⟩ := w241594 a hd
  rw [hg X, hg Y, h.1]

theorem Eqv.H (h : Eqv X Y) {φ} (hφ : w736061 p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, hg⟩ := w746293 a hφ
  rw [hg X, hg Y, h.2]

theorem w066619 (X : v287062 a) {d φ} (hφ : w736061 p φ) (h : φ d ≠ 0) : w560912.w880964 (X.F d) (X.H φ) := by
  obtain ⟨g, hg⟩ := w931311 a hφ h
  rw [(hg X).1, (hg X).2]
  exact (w253856 _ _).mpr X.w224517

theorem w292090 (X : v287062 a) {d} (hd : d ≠ 0) : (X.F d).v463997 = 0 := by
  obtain ⟨g, hg⟩ := w241594 a hd
  rw [hg X]
  exact (w028751 _ _ _).trans X.mean

theorem w564652 (X : v287062 a) {φ} (hφ : w736061 p φ) : (X.H φ).v463997 = 0 := by
  obtain ⟨g, hg⟩ := w746293 a hφ
  rw [hg X]
  exact (w028751 _ _ _).trans (by rw [X.w224517.v463997, X.mean, neg_zero])

theorem w211348 (X : v287062 a) {d} (hd : d ≠ 0) : w225675 (X.F d) = w225675 (X.f 0) := by
  obtain ⟨g, hg⟩ := w241594 a hd
  rw [hg X]
  exact w438667 _ _ _

theorem w944535 (X : v287062 a) {φ} (hφ : w736061 p φ) : w225675 (X.H φ) = w225675 (X.f 0) := by
  obtain ⟨g, hg⟩ := w746293 a hφ
  rw [hg X]
  exact (w438667 _ _ _).trans X.w224517.w362796

private theorem w849284 (j : ℕ) : w864331 p j (e p j) ≠ 0 := (w582228 (Nat.succ_ne_self j).symm).w229978

private theorem w637010 (X : v287062 a) (j : ℕ) : w560912.w880964 (X.f j) (X.h j) := X.w066619 (w689043 j)
    (w849284 j)

private theorem w957282 (X : v287062 a) {i j : ℕ} (h : i ≠ j) :
    w530770 (X.F (e p i)) (X.F (e p j)) = 0 ∧ w530770 (X.H (w864331 p i)) (X.H (w864331 p j)) = 0 := by
  obtain ⟨g, hg⟩ := w292467 a (w582228 (p := p) h)
  rw [hg.f₀ X, hg.f₁ X, hg.h₀ X, hg.h₁ X, w175292, w175292]
  exact ⟨X.w365569, X.w332361⟩

private theorem w339440 (X : v287062 a) : w530770 (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, hg⟩ := w292467 a (w582228 one_ne_zero)
  rw [f, h, hg.f₀ X, hg.h₁ X, w175292]
  exact X.w748445

theorem w863753 (X : v287062 a) : v874542 X X :=
  ⟨X.w224517.w472739, X.w224517.w190929,
    (X.w224517.w584887 _).2 (by rw [w044525, X.w365569, w339440, add_zero]),
    (X.w224517.w584887 _).2 (by rw [w044525, X.w748445, w044525, X.w332361, add_zero])⟩

private theorem v874542.w836964 (h : v874542 X Y) {u v φ ψ} (fr : w196953 u v φ ψ) :
    w560912.w746031 (Y.F u) (Y.H φ) (X.F u) ∧ w560912.w746031 (Y.F u) (Y.H φ) (X.H φ) ∧
      w560912.w746031 (Y.F u) (Y.H φ) (X.F v) ∧ w560912.w746031 (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, hg⟩ := w292467 a fr
  rw [hg.f₀ X, hg.f₀ Y, hg.h₀ X, hg.h₀ Y, hg.f₁ X, hg.h₁ X]
  exact ⟨(w391645 _ _).2 h.1, (w391645 _ _).2 h.2.1, (w391645 _ _).2 h.2.2.1, (w391645
    _ _).2 h.2.2.2⟩

theorem v874542.symm (h : v874542 X Y) : v874542 Y X := by
  have h' := h.w836964 (w582228 (p := p) (one_ne_zero (α := ℕ)))
  have k := w353390 X.w224517 Y.w224517 h.1 h.2.1
  have k' := w353390 X.w224517 (w637010 Y 1) h'.2.2.1 h'.2.2.2
  exact ⟨k.1, k.2, k'.1, k'.2⟩

theorem v874542.congr {X' Y'} (h : v874542 X Y) (hX : Eqv X X') (hY : Eqv Y Y') : v874542 X' Y' := by
  have f1 : X'.f 1 = X.f 1 := (hX.F (v107074 1)).symm
  have h1 : X'.h 1 = X.h 1 := (hX.H (w689043 1)).symm
  rw [v874542, w628572, w628572, w628572, w628572, ← hX.1, ← hX.2, ← hY.1, ← hY.2, f1, h1]
  exact h

theorem v874542.w381038 (h : v874542 X Y) {d φ v} (hφ : w736061 p φ) (hd : φ d ≠ 0) (w573381 : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : w560912.w746031 (Y.F d) (Y.H φ) (X.F v) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨ψ, fr⟩ := w172931 hφ hd w573381 hf
    exact (h.w836964 fr).2.2.1
  · obtain ⟨w, ψ, fr⟩ := w232407 hφ hd
    rw [X.w306921 c d (by rintro rfl; exact w573381 (zero_smul _ d))]
    exact (h.w836964 fr).1

theorem v874542.w569088 (h : v874542 X Y) {d φ ψ} (hφ : w736061 p φ) (hd : φ d ≠ 0) (hψ : w736061 p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : w560912.w746031 (Y.F d) (Y.H φ) (X.H ψ) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨v, fr⟩ := w562061 hφ hd hψ hf
    exact (h.w836964 fr).2.2.2
  · obtain ⟨w, ψ, fr⟩ := w232407 hφ hd
    rw [X.w524043 c φ (by rintro rfl; exact hψ.1 (zero_smul _ φ))]
    exact (h.w836964 fr).2.1

theorem w877036 (X : v287062 a) (ι : ℕ ↪ ℕ) (n) :
    w225675 (w169990 (fun i => X.f (ι i)) n) ^ 2 = w225675 (X.f 0) ^ 2 * n ∧
      w225675 (w169990 (fun i => X.h (ι i)) n) ^ 2 = w225675 (X.f 0) ^ 2 * n := by
  have hi : ∀ {i k : ℕ}, i < k → ι k ≠ ι i := fun h => ι.injective.ne h.ne'
  exact ⟨w781827 (x' := fun i => X.h (ι i)) (fun i => w637010 X _) (fun i => X.w211348 (v107074
    _))
      (fun i k hk => ⟨(w637010 X _).v477196 ((w863753 X).w381038 (w689043 _) (w849284 _) (v107074
        _)
        (.inl (w582228 (hi hk)).eq₁)), (w957282 X (hi hk)).1⟩) n,
    w781827 (x' := fun i => X.f (ι i)) (fun i => (w637010 X _).symm) (fun i => X.w944535
      (w689043 _))
      (fun i k hk => ⟨(w637010 X _).symm.v477196 ((w863753 X).w569088 (w689043 _) (w849284 _)
        (w689043 _) (.inl (w582228 (hi hk).symm).eq₁)).symm, (w957282 X (hi hk)).2⟩) n⟩

private theorem w851774 (X Y : v287062 a) : (w530770 (X.f 1) (Y.f 0) ≤ 0 ∧ w530770 (X.f 1) (Y.h 0) ≤ 0) ∧
    w530770 (X.h 1) (Y.f 0) ≤ 0 ∧ w530770 (X.h 1) (Y.h 0) ≤ 0 := by
  have mv := fun i : ℕ => w292467 a (w582228 (p := p) (j := w383107 i) (Nat.succ_ne_zero i).symm)
  have b := w877036 X w383107
  have go := fun (x : ℕ → M.F) ξ (hb : ∀ n : ℕ, w225675 (w169990 x n) ^ 2 = w225675 (X.f 0) ^ 2 * n)
    (he : ∀ i, w530770 (x i) ξ = w530770 (x 0) ξ) => w616788 (fun n => (hb n).le) (fun i => (he
      i).ge)
  refine ⟨⟨go (X.f ∘ w383107) _ (fun n => (b n).1) fun i => ?_, go (X.f ∘ w383107) _ (fun n => (b n).1) fun
    i => ?_⟩,
    go (X.h ∘ w383107) _ (fun n => (b n).2) fun i => ?_, go (X.h ∘ w383107) _ (fun n => (b n).2) fun i =>
      ?_⟩ <;>
    obtain ⟨g, hg⟩ := mv i
  exacts [(congrArg₂ w530770 (hg.f₁ X) (hg.f₀ Y)).trans (w175292 g _ _),
    (congrArg₂ w530770 (hg.f₁ X) (hg.h₀ Y)).trans (w175292 g _ _),
    (congrArg₂ w530770 (hg.h₁ X) (hg.f₀ Y)).trans (w175292 g _ _),
    (congrArg₂ w530770 (hg.h₁ X) (hg.h₀ Y)).trans (w175292 g _ _)]

private structure v193216 (X Y : v287062 a) (u v : v954643 p) (φ ψ : w042895 p) : Prop where
  w857780 : w530770 (X.F u) (Y.F u) = w087324 X Y
  w368684 : w530770 (X.F u) (Y.H φ) = -w087324 X Y
  HF : w530770 (X.H φ) (Y.F u) = -w087324 X Y
  HH : w530770 (X.H φ) (Y.H φ) = w087324 X Y
  w625594 : w530770 (X.F v) (Y.F u) = 0
  w986664 : w530770 (X.F v) (Y.H φ) = 0
  w036754 : w530770 (X.H ψ) (Y.F u) = 0
  w403392 : w530770 (X.H ψ) (Y.H φ) = 0
private theorem v874542.v513519 (h : v874542 X Y) {u v φ ψ} (fr : w196953 u v φ ψ) : v193216 X Y u v φ ψ := by
  obtain ⟨g, hg⟩ := w292467 a fr
  have w456038 := (X.w224517.w584887 _).1 h.symm.1
  have w475049 := (Y.w224517.w584887 _).1 h.1
  have w303567 := (Y.w224517.w584887 _).1 h.2.1
  have w824431 := (Y.w224517.w584887 _).1 h.2.2.1
  have w353047 := (Y.w224517.w584887 _).1 h.2.2.2
  have n := w851774 X Y
  rw [w044525 (Y.f 0), w044525 (Y.f 0)] at w456038
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hg.f₀ X, hg.f₀ Y, hg.f₁ X, hg.h₀ X, hg.h₀ Y, hg.h₁ X, w175292, w087324] <;> linarith

theorem v874542.w418773 (h : v874542 X Y) {d} (hd : d ≠ 0) : w530770 (X.F d) (Y.F d) = w087324 X Y := by
  obtain ⟨v, φ, ψ, fr⟩ := w574513 hd
  exact (h.v513519 fr).w857780

theorem v874542.w317515 (h : v874542 X Y) {φ} (hφ : w736061 p φ) : w530770 (X.H φ) (Y.H φ) = w087324 X Y := by
  obtain ⟨u, v, ψ, fr⟩ := w917310 hφ
  exact (h.v513519 fr).HH

theorem v874542.w959880 (h : v874542 X Y) {d φ} (hφ : w736061 p φ) (hd : d ≠ 0) :
    w530770 (X.F d) (Y.H φ) = if φ d = 0 then 0 else -w087324 X Y := by
  split_ifs with h0
  · obtain ⟨u, ψ, fr⟩ := w563071 hφ hd h0
    exact (h.v513519 fr).w986664
  · obtain ⟨v, ψ, fr⟩ := w232407 hφ h0
    exact (h.v513519 fr).w368684

theorem v874542.w414083 (h : v874542 X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    w530770 (X.F u) (Y.F v) = 0 := by
  obtain ⟨φ, ψ, fr, -⟩ := w989194 huv
  exact (h.v513519 fr.symm).w625594

theorem v874542.w318104 (h : v874542 X Y) {φ ψ} (hφ : w736061 p φ) (hψ : w736061 p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : w530770 (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨u, v, fr, -⟩ := w212411 hφ hψ huv
  exact (h.v513519 fr.symm).w403392

private theorem w939713 (g : w921064 p) (x y : M.F) : a.w392085 g (x ⊞₂ y) = a.w392085 g x ⊞₂ a.w392085 g y :=
  w127528 _ _ x y

private theorem w480018 (X : v287062 a) {u v : v954643 p} (h : LinearIndependent (ZMod p) ![u, v]) :
    X.F (u + v) ⊞₂ X.F v = X.F u ⊞₂ X.F v := by
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := w989194 h
  obtain ⟨g, rfl, rfl, -⟩ := fr.w155074 h₁ h₂
  rw [← map_add, ← X.w062493 g _ (by simpa [w924615] using w888454 ((1 : ZMod p) : OnePoint (ZMod
    p))), ← w832759, ← w832759,
    ← w939713, ← w939713, X.w357752]

private theorem w676760 (X : v287062 a) {φ ψ : w042895 p} (hφ : w736061 p φ) (hψ : w736061 p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : X.H (φ + ψ) ⊞₂ X.H ψ = X.H φ ⊞₂ X.H ψ := by
  obtain ⟨u, v, fr, h₁, h₂⟩ := w212411 hφ hψ h
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.w155074 h₁ h₂
  rw [← LinearMap.add_comp, ← X.w985462 g _ (by simpa [w953457, add_comm] using
    (w155416 ((-1 : ZMod p) : OnePoint           (ZMod p))).smul (neg_ne_zero.2 (one_ne_zero (α :=
      ZMod p)))),
    ← w573548, ← w573548, ← w939713, ← w939713, X.w958428]

theorem w463282 (X : v287062 a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' :=
  w593109 (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => w661912 _ _)
    (fun c u v hc => by simp only [X.w306921 c u hc]) (fun _ _ _ _ h => X.w480018 h) trivial trivial
      h hs

theorem w161784 (X : v287062 a) {u v u' v'} (hu : w736061 p u) (w573381 : w736061 p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' :=
  w593109 (P := w920708 p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => w661912 _ _)
    (fun c u v hc => by simp only [X.w524043 c u hc])
    (fun _ hu _ w573381 h => X.w676760 ⟨fun h0 => h.ne_zero 0 (by simpa using h0), hu⟩
      ⟨fun h0 => h.ne_zero 1 (by simpa using h0), w573381⟩ h) hu.2 w573381.2 h hs

private theorem w469615 (X : v287062 a) {u v φ ψ} (fr : w196953 u v φ ψ) :
    w560912.w880964 (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, w560912.w746031 (X.F u) (X.H φ) z → w560912.w746031 (X.F
      v) (X.H ψ) z →
      w560912.w746031 (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have k := (w863753 X).w836964 fr
  have o := X.w066619 fr.w342715 fr.w229978
  have o' := X.w066619 fr.w217880 fr.w026792
  rw [w661912 (X.F u), w661912 (X.H φ)]
  exact ⟨o.box o' k.2.2.1 k.2.2.2, fun z hz hz' => o.w271414 o' k.2.2.1 k.2.2.2 hz hz'⟩

theorem w816516 (X : v287062 a) : w560912.w880964 X.V X.V' :=
  (w469615 X (w582228 zero_ne_one)).1

theorem w901310 (X : v287062 a) {χ : w042895 p} (hχ : χ = 0 ∨ w736061 p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → w736061 p ψ → ψ v ≠ 0 → w560912.w911999 (X.F v) (X.H ψ) S) {v ψ} (w573381 : χ v =
      0)
    (hψ : w736061 p ψ) (h' : ψ v ≠ 0) : w530770 (w560912.v777704 S) (X.F v) = 0 ∧ w530770 (w560912.v777704 S) (X.H ψ) = 0 :=
      by
  obtain ⟨N, hN⟩ := w084357 hχ hψ h'
  have c : ∀ n ≥ N, w530770 (w560912.v777704 S) (X.F (e p n)) = w530770 (w560912.v777704 S) (X.F v) ∧
      w530770 (w560912.v777704 S) (X.H (w864331 p n)) = -w530770 (w560912.v777704 S) (X.F v) := by
    intro n hn
    obtain ⟨w307025, ψ', hψ', hv', hn'⟩ := hN n hn
    have w456038 := h _ _ w307025 hψ' hn'
    have w475049 := h _ _ w573381 hψ' hv'
    have w303567 := h _ _ w307025 (w689043 n) (w849284 n)
    unfold w560912.w911999 at w456038 w475049 w303567
    constructor <;> linarith
  let ι : ℕ ↪ ℕ := ⟨fun i => i + N, add_left_injective N⟩
  have b := w877036 X ι
  have l1 := w616788 (x := X.f ∘ ι) (ξ := w560912.v777704 S) (t := w530770 (w560912.v777704 S) (X.F v))
    (fun k => (b k).1.le) fun i => by rw [w044525 ((X.f ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).1.ge
  have w079641 := w616788 (x := X.h ∘ ι) (ξ := w560912.v777704 S) (t := -w530770 (w560912.v777704 S) (X.F v))
    (fun k => (b k).2.le) fun i => by rw [w044525 ((X.h ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).2.ge
  have k := h v ψ w573381 hψ h'
  unfold w560912.w911999 at k
  constructor <;> linarith

theorem w447189 (X : v287062 a) {s t} (h : s ≠ t) : w560912.w880964 (X.w803705 s) (X.w803705 t) := by
  have fr := w918843 h
  have k := (w863753 X).w836964 fr
  have o := (X.w066619 fr.w342715 fr.w229978).box (X.w066619 fr.w217880 fr.w026792).symm k.2.2.2 k.2.2.1
  rw [w661912 (X.H (w953457 s))] at o
  exact o.smul _

private theorem v874542.w133529 (h : v874542 X Y) {u v φ ψ} (fr : w196953 u v φ ψ) :
    w530770 (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * w087324 X Y ∧ w530770 (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2
      * w087324 X Y) := by
  have P : ∀ {x y z : M.F}, w560912.w880964 x y → w560912.w746031 y x z → w478944 x y z := fun o k => o.v477196 k.symm
  have w531197 := (X.w066619 fr.w217880 fr.w026792).symm
  have w448801 := (Y.w066619 fr.w217880 fr.w026792).symm
  have w088287 := (Y.w066619 fr.w342715 fr.w229978).symm
  have a1 := (w863753 X).w836964 fr.symm
  have a2 := h.symm.w836964 fr.symm
  have a3 := h.w836964 fr.symm
  have w560602 := (w863753 Y).w836964 fr.symm
  have w747348 := h.w836964 fr
  have w583709 := (w863753 Y).w836964 fr
  have t := h.v513519 fr
  have t' := h.v513519 fr.symm
  rw [w478944.w867396 w531197 w448801 (P w531197 a1.2.2.1) (P w531197 a2.2.2.1) (P w531197 a2.2.1) (P w448801 a3.2.2.1) (P w448801
    w560602.2.2.1)
      (P w448801 a3.2.1),
    w478944.w867396 w531197 w088287 (P w531197 a1.2.2.1) (P w531197 a2.1) (P w531197 a2.2.2.2) (P w088287 w747348.1) (P w088287 w583709.2.2.1)
      (P w088287 w747348.2.2.2)]
  constructor <;> linarith [t.w857780, t.w036754, t'.w986664, t'.HH, t'.w625594, t'.HF, t.w368684, t.w403392]

private theorem w505798 (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : v287062 a,
    X.V = X.F (w924615 s) ⊞₂ X.F (w924615 t) ∧ X.V' = X.H (w953457 t) ⊞₂ X.H (w953457 s) := by
  have i := (w582228 (p := p) zero_ne_one).v255836
  have i' := (w582228 (p := p) zero_ne_one).indep'
  induction s using OnePoint.rec with
  | infty => exact ⟨(0 : ZMod p), OnePoint.infty_ne_coe 0, fun X =>
      ⟨X.w463282 i ((w402519 0).trans (by rw [Set.pair_comm])),
        (X.w161784 (w689043 0) (w689043 1) i' (w109831 0)).trans (w661912 _ _)⟩⟩
  | coe c => exact ⟨OnePoint.infty, OnePoint.coe_ne_infty c, fun X =>
      ⟨X.w463282 i (w402519 c), X.w161784 (w689043 0) (w689043 1) i' (w109831 c)⟩⟩

theorem v874542.w320822 (h : v874542 X Y) (s t) [Decidable (s = t)] :
    w530770 (X.w803705 s) (Y.w803705 t) = if s = t then w087324 X Y / 2 else -w087324 X Y / 2 := by
  rw [w803705, w803705, w335579]
  split_ifs with hst
  · subst hst
    obtain ⟨t', ht', -⟩ := w505798 (a := a) s
    rw [(h.w133529 (w918843 ht')).1]
    push_cast
    ring
  · rw [(h.w133529 (w918843 hst)).2]
    push_cast
    ring

theorem v874542.w781298 (h : v874542 X Y) {s t} (hst : s ≠ t) :
    w560912.w746031 (Y.w803705 s) (Y.w803705 t) (X.w803705 s) ∧ w560912.w746031 (Y.w803705 s) (Y.w803705 t) (X.w803705 t) := by
  classical
  have o := Y.w447189 hst
  refine ⟨(o.w584887 _).2 ?_, (o.w584887 _).2 ?_⟩ <;> rw [h.w320822, h.w320822] <;>
    simp [hst, Ne.symm hst] <;> ring

theorem v874542.w341521 (h : v874542 X Y) (s) : w560912.w746031 Y.V Y.V' (X.w803705 s) ∧
    w560912.w746031 Y.V Y.V' (X.F (w924615 s)) ∧ w560912.w746031 Y.V Y.V' (X.H (w953457 s)) := by
  obtain ⟨t, hst, hV⟩ := w505798 (a := a) s
  have fr := w918843 hst
  have k := h.w836964 fr
  have k' := h.w836964 fr.symm
  obtain ⟨o, ok⟩ := w469615 Y fr
  rw [(hV Y).1, (hV Y).2]
  have w507001 := ok _ k.1 k'.2.2.1
  have w093005 := ok _ k.2.2.2 k'.2.1
  exact ⟨o.w426290 (o.w867545 w507001 w093005) _, w507001, w093005⟩

private theorem w281504 (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  have e := w224828 (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e, smul_smul]
  norm_num

theorem w354287 (X : v287062 a) (s) : X.w803705 s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (w924615 s) ∧
    X.w803705 s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (w953457 s) := by
  obtain ⟨t, hst, hV⟩ := w505798 (a := a) s
  have fr := w918843 hst
  have k := (w863753 X).w836964 fr
  have k' := (w863753 X).w836964 fr.symm
  have o := X.w066619 fr.w342715 fr.w229978
  have o' := (X.w066619 fr.w217880 fr.w026792).symm
  rw [(hV X).1, (hV X).2, w803705, ← w658576, ← w658576,
    w478944.w865593 o' (o'.v477196 k'.2.2.1.symm) (o'.v477196 k'.2.2.1.symm), w661912 (X.F _) (X.H _),
    w661912 (X.H (w953457 t)), w478944.w865593 o (o.v477196 k.2.2.2) (o.v477196 k.2.2.2), w281504,
    w281504]
  exact ⟨rfl, rfl⟩

theorem Eqv.w803705 (h : Eqv X Y) (s) : X.w803705 s = Y.w803705 s := by
  rw [v287062.w803705, v287062.w803705, h.F (w888454 s), h.H (w155416 s)]

private theorem w547964 (g : w921064 p) (t : ℝ≥0) (x : M.F) : a.w392085 g (t • x) = t • a.w392085 g x :=
  w919229 _ _ t x

private theorem w984730 (X : v287062 a) (m : ℕ) :
    a.w392085 (w825630 p 1 (m + 1)) (X.w803705 (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h (m + 1) ⊞₂ X.f 0) ∧
      a.w392085 (w825630 p 1 (m + 1)) (X.w803705 OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f (m + 1) ⊞₂ X.h 0) :=
        by
  have s0 : (w825630 p 1 (m + 1)).1 (e p 0) = e p 0 := by
    simp [w825630, w348493, e, Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have s1 : (w825630 p 1 (m + 1)).1 (e p 1) = e p (m + 1) := by simp [w825630, w348493, e]
  have t0 : w246182 (w825630 p 1 (m + 1)) (w864331 p 0) = w864331 p 0 := by
    ext v
    simp [w825630, w348493, w864331, Finsupp.single_apply, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have t1 : w246182 (w825630 p 1 (m + 1)) (w864331 p 1) = w864331 p (m + 1) := by
    ext v
    simp [w825630, w348493, w864331, Finsupp.single_apply, Equiv.swap_apply_eq_iff]
  have v0 : X.F (w924615 ((0 : ZMod p) : OnePoint (ZMod p))) = X.f 0 := by simp [w924615]
  have w085608 : X.H (w953457 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
    rw [show w953457 ((0 : ZMod p) : OnePoint (ZMod p)) = (-1 : ZMod p) • w864331 p 1 by simp [w953457]]
    exact X.w524043 _ _ (neg_ne_zero.mpr one_ne_zero)
  have w554971 : X.F (w924615 (OnePoint.infty : OnePoint (ZMod p))) = X.f 1 := rfl
  have w379032 : X.H (w953457 (OnePoint.infty : OnePoint (ZMod p))) = X.h 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [w803705, w547964, w939713, v0, w085608, w832759, w573548, s0, t1, w661912]
  · rw [w803705, w547964, w939713, w554971, w379032, w832759, w573548, s1, t0]

theorem w674700 (X : v287062 a) (n : ℕ) :
    Tendsto (w901257 fun l => a.w392085 (w825630 p 1 (l + n + 1)) (X.w803705 (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (w901257 fun l => a.w392085 (w825630 p 1 (l + n + 1)) (X.w803705 OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  let ι : ℕ ↪ ℕ := ⟨fun l => l + n + 1, fun i j h => by simpa using h⟩
  have w713276 : ∀ l, ι l ≠ 0 := fun l => Nat.succ_ne_zero _
  simp only [w984730]
  have b := w877036 X ι
  exact ⟨w916687 X.w224517 (fun i => X.w224517.v477196 ((w863753 X).w569088 (w689043 0)
    (w849284 0)
      (w689043 _) (.inl (w582228 (w713276 i)).eq₁))) (fun k => (b k).2) _,
    w916687 X.w224517.symm (fun i => X.w224517.symm.v477196 ((w863753 X).w381038 (w689043
      0)
      (w849284 0) (v107074 _) (.inl (w582228 (w713276 i).symm).eq₁)).symm) (fun k => (b k).1) _⟩

end v287062

end w357961.w080701
