module

public import P.M60385

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
namespace w765227

def w482381 (u w : v954643 p) (s : OnePoint (ZMod p)) : v954643 p := s.elim w fun t => u + t • w
theorem w473370 (v : v954643 p) : w101917 v = w482381 (e p 0) (w166090 w383107 v) := funext fun s => by cases s <;> rfl
theorem w643922 : w924615 = w482381 (e p 0) (e p 1) := funext fun s => by cases s <;> rfl
theorem w027984 : w101917 (e p 0) = w924615 := by rw [w473370, w643922, w331788, w758855]
theorem w066559 : w924615 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [w924615]
theorem w482129 (g : w921064 p) (u w : v954643 p) (s) : g.1 (w482381 u w s) = w482381 (g.1 u) (g.1 w) s := by
  cases s <;> simp [w482381]
theorem w176859 (v : v954643 p) : w864331 p 0 (w166090 w383107 v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v 0 (by simp)
theorem w883458 {v : v954643 p} (w573381 : v ≠ 0) (s) : w101917 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => w573381 (w581928 w383107 (h.trans (map_zero _).symm))
  | coe s => exact fun h => by simpa [w101917, w176859] using congrArg (w864331 p 0) h
theorem w821294 {u : v954643 p} {i : ℕ} (h : w864331 p i u = 1) : ∃ g : w921064 p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![u] ![w864331 p i] (by simp [w689043]) (by simp [h])
  exact ⟨g, (hg 0).1⟩
theorem w615419 (s : OnePoint (ZMod p)) : ∃ g : w921064 p, g.1 (e p 0) = w924615 s := by
  cases s with
  | infty => exact w821294 (i := 1) (by simp [w924615])
  | coe s => exact w821294 (i := 0) (by simp [w924615])
theorem w262197 {u w : v954643 p} {i k : ℕ} (h₁ : w864331 p i u = 1) (h₂ : w864331 p i w = 0) (h₃ : w864331 p k u = 0)
    (h₄ : w864331 p k w = 1) : ∃ g : w921064 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![u, w] ![w864331 p i, w864331 p k] (by simp [w689043])
    (by simp [h₁, h₂, h₃, h₄])
  exact ⟨g, (hg 0).1, (hg 1).1⟩
theorem w565047 (g : w921064 p) (v : v954643 p) (s) : (w121142 p w383107 g).1 (w101917 v s) = w101917 (g.1 v) s := by
  rw [w473370, w473370, w482129, w364255, w829897 w383107 g (by simp)]

theorem w526018 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp⟩
  | coe s => exact ⟨OnePoint.infty, (s + 1 : ZMod p), by simp⟩
theorem w786169 {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) :=
  ⟨.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), by simp [OnePoint.smul_infty_eq_ite],
    fun s => by simp [OnePoint.smul_some_eq_ite]⟩
theorem w686975 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) :=
  ⟨.mkOfDetNeZero !![0, 1; 1, 0] (by simp), by simp [OnePoint.smul_infty_eq_ite],
    by simp [OnePoint.smul_some_eq_ite], fun s hs => by simp [OnePoint.smul_some_eq_ite, hs]⟩
theorem w484661 (s : OnePoint (ZMod p)) : ∃ (g : w921064 p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : v287062 a) c, a.w392085 g (Y.F (w924615 c)) = Y.F (w924615 (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := w526018 ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := w526018 s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := w921064.w042195 h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, (hπ _).symm.trans hs, fun Y c => ?_⟩
  obtain ⟨⟨r, hr, eq⟩, -⟩ := hg c
  rw [Y.w062493 g _ (w888454 c), eq, Y.w306921 r _ hr, hπ]

variable (X : v287062 a)
theorem w168468 (g : w921064 p) : a.w392085 (w121142 p w383107 g) (X.f 0) = X.f 0 := by
  rw [f, X.w062493 _ _ (v107074 0), w829897 w383107 g (by simp)]
theorem w399272 (g : w921064 p) : a.w392085 (w121142 p w383107 g) (X.h 0) = X.h 0 :=
  (X.w985462 _ _ (w689043 0)).trans (congrArg X.H (w771067 w383107 g (by simp)))
theorem w463884 (i k n : ℕ) : a.w392085 (w825630 p i k) (X.f n) = X.f (Equiv.swap i k n) := by
  rw [f, X.w062493 _ _ (v107074 n), w825630, w525421]
theorem w556330 (i k n : ℕ) : a.w392085 (w825630 p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.w985462 _ _ (w689043 n)).trans (congrArg X.H (w659192 _ _ n))
theorem w942491 {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : v954643 p) (s) :
    X.F (w101917 (r • v) s) = X.F (w101917 v (γ • s)) := by
  cases s with
  | infty => simp only [h₁, w101917, _root_.map_smul, X.w306921 r _ hr]
  | coe s => simp only [h₂, w101917, _root_.map_smul, _root_.smul_smul, mul_comm]
theorem w086457 {γ : GL (Fin 2) (ZMod p)} (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.w392085 (w825630 p 0 1) (X.v757872.w803705 s) = X.w803705 (γ • s) := by
  have form := w883922 (w888454 s)
  have vec := w420937 (w155416 s)
  rw [w803705, w803705, w844366, w773050 X (w155416 s), w696799.w392085, w919229, w127528, w661912]
  change _ • (a.w392085 _ _ ⊞₂ a.w392085 _ _) = _
  rw [X.w062493 _ _ vec, X.w985462 _ _ form]
  have he (n) : (w825630 p 0 1).1 (e p n) = e p (Equiv.swap 0 1 n) := w525421 _ _ n
  have hs (n) : w864331 p n ∘ₗ (w825630 p 0 1).1.symm.toLinearMap = w864331 p (Equiv.swap 0 1 n) := w659192 _ _ n
  cases s with
  | infty => simp [h₁, w924615, w953457, he, hs]
  | coe s =>
    have ne : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by simpa using congrArg (w864331 p 1) h
    have vec : w603502 (w953457 (s : OnePoint (ZMod p))) = s • e p 0 + (-1 : ZMod p) • e p 1 := by
      rw [← w404512 ne, w310011, w806892, w806892, w836425, w836425, neg_one_smul,
        ← sub_eq_add_neg]
      rfl
    have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    rw [h₂, vec, ← X.w306921 (-1) (w924615 _) neg, ← X.w524043 (-1) (w953457 _) neg]
    simp [w924615, w953457, he, hs, w310011, w806892, LinearMap.add_comp, LinearMap.smul_comp, add_comm,
      sub_eq_add_neg]

theorem w465020 (i : ℕ) : X.w628572 0 (X.f i) := by
  refine X.w863753.w381038 (w689043 0) (by simp) (v107074 i) ?_
  rcases eq_or_ne 0 i with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem w132681 (i : ℕ) : X.w628572 0 (X.h i) := by
  refine X.w863753.w569088 (w689043 0) (by simp) (w689043 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inr ⟨1, (_root_.one_smul _ _).symm⟩
  · exact .inl (by simp [hi])
theorem w895378 (i : ℕ) : w478944 (X.f 0) (X.h 0) (X.f i) := (X.w224517.w584887 _).1 (w465020 X i)
theorem w079743 (i : ℕ) : w478944 (X.f 0) (X.h 0) (X.h i) := (X.w224517.w584887 _).1 (w132681 X i)
theorem w159319 : X.w628572 0 X.V := (X.w224517.w584887 _).2 (w478944.box X.w224517 (w895378 X 0) (w895378 X 1))
theorem w092353 : X.w628572 0 X.V' := (X.w224517.w584887 _).2 (w478944.box X.w224517 (w079743 X 0) (w079743 X 1))
theorem w804822 (s) : w560912.w746031 X.V X.V' (X.F (w924615 s)) := (X.w863753.w341521 s).2.1
theorem w890224 : w478944 X.V X.V' (X.f 0) := by
  have := w804822 X (0 : ZMod p)
  rw [w066559] at this
  exact (X.w816516.w584887 _).1 this
theorem w694179 : w478944 X.V X.V' (X.h 0) := (X.w816516.w584887 _).1 (X.w863753.w341521 OnePoint.infty).2.2
theorem w333780 : X.f 1 = X.h 0 ⊞₂ X.V := by
  rw [w661912, V, w661912 (X.f 0), w478944.v193183 X.w224517 (w895378 X 1)]
theorem w524546 : X.h 1 = X.f 0 ⊞₂ X.V' := by
  rw [w661912, V', w661912 (X.h 0), w478944.v193183 ((w661912 _ _).trans X.w224517) (w079743 X 1).symm]
theorem w654446 (s) : w530770 X.V (X.w803705 s) = 0 := by
  have par (s) : w478944 X.V X.V' (X.w803705 s) := (X.w816516.w584887 _).1 (X.w863753.w341521 s).1
  have pair {s t} (h : s ≠ t) : w530770 X.V (X.w803705 s) + w530770 X.V (X.w803705 t) = 0 := by
    rw [← w478944.w772878 X.w816516 (par s) (par t), show X.w803705 s ⊞₂ X.w803705 t = 0 from X.w447189 h, w087532]
  obtain ⟨t, u, h₁, h₂, h₃⟩ := w526018 s
  linarith [pair h₁, pair h₂, pair h₃]
theorem w277598 (s) : w530770 (X.F (w924615 s)) X.V = w225675 (X.f 0) ^ 2 := by
  have par : w478944 X.V X.V' (X.w803705 s) := (X.w816516.w584887 _).1 (X.w863753.w341521 s).1
  have w096347 : w225675 X.V ^ 2 = 2 * w225675 (X.f 0) ^ 2 := by
    rw [V, w909958, X.w365569, X.w211348 (v107074 1)]; ring
  rw [← (X.w354287 s).1, w044525, w478944.w772878 X.w816516 par ((w216329 X.w816516).smul _), w654446,
    w659468, w206583, w096347]
  push_cast; ring
theorem w943500 (s) : w530770 (X.F (w924615 s)) (X.f 2) = 0 := by
  obtain ⟨g, h₀, h₁⟩ : ∃ g : w921064 p, g.1 (e p 0) = w924615 s ∧ g.1 (e p 1) = e p 2 := by
    cases s with
    | infty => exact w262197 (i := 1) (k := 2) (by simp [w924615]) (by simp) (by simp [w924615]) (by simp)
    | coe s => exact w262197 (i := 0) (k := 2) (by simp [w924615]) (by simp) (by simp [w924615]) (by simp)
  rw [f, ← h₀, ← h₁, ← X.w062493 _ _ (v107074 0), ← X.w062493 _ _ (v107074 1), w696799.w392085, w696799.w392085, w314965, X.w365569]
theorem w238582 (s) : w530770 (X.F (w924615 s)) (X.h 2) = 0 := by
  classical
  rw [h, X.w863753.w959880 (w689043 2) (w888454 s), ite_eq_left (by cases s <;> simp [w924615])]

end w765227
end w357961.w080701
