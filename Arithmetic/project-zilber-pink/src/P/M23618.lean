module

public import P.M07125
public import P.M33384

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w830403
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K}

section Action
variable {Γ : Type} [Group Γ] (a : w696799 Γ M) (g : Γ)
theorem w159402 : Isometry (a.w392085 g) := w673103 _ _
theorem w909138 (x y : M.F) : w530770 (a.w392085 g x) (a.w392085 g y) = w530770 x y := w314965 _ _ x y
theorem w750800 (x : M.F) : w225675 (a.w392085 g x) = w225675 x := w438667 _ _ x
theorem w223838 (x y : M.F) : a.w392085 g (x ⊞₂ y) = a.w392085 g x ⊞₂ a.w392085 g y := w127528 _ _ x y
theorem w744018 (t : ℝ≥0) (x : M.F) : a.w392085 g (t • x) = t • a.w392085 g x := w919229 _ _ t x
theorem w289779 (x : M.F) : (a.w392085 g x).v463997 = x.v463997 := w028751 _ _ x
theorem w471909 {x y z : M.F} (h : w560912.w746031 x y z) :
    w560912.w746031 (a.w392085 g x) (a.w392085 g y) (a.w392085 g z) := (w391645 _ _).2 h

end Action

theorem w631220 {v : v954643 p} {ψ : w042895 p} (hψ : w736061 p ψ) (h : ψ v = 1) :
    ∃ g : w921064 p, g.1 (e p 0) = v ∧ w246182 g (w864331 p 0) = ψ := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![v] ![ψ] (Fin.forall_fin_one.2 hψ) (by simp [h])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 0).2⟩
theorem w261796 {v : v954643 p} (w573381 : v ≠ 0) : ∃ ψ : w042895 p, w736061 p ψ ∧ ψ v = 1 := by
  obtain ⟨φ, hφ, h⟩ := w871280 ![v] (linearIndependent_unique_iff.2 (by simpa))
  exact ⟨φ 0, hφ 0, by simpa using h 0 0⟩
theorem w484661 {v : v954643 p} (w573381 : v ≠ 0) : ∃ g : w921064 p, g.1 (e p 0) = v := by
  obtain ⟨ψ, hψ, h⟩ := w261796 w573381
  exact (w631220 hψ h).imp fun _ => And.left
theorem w149267 {u v : v954643 p} {φ ψ : w042895 p} (hφ : w736061 p φ) (hψ : w736061 p ψ)
    (h₁ : φ u = 1) (h₂ : φ v = 0) (h₃ : ψ u = 0) (h₄ : ψ v = 1) :
    ∃ g : w921064 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ w246182 g (w864331 p 1) = ψ := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨hφ, hψ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1, by simpa using (hg 1).2⟩
theorem w414685 {j v : v954643 p} {ψ : w042895 p} (hj : j ≠ 0) (hψ : w736061 p ψ) (h0 : ψ j = 0)
    (h : ψ v = 1) :
    ∃ g : w921064 p, g.1 (e p 0) = j ∧ g.1 (e p 1) = v ∧ w246182 g (w864331 p 1) = ψ := by
  have hind : LinearIndependent (ZMod p) ![j, v] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    obtain rfl : t = 0 := by simpa [h0, h] using congrArg ψ hst
    exact ⟨by simpa [hj] using hst, rfl⟩
  obtain ⟨φ, hφ, hd⟩ := w871280 ![j, v] hind
  exact w149267 (hφ 0) hψ (by simpa using hd 0 0) (by simpa using hd 0 1) h0 h
theorem w761074 {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ∃ g : w921064 p, g.1 (e p 0) = w924615 s ∧ g.1 (e p 1) = w924615 t := by
  have z : ∀ r, w953457 r (w924615 (p := p) r) = 0 := fun r => w559240.2 rfl
  have hs : w953457 t (w924615 (p := p) s) ≠ 0 := fun h' => h (w559240.1 h').symm
  have ht : w953457 s (w924615 (p := p) t) ≠ 0 := fun h' => h (w559240.1 h')
  exact (w149267 (u := w924615 s) (v := w924615 t)
    ((w155416 t).smul (inv_ne_zero hs)) ((w155416 s).smul (inv_ne_zero ht))
    (by simp [hs]) (by simp [z]) (by simp [z]) (by simp [ht])).imp fun _ h => ⟨h.1, h.2.1⟩
theorem w577917 (ι : ℕ ↪ ℕ) {v : v954643 p} (w573381 : v ≠ 0) : w166090 ι v ≠ 0 :=
  (map_ne_zero_iff _ (w581928 ι)).2 w573381
theorem w889685 {v : v954643 p} {ψ : w042895 p} (h : ψ v ≠ 0) : v ≠ 0 :=
  ne_of_apply_ne ψ (by rwa [map_zero])
theorem w801631 : 0 ∉ Set.range w383107 := fun ⟨n, hn⟩ => by simp at hn
@[simp] theorem w951464 (i j n : ℕ) : (w825630 p i j).1 (e p n) = e p (Equiv.swap i j n) :=
  w525421 _ _ n
@[simp] theorem w850224 (i j n : ℕ) :
    w246182 (w825630 p i j) (w864331 p n) = w864331 p (Equiv.swap i j n) := w659192 _ _ n

variable {a : w696799 (w921064 p) M} (G : v287062 a)
theorem w607414 (g : w921064 p) {v} (w573381 : v ≠ 0) :
    a.w392085 (w121142 p w383107 g) (G.F (w166090 w383107 v)) = G.F (w166090 w383107 (g.1 v)) := by
  rw [G.w062493 _ _ (w577917 w383107 w573381), w364255]
theorem w827592 (g : w921064 p) {ψ} (hψ : w736061 p ψ) :
    a.w392085 (w121142 p w383107 g) (G.H (w946462 w383107 ψ)) = G.H (w946462 w383107 (w246182 g ψ)) :=
  (G.w985462 _ _ (hψ.w946462 w383107)).trans (congrArg G.H (w111311 w383107 g ψ))
theorem w567197 (g : w921064 p) (i : ℕ) :
    a.w392085 (w121142 p w383107 g) (G.f (i + 1)) = G.F (w166090 w383107 (g.1 (e p i))) := by
  simpa only [w331788, w758855] using w607414 G g (v107074 (p := p) i)
theorem w884327 (g : w921064 p) (i : ℕ) :
    a.w392085 (w121142 p w383107 g) (G.h (i + 1)) = G.H (w946462 w383107 (w246182 g (w864331 p i))) := by
  simpa only [w404810, w758855] using w827592 G g (w689043 (p := p) i)
theorem w746815 (g : w921064 p) : a.w392085 (w121142 p w383107 g) (G.f 0) = G.f 0 :=
  (G.w062493 _ _ (v107074 0)).trans (congrArg G.F (w829897 w383107 g w801631))
theorem w898615 (g : w921064 p) : a.w392085 (w121142 p w383107 g) (G.h 0) = G.h 0 :=
  (G.w985462 _ _ (w689043 0)).trans (congrArg G.H (w771067 w383107 g w801631))
theorem w646004 (i : ℕ) : w560912.w880964 (G.f i) (G.h i) := G.w066619 (w689043 i) (by simp)
theorem w793727 {v : v954643 p} {ψ : w042895 p} (hψ : w736061 p ψ) (h : ψ v ≠ 0) :
    w560912.w880964 (G.F (w166090 w383107 v)) (G.H (w946462 w383107 ψ)) := G.w066619 (hψ.w946462 w383107) (by rwa [w442896])
theorem w436029 {v : v954643 p} {ψ : w042895 p} (h : ψ v ≠ 0) :
    G.F (w166090 w383107 ((ψ v)⁻¹ • v)) = G.F (w166090 w383107 v) := by
  rw [map_smul, G.w306921 _ _ (inv_ne_zero h)]
theorem w138009 {i j : ℕ} (h : i ≠ j) : G.w628572 i (G.f j) :=
  G.w863753.w381038 (w689043 i) (by simp) (v107074 j) (.inl (by simp [h]))
theorem _root_.w357961.w080701.v287062.v874542.w320653 {X : v287062 a} (hc : X.v874542 G)
    {i j : ℕ} (h : j ≠ i) : G.w628572 i (X.h j) :=
  hc.w569088 (w689043 i) (by simp) (w689043 j) (.inl (by simp [h]))
theorem w652843 (ι : ℕ ↪ ℕ) {ξ : M.F} {t : ℝ} (hk : ∀ i, G.w628572 (ι i) ξ)
    (ht : ∀ i, w530770 ξ (G.h (ι i)) = t) : t = 0 := by
  have up : t ≤ 0 := w616788 (fun n => (G.w877036 ι n).2.le) fun i => by
    rw [w044525, ht]
  have down : -t ≤ 0 := w616788 (fun n => (G.w877036 ι n).1.le) fun i => by
    linarith [(w646004 G (ι i)).w860340 (hk i), ht i, w044525 ξ (G.f (ι i))]
  linarith

end w357961.w080701.w830403
