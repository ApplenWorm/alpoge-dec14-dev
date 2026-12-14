module
public import P.M08807
public import P.M85003
import P.M75643
import P.M57807

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100
open w357961 w357961.w904492 w357961.w080701 w903466

section w897473

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

abbrev w206950 (f : (ZMod p)[X]) : (w702044 p)[X] := f.map (algebraMap (ZMod p) (w702044 p))

def v482624 (f g : (ZMod p)[X]) (s : OnePoint (w702044 p)) : OnePoint (w702044 p) := w689577 (w206950 f) (w206950 g) s

def w644355 (f g : (ZMod p)[X]) (s : OnePoint (w702044 p)) : ℕ :=
  w698702 s (w555703 f g) (w465446 (v482624 f g s) (w206950 f) (w206950 g))

namespace w944760

theorem w706904 {K : Type} [Field K] (σ : K ≃+* K) (n : ℕ) :
    ∃ τ : K →+* K, ⇑τ = (⇑σ)^[n] := by
  induction n with
  | zero => exact ⟨RingHom.id K, rfl⟩
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨σ.toRingHom.comp τ, by rw [Function.iterate_succ', ← hτ]; rfl⟩

theorem w114763 (τ : w702044 p →+* w702044 p) (f : (ZMod p)[X]) : (w206950 f).map τ = w206950 f := by
  simp only [w206950, Polynomial.map_map]
  congr 1
  exact RingHom.ext_zmod _ _

theorem w177929 {f g : (ZMod p)[X]} (hfg : IsCoprime f g) : IsCoprime (w206950 f) (w206950 g) :=
  hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (w702044 p)))

theorem w648263 (f g : (ZMod p)[X]) : w555703 (w206950 f) (w206950 g) = w555703 f g :=
  w598954.w489955 _ f g

variable (Λ : w143928 (w702044 p)) (f g : (ZMod p)[X])

theorem w732254 (n : ℕ) (s : OnePoint (w702044 p)) :
    Λ.v485831 n (v482624 f g s) = w689577 (w206950 f) (w206950 g) (Λ.v485831 n s) := by
  obtain ⟨τ, hτ⟩ := w706904 Λ.φ.symm n
  have h := w598954.w564068 τ (w206950 f) (w206950 g) s
  rw [w114763, w114763] at h
  show OnePoint.map _ (w689577 (w206950 f) (w206950 g) s) = _
  rw [w143928.v485831, ← hτ, h]

theorem w282807 (n : ℕ) (s : OnePoint (w702044 p)) : w644355 f g (Λ.v485831 n s) = w644355 f g s := by
  obtain ⟨τ, hτ⟩ := w706904 Λ.φ.symm n
  have h := w598954.w165818 τ (v482624 f g s) (w206950 f) (w206950 g)
  rw [w114763, w114763] at h
  have hr := w732254 Λ f g n s
  unfold w644355
  change w698702 (Λ.v485831 n s) (w555703 f g) (w465446 (w689577 (w206950 f) (w206950 g) (Λ.v485831 n s)) (w206950 f) (w206950 g)) = _
  rw [← hr]
  rw [w143928.v485831, ← hτ, h, w598954.w165177]

theorem w613748 (t : OnePoint (w702044 p)) :
    w698702 t (w555703 (w206950 f) (w206950 g)) (w465446 (w689577 (w206950 f) (w206950 g) t) (w206950 f) (w206950 g)) =
      w644355 f g t := by
  rw [w648263]
  rfl

theorem w739436 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) {𝔟 : w657597 M} (w028456 : 𝔟.w015542) (n : ℕ)
    (s : OnePoint (w702044 p)) :
    (w374343 (w206950 f) (w206950 g) (w555703 (w206950 f) (w206950 g)) 𝔟).at Λ n s = 𝔟.at Λ n (v482624 f g s) := by
  have w472162 : 1 ≤ w555703 (w206950 f) (w206950 g) := by rw [w648263]; exact hδ
  unfold w657597.at
  rw [w156196 (w177929 hfg) w472162 w028456, w732254]

theorem w781512 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) {x : OnePoint (w702044 p) → M.Sub Unit} {n : ℕ}
    {𝔟 : w657597 M} {ε : ℝ} (h : w904492.w623087 Λ x n 𝔟 ε) :
    w904492.w623087 Λ (fun s => x (v482624 f g s)) n (w374343 (w206950 f) (w206950 g) (w555703 (w206950 f) (w206950 g)) 𝔟) ε := by
  have w472162 : 1 ≤ w555703 (w206950 f) (w206950 g) := by rw [w648263]; exact hδ
  refine ⟨w265737 (w177929 hfg) w472162 h.1, fun s => ?_⟩
  rw [w739436 Λ f g hfg hδ h.1]
  exact h.2 (v482624 f g s)

end w944760

variable (f g : (ZMod p)[X])

theorem w496970 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) (x : w775528 (w143928.v254319 (w702044 p) p) M) :
    w738137 (w143928.v254319 (w702044 p) p) fun s => x.1 (v482624 f g s) := by
  intro ε hε
  obtain ⟨n, 𝔟, h⟩ := x.2 ε hε
  exact ⟨n, _, w944760.w781512 _ f g hfg hδ h⟩

def w060953 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) (x : w775528 (w143928.v254319 (w702044 p) p) M) :
    w775528 (w143928.v254319 (w702044 p) p) M :=
  ⟨_, w496970 f g hfg hδ x⟩

theorem w256188 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) :
    Monotone (w060953 (M := M) f g hfg hδ) :=
  fun _ _ h s => h (v482624 f g s)

theorem w975543 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) (x : w775528 (w143928.v254319 (w702044 p) p) M) :
    val (w060953 f g hfg hδ x) = val x := by
  rw [← w775528.w415611 OnePoint.infty (w060953 f g hfg hδ x), ← w775528.w415611 (v482624 f g OnePoint.infty) x]
  rfl

theorem w978365 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) :
    w060953 (M := M) f g hfg hδ ⊤ = ⊤ :=
  w775528.ext fun s => (w775528.w040380 (v482624 f g s)).trans (w775528.w040380 s).symm

theorem w648671 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) (x : w775528 (w143928.v254319 (w702044 p) p) M) :
    (w060953 f g hfg hδ x).v201174 ≤ (w555703 f g : ℝ≥0∞) * x.v201174 := by
  have w472162 : 1 ≤ w555703 (w206950 f) (w206950 g) := by rw [w944760.w648263]; exact hδ
  have h := w378811.w965497 (x := x) (y := w060953 f g hfg hδ x) (a := 1) (b := w555703 f g) one_ne_zero
    (by omega) (fun ε n 𝔟 hn => ⟨n, _, w944760.w781512 _ f g hfg hδ hn, by
      have hd := w789552 (w944760.w177929 hfg) w472162 hn.1
      rw [show ((w555703 (w206950 f) (w206950 g) : ℕ) : ℝ) = (w555703 f g : ℝ) by rw [w944760.w648263]] at hd
      rw [Nat.cast_one, one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hd (NNReal.coe_nonneg _)⟩)
  simpa using h

theorem w653985 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) (n : ℕ) {𝔟 : w657597 M} (w028456 : 𝔟.w015542) :
    w060953 f g hfg hδ (w775528.gen (w143928.v254319 (w702044 p) p) n 𝔟 w028456) =
      w775528.gen (w143928.v254319 (w702044 p) p) n (w374343 (w206950 f) (w206950 g) (w555703 (w206950 f) (w206950 g)) 𝔟)
        (w265737 (w944760.w177929 hfg) (by rw [w944760.w648263]; exact hδ) w028456) :=
  w775528.ext fun s => (w944760.w739436 _ f g hfg hδ w028456 n s).symm

theorem w656591 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) (x y : w775528 (w143928.v254319 (w702044 p) p) M) :
    w919496.v560712 (w060953 f g hfg hδ x) (w060953 f g hfg hδ y) ≤ w919496.v560712 x y :=
  (w775528.w898529 _ _ _).2 fun s => (w775528.w898529 x y _).1 le_rfl (v482624 f g s)

theorem w292702 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) (x : w775528 (w143928.v254319 (w702044 p) p) M)
    (s : OnePoint (w702044 p)) (z : M.F) :
    (w644355 f g s : ℝ) * w775528.v748064 (v482624 f g s) z x ≤ w775528.v748064 s ((w644355 f g s : ℝ≥0) • z) (w060953 f g hfg hδ x) := by
  have w472162 : 1 ≤ w555703 (w206950 f) (w206950 g) := by rw [w944760.w648263]; exact hδ
  refine w378811.w902799 (c := fun x => (w644355 f g s : ℝ) * w775528.v748064 (v482624 f g s) z x)
    (c' := fun x => w775528.v748064 s ((w644355 f g s : ℝ≥0) • z) (w060953 f g hfg hδ x))
    (A := w644355 f g s * w225675 z) (A' := w225675 ((w644355 f g s : ℝ≥0) • z))
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg) dist_nonneg ?_ ?_ ?_ x
  · intro x y
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (w775528.w253446 _ _ _ _) (Nat.cast_nonneg _)
  · intro x y
    exact (w775528.w253446 _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (w656591 f g hfg hδ x y)) dist_nonneg)
  · intro n 𝔟 h
    rw [w653985 f g hfg hδ n h, w775528.w176096, w775528.w176096]
    simp only [w657597.w407179]
    have hc := w040653 (w944760.w177929 hfg) w472162 h ((w143928.v254319 (w702044 p) p).v485831 n s)
      ((w143928.v254319 (w702044 p) p).Q n • z)
    rw [w944760.w613748, w944760.w282807] at hc
    have hs : (w644355 f g s : ℝ≥0) • ((w143928.v254319 (w702044 p) p).Q n • z) =
        (w143928.v254319 (w702044 p) p).Q n • ((w644355 f g s : ℝ≥0) • z) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hs] at hc
    rw [w944760.w732254, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (NNReal.coe_nonneg _)

def w591411 (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) (ξ : w250134 p M) : w250134 p M :=
  w560912.v470658 ⟨w060953 f g hfg hδ, w256188 f g hfg hδ⟩ (w975543 f g hfg hδ) (w978365 f g hfg hδ) ξ

end w897473

end w920300.w209100
