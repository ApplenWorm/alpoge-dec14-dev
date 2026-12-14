module

public import P.M09897

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : w322504.{0} K} {a : w696799 G M}

theorem w696799.w072574 (a : w696799 G M) (g : G) (x y : M.F) : w530770 (a.w392085 g x) (a.w392085 g y) = w530770 x y := w314965 _ _ x y

theorem w696799.w832760 {u : M.F} (hu : ∀ g, a.w392085 g u = u) (g : G) (x : M.F) : w530770 (a.w392085 g x) u = w530770 x u := by
  rw [← a.w072574 g x u, hu]

theorem v088131.w535709 (hc : v088131 a) {u : M.F} (hu : ∀ g, a.w392085 g u = u) :
    ∃ (N : w322504.{0} K) (φ : M.tov747052.Hom N.tov747052)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := N) (φ.app ι A) = w322504.w553964 A) (n n' : N.F),
      w560912.w880964 n n' ∧ w225675 n = w225675 u ∧ (∀ x, w560912.w746031 n n' (w322504.w842033 φ (h Unit) x)) ∧
        ∀ x, w530770 (w322504.w842033 φ (h Unit) x) n = -w530770 x u := by
  obtain ⟨N, φ, h, u', w224517, w990904⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (w661912 _ _).trans w224517, ?_, fun x t => (add_comm _ _).trans (w990904 x t), fun x => ?_⟩
  · rw [(w098175 w224517).1, w438667]
  · have := (w224517.w584887 _).1 (w990904 x)
    rw [w314965] at this
    linarith

theorem v088131.w119490 (hc : v088131 a) {u : M.F} (hu : ∀ g, a.w392085 g u = u) (x y : M.F) :
    w530770 (x ⊞₂ y) u ≤ w530770 x u + w530770 y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.w535709 hu
  have := w828581 n (w322504.w842033 φ (h Unit) x) (w322504.w842033 φ (h Unit) y)
  simp only [← w127528, w044525 n, e] at this
  linarith

theorem v088131.w856111 (hc : v088131 a) {u : M.F} (hu : ∀ g, a.w392085 g u = u) {t : ℝ} (ht : 0 ≤ t) :
    w248633 {x | w530770 x u ≤ t} := by
  refine ⟨isClosed_le (w491093.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.w119490 hu ((1 - s).toNNReal • x) (s.toNNReal • y)
  rw [← w918220 x y hs, w126598, w126598, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show w530770 x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show w530770 y u ≤ t from hy) hs.1
  change w530770 (w281695 x y s) u ≤ t
  linarith
end Central

section w710469
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}

theorem w429897 (i j : ℕ) : (w825630 p i j).1 (e p i) = e p j := by
  rw [w825630, w525421, Equiv.swap_apply_left]

theorem w622448 (i j : ℕ) : w246182 (w825630 p i j) (w864331 p i) = w864331 p j := by
  rw [w825630, w659192, Equiv.swap_apply_left]

theorem v287062.w463884 (X : v287062 a) (n : ℕ) : a.w392085 (w825630 p 0 n) (X.f 0) = X.f n := by
  rw [X.w062493 _ _ (v107074 0), w429897]

theorem v287062.w556330 (X : v287062 a) (n : ℕ) : a.w392085 (w825630 p 0 n) (X.h 0) = X.h n := by
  rw [X.w985462 _ _ (w689043 0)]
  exact congrArg X.H (w622448 0 n)

theorem w921064.w821294 {v : v954643 p} (w573381 : v ≠ 0) : ∃ g : w921064 p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := w871280 (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 w573381)
  obtain ⟨g, hg⟩ := w921064.w911203 _ φ hφ h
  exact ⟨g, (hg 0).1⟩

theorem v287062.w271039 (X : v287062 a) {u : M.F} (hu : ∀ g, a.w392085 g u = u) :
    (∀ v ≠ 0, w530770 (X.F v) u ≤ 0) ∧ w530770 (X.h 0) u ≤ 0 := by
  have norm := fun n => X.w877036 (Function.Embedding.refl ℕ) n
  refine ⟨fun v w573381 => ?_, w616788 (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := w921064.w821294 w573381
    rw [← X.w062493 g _ (v107074 0), w696799.w832760 hu]
    refine w616788 (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.w463884 n, w696799.w832760 hu]
  · rw [← X.w556330 n, w696799.w832760 hu]

variable {w : M.F} (hw : ∀ g, a.w392085 (w121142 p w383107 g) w = w)
include hw

theorem w050915 {g : w921064 p} {n : ℕ} (h : g.1 (e p 0) = e p n) (h' : w246182 g (w864331 p 0) = w864331 p n) :
    a.w392085 g w = a.w392085 (w825630 p 0 n) w := by
  obtain ⟨g', e⟩ := w691182 ((w825630 p 0 n)⁻¹ * g)
    ((w825630 p 0 n).1.symm_apply_eq.2 (h.trans (w429897 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((w825630 p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (w622448 0 n) ((w825630 p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (w825630 p 0 n) g, w696799.w444935, ← e, hw]

theorem w655321 {g : w921064 p} {m n : ℕ} (h : g.1 (e p m) = e p n) (h' : w246182 g (w864331 p m) = w864331 p n) :
    a.w392085 g (a.w392085 (w825630 p 0 m) w) = a.w392085 (w825630 p 0 n) w := by
  rw [← w696799.w444935]
  exact w050915 hw ((congrArg g.1 (w429897 0 m)).trans h)
    ((congrArg (w246182 g) (w622448 0 m)).trans h')

theorem w320056 : w055719 fun n => a.w392085 (w825630 p 0 n) w := fun i j =>
  ⟨a.w392085 (w825630 p i j), w673103 _ _, w919229 _ _, fun n =>
    w655321 hw (w525421 _ _ n) (w659192 _ _ n)⟩

theorem w078921 (g : w921064 p) :
    a.w392085 g (v042171 fun n => a.w392085 (w825630 p 0 n) w) = v042171 fun n => a.w392085 (w825630 p 0 n) w := by
  refine (w320056 hw).w010471 (w673103 _ _) ?_
  filter_upwards [g.2, w921064.w343512 g] with n h h' using w655321 hw h h'

theorem w964058 {z : M.F} (hz : ∀ g, a.w392085 (w121142 p w383107 g) z = z) :
    w530770 z (a.w392085 (w825630 p 0 1) w) ≤ w530770 z (v042171 fun n => a.w392085 (w825630 p 0 n) w) := by
  rw [w044525 z (v042171 _)]
  refine (w320056 hw).w609809 ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : w121142 p w383107 (w825630 p 0 n) = w825630 p 1 (n + 1) := w522137 w383107 0 n
  rw [← a.w072574 (w825630 p 1 (n + 1)), w655321 hw (w429897 1 _) (w622448 1 _), ← e, hz, w044525]
end w710469

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} {ε : ℝ} (Φ : v996760 X ε)

theorem v996760.w582416 (hc : v088131 a) (hΦ : Φ.v240138 ε) {u : M.F} (hu : ∀ g, a.w392085 g u = u) :
    w530770 Φ.w283160 u ≤ ε * w225675 u := by
  obtain ⟨hF, hH⟩ := X.w271039 hu
  have h₀ : w530770 Φ.H₀ u ≤ ε * w225675 u := by
    obtain ⟨N, φ, h, n, n', w224517, norm, w990904, e⟩ := hc.w535709 hu
    have pos := hΦ N φ h n n' w224517 w990904
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -w530770 (X.F (w924615 s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (w888454 s))
    linarith
  have hb : w530770 Φ.b u ≤ ε * w225675 u := by
    refine Φ.w800454.w672785 (hc.w856111 hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (w603083 u)))
      (.of_forall fun n => ?_)
    have e : a.w392085 (w121142 p w383107 (w825630 p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.w985462 _ _ (v107074 0), w429897]
    rwa [Set.mem_ofPred_eq, ← e, w696799.w832760 hu]
  have := hc.w119490 hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [w126598] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

theorem v996760.w903957 {ε' : ℝ} (Ψ : v996760 X.v757872 ε') (g : w921064 p) : a.w392085 (w121142 p w383107 g) Ψ.w283160 = Ψ.w283160 := by
  have := Ψ.w799355 (v918804 p g)
  rwa [w696799.w936682, w735135, w867115] at this

end w357961.w080701
