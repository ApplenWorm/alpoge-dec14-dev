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

theorem w696799.w072574 (a : w696799 G M) (g : G) (x y : M.F) : w530770 (a.w392085 g x) (a.w392085 g y) = w530770 x y :=
  w314965 _ _ x y

theorem w696799.w832760 {u : M.F} (hu : ∀ g, a.w392085 g u = u) (g : G) (x : M.F) :
    w530770 (a.w392085 g x) u = w530770 x u := by
  rw [← a.w072574 g x u, hu]

theorem v088131.w535709 (hc : v088131 a) {u : M.F} (hu : ∀ g, a.w392085 g u = u) :
    ∃ (N : w322504.{0} K) (φ : M.tov747052.Hom N.tov747052)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), w322504.w553964 (M := N) (φ.app ι A) = w322504.w553964 A) (n n' : N.F),
      w560912.w880964 n n' ∧ w225675 n = w225675 u ∧ (∀ x, w560912.w746031 n n' (w322504.w842033 φ (h Unit) x)) ∧
        ∀ x, w530770 (w322504.w842033 φ (h Unit) x) n = -w530770 x u := by
  obtain ⟨N, φ, h, v, w573381, hk⟩ := hc u hu
  refine ⟨N, φ, h, v, w322504.w842033 φ (h Unit) u, w573381.symm, ?_, fun x => (hk x).symm, fun x => ?_⟩
  · rw [(w098175 w573381).1, w438667]
  · linarith [(w573381.w584887 _).1 (hk x), w314965 φ (h Unit) x u]

theorem v088131.w119490 (hc : v088131 a) {u : M.F} (hu : ∀ g, a.w392085 g u = u) (x y : M.F) :
    w530770 (x ⊞₂ y) u ≤ w530770 x u + w530770 y u := by
  obtain ⟨N, φ, h, n, n', hn, -, hk, hip⟩ := hc.w535709 hu
  have hs := hn.w772878 (hk x) (hk y)
  simp only [← w127528, w044525 n, hip] at hs
  linarith

theorem v088131.w856111 (hc : v088131 a) {u : M.F} (hu : ∀ g, a.w392085 g u = u) {t : ℝ}
    (ht : 0 ≤ t) : w248633 {x | w530770 x u ≤ t} := by
  refine ⟨isClosed_le (by unfold w530770 w225675; fun_prop) continuous_const, fun x hx y hy s hs => ?_,
    ⟨0, by simpa using ht⟩⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [w918220 x y hs]
  refine (hc.w119490 hu _ _).trans ?_
  rw [w126598, w126598, Real.coe_toNNReal _ (by linarith [hs.2]),
    Real.coe_toNNReal _ hs.1]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left hy hs.1]

end Central

section w710469
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}

theorem w429897 (i j : ℕ) : (w825630 p i j).1 (e p i) = e p j := by
  simp [w825630]

theorem w622448 (i j : ℕ) : w246182 (w825630 p i j) (w864331 p i) = w864331 p j := by
  simp [w825630]

theorem v287062.w463884 (X : v287062 a) (n : ℕ) : a.w392085 (w825630 p 0 n) (X.f 0) = X.f n := by
  rw [X.w062493 _ _ (v107074 0), w429897]

theorem v287062.w556330 (X : v287062 a) (n : ℕ) : a.w392085 (w825630 p 0 n) (X.h 0) = X.h n :=
  (X.w985462 _ _ (w689043 0)).trans (congrArg X.H (w622448 0 n))

theorem w921064.w821294 {v : v954643 p} (w573381 : v ≠ 0) : ∃ g : w921064 p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, hd⟩ := w871280 (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 w573381)
  obtain ⟨g, hg⟩ := w921064.w911203 (fun _ : Fin 1 => v) φ hφ hd
  exact ⟨g, by simpa using (hg 0).1⟩

theorem v287062.w271039 (X : v287062 a) {u : M.F} (hu : ∀ g, a.w392085 g u = u) :
    (∀ v ≠ 0, w530770 (X.F v) u ≤ 0) ∧ w530770 (X.h 0) u ≤ 0 := by
  have hF : ∀ v ≠ 0, w530770 (X.F v) u = w530770 (X.f 0) u := fun v w573381 => by
    obtain ⟨g, rfl⟩ := w921064.w821294 w573381
    rw [← X.w062493 g _ (v107074 0), w696799.w832760 hu]
  have hf := w616788 (fun n => (X.w877036 (Function.Embedding.refl ℕ) n).1.le)
    fun i => (hF _ (v107074 _)).ge
  refine ⟨fun v w573381 => (hF v w573381).trans_le hf, w616788 (ξ := u)
    (fun n => (X.w877036 (Function.Embedding.refl ℕ) n).2.le) fun i => ?_⟩
  change _ ≤ w530770 (X.h i) u
  rw [← X.w556330 i, w696799.w832760 hu]

variable {w : M.F} (hw : ∀ g, a.w392085 (w121142 p w383107 g) w = w)
include hw

theorem w050915 {g : w921064 p} {n : ℕ} (h : g.1 (e p 0) = e p n)
    (h' : w246182 g (w864331 p 0) = w864331 p n) : a.w392085 g w = a.w392085 (w825630 p 0 n) w := by
  have fix : ∀ k : w921064 p, k.1 (e p 0) = e p 0 → w246182 k (w864331 p 0) = w864331 p 0 →
      a.w392085 k w = w := fun k h₁ h₂ => (w691182 k h₁ h₂).elim fun k' hk => hk ▸ hw k'
  have hs := fix (w825630 p 0 n * w825630 p 0 n) (by simp [w825630, LinearEquiv.mul_apply])
    (by change w246182 (w825630 p 0 n) (w246182 (w825630 p 0 n) (w864331 p 0)) = _; simp [w825630])
  have hg := fix (w825630 p 0 n * g) (by simp [w825630, LinearEquiv.mul_apply, h])
    (by change w246182 (w825630 p 0 n) (w246182 g (w864331 p 0)) = _; rw [h']; simp [w825630])
  rw [w696799.w444935] at hs hg
  exact (w673103 _ _).injective (hg.trans hs.symm)

theorem w655321 {g : w921064 p} {m n : ℕ} (h : g.1 (e p m) = e p n)
    (h' : w246182 g (w864331 p m) = w864331 p n) :
    a.w392085 g (a.w392085 (w825630 p 0 m) w) = a.w392085 (w825630 p 0 n) w := by
  rw [← w696799.w444935]
  exact w050915 hw (by simp [w825630, LinearEquiv.mul_apply, h])
    (by change w246182 g (w246182 (w825630 p 0 m) (w864331 p 0)) = _; simp [w825630, h'])

theorem w320056 : w055719 fun n => a.w392085 (w825630 p 0 n) w := fun i j =>
  ⟨a.w392085 (w825630 p i j), w673103 _ _, w919229 _ _,
    fun _ => w655321 hw (by simp [w825630]) (by simp [w825630])⟩

theorem w078921 (g : w921064 p) :
    a.w392085 g (v042171 fun n => a.w392085 (w825630 p 0 n) w) = v042171 fun n => a.w392085 (w825630 p 0 n) w := by
  refine (w320056 hw).w010471 (w673103 _ _) ?_
  filter_upwards [g.2, w921064.w343512 g] with n h₁ h₂
  exact w655321 hw h₁ h₂

theorem w964058 {z : M.F} (hz : ∀ g, a.w392085 (w121142 p w383107 g) z = z) :
    w530770 z (a.w392085 (w825630 p 0 1) w) ≤ w530770 z (v042171 fun n => a.w392085 (w825630 p 0 n) w) := by
  rw [w044525, w044525 z]
  refine (w320056 hw).w609809 (eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : a.w392085 (w121142 p w383107 (w825630 p 0 k)) (a.w392085 (w825630 p 0 1) w) =
      a.w392085 (w825630 p 0 (k + 1)) w :=
    w655321 hw (by rw [w522137]; simp [w825630]) (by rw [w522137]; simp [w825630])
  change _ = w530770 (a.w392085 (w825630 p 0 (k + 1)) w) z
  rw [← hk, ← w696799.w072574 a (w121142 p w383107 (w825630 p 0 k)) (a.w392085 (w825630 p 0 1) w) z, hz]

end w710469

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} {ε : ℝ} (Φ : v996760 X ε)

theorem v996760.w582416 (hc : v088131 a) (hΦ : Φ.v240138 ε) {u : M.F}
    (hu : ∀ g, a.w392085 g u = u) : w530770 Φ.w283160 u ≤ ε * w225675 u := by
  obtain ⟨N, φ, h, n, n', hn, w247376, hk, hip⟩ := hc.w535709 hu
  have hX := X.w271039 hu
  have st := hΦ N φ h n n' hn hk
  simp only [hip, w247376, Finset.sum_neg_distrib] at st
  have hsum : ∑ s, w530770 (X.F (w924615 s)) u ≤ 0 :=
    Finset.sum_nonpos fun s _ => hX.1 _ (w888454 s)
  have hm : ∀ m, w530770 (Φ.H (e p m)) u ≤ ε * w225675 u := fun m => by
    rw [← w429897 0 m, ← Φ.w985462 _ _ (v107074 0), w696799.w832760 hu]
    linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans Φ.norm
  have hb : w530770 Φ.b u ≤ ε * w225675 u :=
    Φ.w800454.w672785 (hc.w856111 hu (mul_nonneg hε (w603083 u))) (Eventually.of_forall hm)
  refine (hc.w119490 hu _ _).trans ?_
  rw [w126598]
  linarith [mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hX.2]

theorem v996760.w903957 {ε' : ℝ} (Ψ : v996760 X.v757872 ε') (g : w921064 p) :
    a.w392085 (w121142 p w383107 g) Ψ.w283160 = Ψ.w283160 := by
  have hΨ := Ψ.w799355 (v918804 p g)
  rwa [w696799.w936682, w735135, w867115] at hΨ

end w357961.w080701
