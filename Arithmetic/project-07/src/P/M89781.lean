module

public import P.M52114
public import P.M77016
import P.M62551
import P.M88122
import P.M00188

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466

variable {A : v746865}

abbrev w339979 (d : v622112 A) (C : ℝ) : Prop := d.w339979 C

structure IsRat (d : v622112 A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.w152852 y
  mean : y.v463997 = 0
  range : w032032 y R
  ht : d.D y ≤ B

theorem w997494 (A : v746865) : A.tow058570.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
instance : A.tow058570.IsDense := w997494 A

theorem w280452 (A : v746865) : v296260 (A.M.Sub Unit) = 1 := A.mass
theorem w484024 (P) (g : w328301) (y : A.M.F) : A.w420401 P (g • y) = g • A.w420401 P y := v746865.w925127 P g y
theorem w194888 (P) (y : A.M.F) : (A.w420401 P y).v463997 = y.v463997 ∧ w225675 (A.w420401 P y) = w225675 y :=
  ⟨v746865.w194888 P y, v746865.w466093 P y⟩
theorem w586893 (P) (y z : A.M.F) : dist (A.w420401 P y) (A.w420401 P z) ≤ dist y z := by
  simpa using (v746865.w586893 P).dist_le_mul y z
theorem w570184 (P) {y : A.M.F} {δ R : ℝ} :
    (w032032 y R → w032032 (A.w420401 P y) R) ∧ (w322661 y δ R → w322661 (A.w420401 P y) δ R) :=
  w676027 _ (A.w884336 P) (A.w058615 P)
theorem w405871 (P) {Γ : Type} {Z : w131897 → Γ} (h : Loc Z) : A.w420401 P (w851296 A.tow058570 Z) = w851296 (A.res P) Z :=
  A.w576876 P (w437213 h)
theorem w292716 (P) (I : Finset v642603) : A.w420401 P (w457746 A.tow058570 I) = w457746 (A.res P) I :=
  A.w576876 P (w497121 I)
theorem w122691 {y : A.M.F} (h : A.w152852 y) : ∃ I, w964890 I y :=
  h.w086469.imp fun I hI => w494930 fun t => w322504.w872098 (hI I subset_rfl t)
theorem w518011 {y : A.M.F} (h : y.v463997 = 0) : w521195 y := w755866 A.prod h

variable {d : v622112 A} {C : ℝ}
private theorem w577488 (y : A.M.F) (c : ℝ) : d.D (y.v933416 c) = d.D y := by simpa using d.w179796 1 c y
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
set_option linter.unusedVariables false
theorem v665726 (hA : w339979 d C) : IsRat d 0 0 0 :=
  ⟨.v665726, w560912.w745794, ⟨w560912.w747297 (by simp), fun _ => w560912.w185575⟩, d.w379477.le⟩
theorem g (hA : w339979 d C) (h : IsRat d y R B) (g : w328301) : IsRat d (g • y) R B :=
  ⟨h.fin.v481252 g, (w099116 g y).2.trans h.mean, (w840213 (δ := 0) g).1 h.range, (d.w316874 g h.fin).trans_le h.ht⟩
theorem smul (hA : w339979 d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B) :=
  ⟨h.fin.smul c, by rw [w560912.w064075, h.mean, mul_zero], h.range.smul c, by
    rw [← w577488 _ 0, d.w179796]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
theorem w219048 (hA : w339979 d C) (h : A.w152852 y) (hR : w032032 y R) : IsRat d y.w219048 (R + |y.v463997|) (d.D y) :=
  ⟨h.v933416 _, w560912.w432460 (w280452 A) y, abs_neg y.v463997 ▸ hR.v933416 _, (w577488 y _).le⟩
theorem v311397 (hA : w339979 d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.v311397 a).w219048 (a + |(y.v311397 a).v463997|) B :=
  (w219048 hA (h.fin.v311397 a) (w199992 a y)).mono le_rfl ((d.w969329 h.fin a).trans h.ht)
theorem v189190 (hA : w339979 d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.w152852 w ∧ w322661 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.v463997| ≤ 2 * δ := by
  obtain ⟨θ, ⟨w930615, θ₁⟩, hD⟩ := d.w277124 h.fin hδ
  have step : ∀ a, ((y.v189190 δ θ hδ).v933416 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  have w305471 : dist ((y.v189190 δ θ hδ).v933416 (-θ)) y ≤ 2 * δ := by
    have shift := w560912.w287306 (w280452 A) (y.v189190 δ θ hδ) (-θ)
    have round := w560912.w756577 (θ := θ) hδ y
    rw [w280452 A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg w930615] at shift
    linarith [dist_triangle ((y.v189190 δ θ hδ).v933416 (-θ)) (y.v189190 δ θ hδ) y]
  refine ⟨_, (h.fin.v189190 θ hδ).v933416 _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, w305471,
    (w473092 (w280452 A) _ h.mean).2.trans w305471⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R' / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (w577488 _ _).trans_le (hD.trans h.ht)
end IsRat
set_option linter.unusedVariables false in
theorem w952344 (hA : w339979 d C) {z : A.M.F} (h : A.w152852 z) {ϑ : ℝ} (w370961 : 0 < ϑ) {r : ℕ} (hz : w322661 z ϑ (r * ϑ)) :
    (∀ a, A.w152852 (w560912.v777704 (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (w560912.v777704 (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .v777704 (h.2 a), ?_⟩
  rw [v622112.D, w510657.w266065 w370961 hz d.deg d.w978364 d.w379882 le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.w086212]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem w334004 (hA : w339979 d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.w152852 (y' ⊞₂ z') ∧ w032032 (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.w420401 P (y' ⊞₂ z')) (A.w420401 P y' ⊞₂ A.w420401 P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.w420401 P y') (A.w420401 P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', w971534, my, w157196, ny, -⟩ := hy.v189190 hA hδ le_rfl
  obtain ⟨z', w001209, w646542, w094225, nz, -⟩ := hz.v189190 hA hδ le_rfl
  have w008352 : w510657 y' δ S := ⟨my.1, my.2.mono hR⟩
  have w199074 : w510657 z' δ S := ⟨w646542.1, w646542.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.v827238 (w280452 A)]
  have w209012 : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS w971534 w001209 w008352 w199074
  have log : C * S * Real.log (2 * S / δ) ≤ C * S * (2 * S / δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg w209012)
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.v345744 P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * (2 * S / δ) := fun T => by
    have := (d.w729384 hδ w971534 w001209 w008352 w199074).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (v746865.w643934 ℓ y' z')
    simp only [v622112.w354763] at box
    simp only [mul_comm (A.v345744 _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.v345744 P y' z', ny, nz, w971534.box w001209, (my.2.box w646542.2).mono (by linarith),
    by simpa using part ∅, fun P => v746865.w643934 P y' z',
    fun T => by linarith [part T, d.w285291 (w971534.box w001209)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.w462413 hδ w971534 w001209 w008352 w199074 P
  refine ⟨gp, ?_⟩
  rw [v758105, v758105, v746865.w466093, v746865.w466093]
  linarith

end w357961.w080701
