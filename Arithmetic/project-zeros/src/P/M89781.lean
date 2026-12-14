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
  ⟨fun ι _ => Set.eq_univ_of_forall fun S ε hε => A.dense ι S ε hε,
    ⟨2, by norm_num, by norm_num⟩⟩

instance : A.tow058570.IsDense := w997494 A

theorem w280452 (A : v746865) : v296260 (A.M.Sub Unit) = 1 := w322504.w948958.trans A.mass

theorem w484024 (P) (g : w328301) (y : A.M.F) : A.w420401 P (g • y) = g • A.w420401 P y :=
  v746865.w925127 P g y

theorem w194888 (P) (y : A.M.F) : (A.w420401 P y).v463997 = y.v463997 ∧ w225675 (A.w420401 P y) = w225675 y :=
  ⟨v746865.w194888 P y, v746865.w466093 P y⟩

theorem w586893 (P) (y z : A.M.F) : dist (A.w420401 P y) (A.w420401 P z) ≤ dist y z := by
  simpa using (v746865.w586893 P).dist_le_mul y z

theorem w570184 (P) {y : A.M.F} {δ R : ℝ} :
    (w032032 y R → w032032 (A.w420401 P y) R) ∧ (w322661 y δ R → w322661 (A.w420401 P y) δ R) :=
  w676027 (A.red P) (A.w884336 P) (A.w058615 P)

theorem w405871 (P) {Γ : Type} {Z : w131897 → Γ} (h : Loc Z) :
    A.w420401 P (w851296 A.tow058570 Z) = w851296 (A.res P) Z :=
  v746865.w089514 P (w437213 h)

theorem w292716 (P) (I : Finset v642603) : A.w420401 P (w457746 A.tow058570 I) = w457746 (A.res P) I :=
  v746865.w089514 P (w497121 I)

theorem w122691 {y : A.M.F} (h : A.w152852 y) : ∃ I, w964890 I y := by
  obtain ⟨I, hI⟩ := h.w086469
  refine ⟨I, fun g I' hg hd => w560912.ext (funext fun a => ?_)⟩
  exact v747052.Hom.w559839 _ (ψ := v747052.Hom.v011996 _)
    (fun U hU => w607968 hg hd.symm hU) (hI I le_rfl a)

theorem w518011 {y : A.M.F} (h : y.v463997 = 0) : w521195 y := fun p hp => by
  have e := w560912.w401340 (w280452 A) y p
  rw [A.w197363 p hp, w087532, h, zero_mul] at e
  linarith

variable {d : v622112 A} {C : ℝ}
private theorem w577488 (y : A.M.F) (c : ℝ) : d.D (y.v933416 c) = d.D y := by
  simpa using d.w179796 1 c y

private theorem w999431 (w y : A.M.F) (hy : y.v463997 = 0) : |w.v463997| ≤ dist w y := by
  have e := w560912.w633724 (w280452 A) w y
  rw [hy, sub_zero] at e
  exact abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist w.w219048 y.w219048)]) dist_nonneg)

namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩

theorem v665726 (hA : w339979 d C) : IsRat d 0 0 0 := by
  have e := w560912.w064075 0 (0 : A.M.F)
  rw [w903466.zero_smul'] at e
  refine ⟨v746865.w152852.v665726, by simpa using e, ⟨?_, fun a ha => ?_⟩, d.w379477.le⟩ <;>
    simp [w560912.w767154, *]

theorem g (hA : w339979 d C) (h : IsRat d y R B) (g : w328301) : IsRat d (g • y) R B :=
  ⟨h.fin.v481252 g, (A.tow058570.w882102 g y).trans h.mean,
    (w840213 (δ := 0) g).1 h.range, (d.w316874 g h.fin).trans_le h.ht⟩

theorem smul (hA : w339979 d C) (h : IsRat d y R B) (c : ℝ≥0) :
    IsRat d (c • y) (c * R) (c * B) := by
  refine ⟨h.fin.smul c, by rw [w560912.w064075, h.mean, mul_zero], h.range.smul c, ?_⟩
  simpa using mul_le_mul_of_nonneg_left h.ht c.2 |>.trans_eq' (d.w179796 c 0 y).symm

theorem w219048 (hA : w339979 d C) (h : A.w152852 y) (hR : w032032 y R) :
    IsRat d y.w219048 (R + |y.v463997|) (d.D y) :=
  ⟨h.v933416 _, w560912.w432460 (w280452 A) y,
    by have e := hR.v933416 (-y.v463997); rwa [abs_neg] at e, (w577488 y _).le⟩

theorem v311397 (hA : w339979 d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.v311397 a).w219048 (a + |(y.v311397 a).v463997|) B :=
  ⟨(h.fin.v311397 a).v933416 _, w560912.w432460 (w280452 A) _,
    by have e := (w199992 a y).v933416 (-(y.v311397 a).v463997); rwa [abs_neg] at e,
    (w577488 _ _).trans_le ((d.w969329 h.fin a).trans h.ht)⟩

theorem v189190 (hA : w339979 d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ)
    (hR : R + 2 * δ ≤ R') :
    ∃ w, A.w152852 w ∧ w322661 w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧
      |w.v463997| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hD⟩ := d.w277124 h.fin hδ
  have hm := w280452 A
  have st : ∀ a, ((y.v189190 δ θ hδ).v933416 (-θ)).step a =
    y.step (θ + δ * ⌈a / δ⌉) := by simp
  have hl := Int.ceil_lt_add_one (-R' / δ)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at hl
  have d₁ := w560912.w287306 hm (y.v189190 δ θ hδ) (-θ)
  have d₂ := w560912.w756577 (θ := θ) hδ y
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at d₂
  rw [abs_neg, abs_of_nonneg hθ.1] at d₁
  have w305471 := (dist_triangle _ _ y).trans (add_le_add d₁.le d₂)
  refine ⟨_, (h.fin.v189190 θ hδ).v933416 _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩,
    (w577488 _ _).trans_le (hD.trans h.ht), by linarith [hθ.2],
    (w999431 _ y h.mean).trans (by linarith [hθ.2])⟩
  · rw [st, st, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · exact (st _).trans (top_unique (h.range.1 ▸ y.anti (by linarith [hθ.2])))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (st a).trans (h.range.2 _ (by linarith [hθ.1]))

end IsRat
theorem w952344 (hA : w339979 d C) {z : A.M.F} (h : A.w152852 z) {ϑ : ℝ} (w370961 : 0 < ϑ) {r : ℕ}
    (hz : w322661 z ϑ (r * ϑ)) :
    (∀ a, A.w152852 (w560912.v777704 (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (w560912.v777704 (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => v746865.w152852.v777704 (h.2 a), ?_⟩
  simp only [v622112.w086212, Finset.sum_neg_distrib, mul_neg]
  rw [v622112.D, (show w510657 z ϑ (r * ϑ) from ⟨hz.1, hz.2⟩).w266065 w370961 d.deg d.w978364
    d.w379882 le_rfl, neg_inj]
  congr 1
  refine Finset.sum_bij (fun v _ => ((v : ℕ) : ℤ) + 1 - r) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) (fun v _ => by push_cast; ring_nf) <;> (try simp only [Finset.mem_Ioc] at *)
  · omega
  · exact Fin.ext (by omega)
  · exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩

theorem w334004 (hA : w339979 d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B)
    (hz : IsRat d z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.w152852 (y' ⊞₂ z') ∧
      w032032 (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes,
        ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.w420401 P (y' ⊞₂ z')) (A.w420401 P y' ⊞₂ A.w420401 P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.w420401 P y') (A.w420401 P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', w971534, my, w157196, w738747, -⟩ := hy.v189190 hA hδ le_rfl
  obtain ⟨z', w001209, w646542, w094225, w833574, -⟩ := hz.v189190 hA hδ le_rfl
  have w027402 : w510657 y' δ S := ⟨my.1, my.2.mono hR⟩
  have w922881 : w510657 z' δ S := ⟨w646542.1, w646542.2.mono hR'⟩
  have w221876 := hy.range.v827238 (w280452 A)
  have box := hA.box y' z' δ S hδ (by linarith) w971534 w001209 w027402 w922881
  have hS : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have w463900 := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hS).trans
    (sub_le_self _ one_pos.le)) (mul_nonneg hA.nonneg (by linarith : 0 ≤ S))
  have col := fun ℓ : Nat.Primes =>
    mul_nonneg (Real.log_natCast_nonneg ℓ) (v746865.w643934 ℓ y' z')
  have hT := fun T => (d.w729384 hδ w971534 w001209 w027402 w922881).sum_le_tsum T fun ℓ _ => col ℓ
  have h0 := hT ∅
  rw [Finset.sum_empty] at h0
  simp only [v622112.w354763] at box
  refine ⟨y', z', fun P => A.v345744 P y' z', w738747, w833574, w971534.box w001209, (my.2.box w646542.2).mono (by linarith),
    by linarith, fun P => v746865.w643934 P _ _, fun T => ?_, fun P => ?_⟩
  · simp only [mul_comm (A.v345744 _ y' z')]
    linarith [hT T, d.w285291 (w971534.box w001209)]
  · obtain ⟨h₁, h₂⟩ := d.w462413 hδ w971534 w001209 w027402 w922881 P
    refine ⟨h₁, ?_⟩
    rw [v758105, v758105, v746865.w466093, v746865.w466093]
    linarith

end w357961.w080701
