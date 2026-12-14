module

public import P.M33830

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.v645675
open _root_.w357961 _root_.w357961.w080701
open w903466

theorem w381072 {a b Z S β m : ℝ} (hS : 0 ≤ S) (w329909 : S ≤ Z) (ha : |a - Z| ≤ β)
    (hb : |b - S| ≤ β) (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (abs_le.1 ha) (abs_le.1 hb)
  nlinarith [sq_nonneg (Z - S), sq_nonneg (a - Z - 2 * (b - S))]

def v272779 (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem w224038 (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (v272779 k v : K) := by
  intro v w h
  simp only [v272779, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (((CharP.natCast_eq_natCast K p).1 h).eq_of_lt_of_lt (v.2.trans_le hk)
    (w.2.trans_le hk))

theorem w248672 (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    w837720 K !![1, ((v : ℕ) : ℤ); 0, 1] = w904492.w004295 (((v272779 k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w837720, v272779, w904492.w004295]

def w480057 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}
    (hk : Function.Injective fun v => (v272779 k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, w904492.w327685 (z v) R) : w904492.v999155 M k where
  g v := w837720 K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [w837720, Matrix.det_fin_two]
  w560302 v w h e := h (hk (by simpa [w837720, v272779, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem w114461 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k)
    (hg : ∀ v, D.g v = w837720 K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.w932892 ((Q : K), ((1 : ℤ) : K)) := by
  refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
  simpa [w904492.v999155.v957874, hg, w837720, add_comm] using hQ v

variable {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {n j k : ℕ} {lam η α : ℝ}
  (S : w379801 w103826 n lam η)

theorem w348189 (hk : k ≤ p) (D : w904492.v999155 w103826.M k)
    (hg : ∀ v, D.g v = w837720 _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.w932892 (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.v892529 (Q, (1 : ℤ))) (S.v133105 (w512847 p (v272779 k) x Q)) ≤ ∑ v, dist (D.z v) (S.v133105 (x v)) := by
  have hc := w224038 (w702044 p) p hk
  have h := w994040 p hc w103826.mass D (fun v => (hg v).trans (w248672 _ v)) Q
  rw [Int.cast_one] at hQ
  rw [w904492.v999155.h, D.w775319 hQ] at h
  rw [Int.cast_one, ← h, w379801.v133105, ← w342852 p hc]
  exact w511303 p hc _ _ Q

def w501155 {W : w630197 p} (T : v298554 W n lam η) (j : ℕ) (α : ℝ) (E E' : w131897 → ZMod (p ^ n)) : W.M.F :=
  w170394 η lam • (T.w950745 j α E ⊞₂ T.G j E')

theorem w012465 {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : w131897 → ℤ} (hX : Loc X)
    (hY : Loc Y) {z : w103826.M.F} {δ : ℝ}
    (h : ∀ E E', w648824 s E X → w648824 s E' Y → dist z (S.v133105 (w501155 S.T j α E E')) ≤ δ) (g : w328301)
    {E E' : w131897 → ZMod (p ^ n)} (hE : w648824 s E (w205776 g X)) (w745764 : w648824 s E' (w205776 g Y)) :
    dist (g • z) (S.v133105 (w501155 S.T j α E E')) ≤ δ := by
  have back : ∀ F : w131897 → ZMod (p ^ n), w205776 g (w205776 g⁻¹ F) = F := fun F => by
    simpa using w455801 g⁻¹ F
  have h₁ := (S.T.w214300 j hj α hα).eqv g _ (hE.1.w205776 g⁻¹)
  have h₂ := (S.T.w907751 j hj.le).eqv g _ (w745764.1.w205776 g⁻¹)
  rw [back] at h₁ h₂
  have e : w501155 S.T j α E E' = g • w501155 S.T j α (w205776 g⁻¹ E) (w205776 g⁻¹ E') := by
    rw [w501155, w501155, smul_comm g, w497732, v298554.w950745, v298554.w950745, h₁, h₂]
  rw [e, w379801.w787094, _root_.dist_smul]
  exact h _ _ (w081802 hE hX) (w081802 w745764 hY)

theorem w215590 {W : w630197 p} (T : v298554 W n lam η) (hj : j < n)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ v489123 η) (hl : 0 ≤ lo η lam) {E E'} (hE : w369767 E)
    (w745764 : w369767 E') : w225675 (w501155 T j α E E') ≤ 2 * lo η lam * √(n * v489123 η) := by
  rw [w501155, w889675, w170394, Real.coe_toNNReal _ hl]
  nlinarith [w342624 (T.w950745 j α E) (T.G j E'), w070728 T hj hα hw hE, w256776 T hj.le hw w745764]

theorem w568453 {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν)
    (hω : 0 ≤ ω) (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (w901225 : 0 ≤ Z)
    (w512847 : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have w242663 : 0 < τ := by linarith
  have hA : 0 ≤ k * l ^ 2 * ω ^ 2 := by positivity
  have hβ' : β * ν * τ * 8 ≤ l * ω := by
    rw [le_div_iff₀ (by positivity)] at hβ; linarith
  have w018422 : η * τ ≤ 1 := by rwa [le_div_iff₀ w242663] at hη
  rw [← mul_le_mul_iff_of_pos_left w242663]
  have e : τ * ((1 + 3 / τ) * (k * l ^ 2 * ω ^ 2)) = (τ + 3) * (k * l ^ 2 * ω ^ 2) := by
    field_simp
  rw [e]
  have w691685 : β * 8 ≤ l * ω := by nlinarith [mul_nonneg hβ₀ (by nlinarith : (0 : ℝ) ≤ ν * τ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left w018422 hA, mul_le_mul_of_nonneg_left w512847 (mul_nonneg w242663.le hβ₀),
    mul_le_mul_of_nonneg_left hβ' (by positivity : 0 ≤ k * l * ω),
    mul_le_mul_of_nonneg_left hβ' hβ₀, mul_le_mul_of_nonneg_left w691685 (by positivity : 0 ≤ l * ω),
    mul_nonneg (by positivity : 0 ≤ β ^ 2 * τ) (by linarith : 0 ≤ ν - 1),
    mul_nonneg (by positivity : 0 ≤ l ^ 2 * ω ^ 2) (by linarith : 0 ≤ k - 1)]

variable (hw : w875043 η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α)
  (hα' : α ≤ 1) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem w376545 {W : w630197 p} (T : v298554 W n lam η) :
    let x := fun v : Fin k => w501155 T j α (v642264 E₁ E₂ (v272779 k v)) E₂
    (∀ v, (k * w225675 (x v)) ^ 2 - w225675 (w512847 p (v272779 k) x Q) ^ 2 ≤
        2 * k * lo η lam * (v579514 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * w170394 η lam)⁻¹ • w512847 p (v272779 k) x Q)
      (T.w950745 j (α - 1 / k) (v642264 E₁ E₂ Q) ⊞₂ T.w950745 j (1 / k) E₂) ≤ η * √(2 * v489123 η) / k := by
  have h₅ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hα₂ : 2 * Real.exp (v489123 η) / k ≤ α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hw.w419725, hw.small]
  exact T.w903478 j hj k (v272779 k) Q α E₁ E₂ (by omega) (w224038 _ p hkp) hα₂ hα' hE

include hl
theorem w781696 {h : w103826.M.F} {e : ℝ}
    (hh : dist h (S.v133105 (w512847 p (v272779 k) (fun v => w501155 S.T j α (v642264 E₁ E₂ (v272779 k v)) E₂) Q)) ≤
      k * lo η lam * e) :
    dist (((k : ℝ≥0) * w170394 η lam)⁻¹ • h)
      (S.v133105 (S.T.w950745 j (α - 1 / k) (v642264 E₁ E₂ Q) ⊞₂ S.T.w950745 j (1 / k) E₂)) ≤
      e + 2 * η * √(v489123 η) / k := by
  have hlo : 0 < lo η lam := by linarith [hw.w406919]
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have w721472 : 0 ≤ v489123 η := by linarith [hw.w622578, hw.pos]
  refine (dist_triangle _ (S.v133105 (((k : ℝ≥0) * w170394 η lam)⁻¹ • w512847 p (v272779 k)
    (fun v => w501155 S.T j α (v642264 E₁ E₂ (v272779 k v)) E₂) Q)) _).trans (add_le_add ?_ ?_)
  · rw [w379801.w460046, w903466.v039638, NNReal.coe_inv, NNReal.coe_mul, w170394,
      Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact hh
  · rw [w379801.w739804]
    refine ((w376545 hw hj hk hkp hα hα' hE Q S.T).2).trans ?_
    have : √(2 * v489123 η) ≤ 2 * √(v489123 η) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt w721472]⟩
    rw [show 2 * η * √(v489123 η) = η * (2 * √(v489123 η)) by ring]
    have := hw.pos.le
    gcongr

theorem w682598 {W : w630197 p} (T : v298554 W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t)
    (hη : η ≤ 1 / √t) (hβ : β ≤ lo η lam * √(v489123 η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - w225675 (w501155 T j α (v642264 E₁ E₂ (v272779 k v)) E₂)| ≤ β)
    (hb : |b - w225675 (w512847 p (v272779 k) (fun v => w501155 T j α (v642264 E₁ E₂ (v272779 k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * v489123 η) := by
  obtain ⟨h₁, -⟩ := w376545 hw hj hk hkp hα hα' hE Q T
  set x := fun v : Fin k => w501155 T j α (v642264 E₁ E₂ (v272779 k v)) E₂
  have hk₀ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.w406919]
  have w721472 : 0 ≤ v489123 η := by linarith [hw.w622578, hw.pos]
  have hS := w100240 p (w224038 (w702044 p) p hkp) x Q
  have hsq := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₁ v
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v => w225675 (x v))
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ha v
  simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq hcs hsum
  have hab : |∑ v, a v - ∑ v, w225675 (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left hsum (by linarith))
  have hx : ∀ v, w225675 (x v) ≤ 2 * lo η lam * (√n * √(v489123 η)) := fun v => by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact w215590 T hj ⟨by linarith, hα'⟩ w721472 hlo (w926828 hE _) (w250976.1 hE).2.1
  have w512847 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hx v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w512847
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (j.zero_le.trans_lt hj)
  have key := w568453 (k := k) (l := lo η lam) (η := η) (by linarith) hlo
    (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn) (Real.sqrt_nonneg _) hη
    ((abs_nonneg _).trans hb) hβ (Finset.sum_nonneg fun v _ => w603083 _) w512847
  have hc := w381072 (w603083 _) hS hab hb (m := k * lo η lam * (v579514 η lam - lo η lam))
    (by nlinarith)
  rw [Real.sq_sqrt w721472] at key
  nlinarith [mul_le_mul_of_nonneg_left hw.len (by positivity : (0 : ℝ) ≤ k * lo η lam)]

end w357961.w534253.w357961.w080701.v645675
