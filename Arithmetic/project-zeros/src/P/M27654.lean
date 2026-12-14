module

public import P.M57646
public import P.M78848
import P.M93406
import P.M71103
import P.M48381

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace w357961
namespace w339620
open v746865 v747052.Sub Matrix v556251

theorem w277160 {T : v556251} {S n : T.tov747052.Sub Unit} (hS : T.v229830 S) (hn : n ∈ T.L Unit) :
    T.w605439 S n - T.tow738040.w907786 n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  refine le_of_tendsto ((w118141 hS hn).sub_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hP : T.w857491 (-φ) S ⊓ T.o.pow Unit = S := by
    simpa only [w033000 hS.1, w033000 w909028] using w421636.w116615 hS (neg_nonpos.2 hφ)
  obtain ⟨h1, e1⟩ := w388845 hS hn φ
  obtain ⟨h2, e2⟩ := w388845 hS w421636.w691356 φ
  rw [inf_comm, hP, w421636.w131284, w738040.w464316] at e2
  have h3 := T.w650781 T.o (n ⊔ S) (T.w857491 (-φ) S)
  rw [sup_assoc, sup_eq_right.2 (hP.symm.le.trans inf_le_left)] at h3
  have h4 := (w738040.w585891 ⟨_, h2⟩ ⟨_, h1⟩).trans_le (sub_le_self _ ENNReal.toReal_nonneg)
  simp only [v747052.Sub.w972527] at *
  have := ENNReal.toReal_mono (w421636.w008576 (w421636.w306537 (T.w455080 _ w421636.w691356) hn)
    ((T.w644840 le_sup_left).trans_ne ENNReal.zero_ne_top)) h3
  linarith
variable {A : v746865} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def w502884 (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.tov747052.Sub Unit :=
  (A.pl ℓ).T.w857491 (q * (R₀ - j)) ((A.pl ℓ).w893878 ((q : ℝ≥0) • y)).pt.1

theorem w576864 (q j : ℕ) : w502884 ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := by
  exact w366062 _ ((A.pl ℓ).w893878 _).pt.2
theorem w651949 (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.w605439 (A.w199037 ℓ S) (w502884 ℓ q y R₀ j) - (A.pl ℓ).T.tow738040.w907786 (w502884 ℓ q y R₀ j) =
      A.w689796 ℓ S ((A.pl ℓ).v885041 ((q : ℝ≥0) • y)) + q * ((1 - w322504.w553964 S) * (R₀ - j - y.v463997)) := by
  have hN := ((A.pl ℓ).w893878 ((q : ℝ≥0) • y)).pt.2
  have h := fun t => w933950 (A.w087250 ℓ S).1 hN (-t)
  have h0 := (A.pl ℓ).w023221 ((q : ℝ≥0) • y)
  simp only [neg_neg, w877358.w907786, w560912.w064075] at h h0
  rw [w502884, w689796, w877358.w261241, h, h, w823448 _ hN, h0, w560912.w064075, (A.w087250 ℓ S).2]
  push_cast [Fintype.card_unit]; ring
theorem w157543 (hy : A.w152852 y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ}
    (hw : u ^ (i - j) ∣ w) :
    (A.w199037 ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤
      w502884 ℓ (padicValInt ℓ u) y R₀ j := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  set q := padicValInt ℓ u
  have hq' : q ≠ 0 := by simp [q, padicValInt.eq_zero_iff, hu, hℓ, ℓ.2.ne_one]
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hq'
  have w573381 := ((padicValInt_dvd_iff_of_ne_one ℓ.2.ne_one (q * (i - j)) w).1
    ((pow_mul (ℓ : ℤ) q (i - j) ▸ pow_dvd_pow_of_dvd (padicValInt_dvd u) _).trans hw)).resolve_left
      hw0
  have hB := (A.w087250 ℓ (y.step (R₀ - i))).1.1
  have hN := (A.pl ℓ).T.w455080 _ ((A.pl ℓ).w893878 ((q : ℝ≥0) • y)).pt.2
  have h1 := ((A.pl ℓ).w255624 _ (hy.1.subset (Set.range_subset_iff.2 fun a =>
    ⟨_, (w560912.w927538 hq y a).symm⟩))).1 ⟨q * (R₀ - i), rfl⟩
  dsimp only at h1
  rw [w560912.w927538 hq, NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hq'),
    ← A.w922226] at h1
  rw [A.w282760 ℓ _ hB w hw0]
  refine (w884251 (s := q * (R₀ - j) + -(q * (R₀ - i))) ?_ hB).trans ?_
  · have := (Nat.cast_le (α := ℝ)).2 w573381; push_cast at this
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      (by exact_mod_cast le_tsub_add : (i : ℝ) ≤ (i - j : ℕ) + j)]
  · rw [w571527 _ _ hB, w502884]; exact (w369498 _ ((A.pl ℓ).T.w647272 _ _ hB) hN).2 h1
theorem w837321 {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x}
    (hx : x ∈ (A.w199037 ℓ (w904492.w264436 U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.w199037 ℓ (U j)).1 := by
  classical
  rw [w983020] at hx
  exact (w004256 (f := fun _ => j)).1 (w942522.1 hx j (Finset.mem_univ j))
theorem w209960 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.w199037 ℓ (v272779 (w837720 ℚ g) y R₀ e) = (A.w199037 ℓ (v010477 y R₀ e)).map (w904492.w741098 g e) := by
  have h : w904492.w741098 (adjugate g) e * w904492.w741098 g e = 1 := by
    rw [← w904492.w582074, mul_adjugate, hg, one_smul, w904492.w593872]
  rw [v272779, show w904492.w741098 (w837720 ℚ g) e = w837720 ℚ (w904492.w741098 g e) from
    (w904492.w902598 (Int.castRingHom ℚ) g e).symm]
  exact w104988 ℓ h _
variable (d : v622112 A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ}
  {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem w851229 (hΓ : A.v968609 Γ) (hy : A.w152852 y) (hz : A.w152852 z) (hR : w904492.w327685 z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ v272779 (w837720 ℚ g) y R₀ e)
    (top : w373349 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (w550236 Γ (w904492.w022620 z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * w904492.w741098 g e) j i)
    (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, w224881 z R₁ j * (R₀ - j - y.v463997) ≤
      A.w884184 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (w550236 Γ (w904492.w022620 z R₁)) := by
  set q := padicValInt ℓ u
  have h0 := ((A.pl ℓ).w453492 ((q : ℝ≥0) • y) 0).2.1
  have hX : (A.w199037 ℓ (w550236 Γ (w904492.w022620 z R₁))).map (fromCols r 1) ≤
      (A.w199037 ℓ (v010477 y R₀ e)).map (r * w904492.w741098 g e) ⊔ A.w199037 ℓ (w904492.w022620 z R₁) := by
    rw [w550236, A.w789482, w182493, v747052.Sub.v117787, ← v747052.Sub.v708928, ← w209960 ℓ hg]
    exact sup_le_sup_right (v747052.Sub.v146988 _ ((A.w199037 ℓ).mono le)) _
  have hs := ((A.pl ℓ).T.w957219 (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => w502884 ℓ q y R₀ j ⊔ A.w199037 ℓ (z.step (R₁ - j))) fun x hx j => by
      obtain ⟨a, ha, b, hb, rfl⟩ := v041526.1 (hX hx)
      obtain ⟨c, hc, rfl⟩ := v501117.1 ha
      exact v041526.2 ⟨_, w893910 j (w837321 ℓ hc) fun i => w157543 ℓ hy hu hℓ (dvd j i), _,
        w837321 ℓ hb j, rfl⟩).trans_eq (by rw [← w557385 ℓ, ← top])
  have hf := w892656 ℓ (d.summable (fromCols r 1) (w550236 Γ (w904492.w022620 z R₁))
    (w999643 hΓ (w739496 fun _ => hz.2 _)))
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun j _ =>
    w277160 (A.w087250 ℓ _).1 (w576864 ℓ _ _)).trans ((ENNReal.toReal_sum
    (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top hf hs))).symm.trans_le (ENNReal.toReal_mono hf hs)))
  rw [w877358.w832949 _ _ hz.1 _ h0, (w438137.2 hR).w266065 one_pos
    (fun S => (A.pl ℓ).T.w605439 ((A.pl ℓ).w199037 S) ((A.pl ℓ).v885041 ((q : ℝ≥0) • y)).pt.1)
    (by rw [w877358.w422231, w753899 ((A.pl ℓ).v885041 _).pt.2])
    (by rw [w877358.w557385, ← v747052.Sub.w972527 (A.pl ℓ).T.o, w034898 ((A.pl ℓ).v885041 _).pt.2]
        simpa [w877358.w907786] using h0) (r := R₁) (by simp), one_mul]
  simp only [mul_one]
  rw [w988747 R₁ fun a =>
      (A.pl ℓ).T.w605439 ((A.pl ℓ).w199037 (z.step a)) ((A.pl ℓ).v885041 ((q : ℝ≥0) • y)).pt.1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [w651949]
  simp only [w224881, w689796, A.w922226]
theorem w587118 (hΓ : A.v968609 Γ) (hy : A.w152852 y) (hz : A.w152852 z) (hR : w904492.w327685 z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ v272779 (w837720 ℚ g) y R₀ e)
    (top : w373349 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (w550236 Γ (w904492.w022620 z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * w904492.w741098 g e) j i) :
    A.w464261 u z y + Real.log u * ∑ j, w224881 z R₁ j * (R₀ - j - y.v463997) ≤ ∑ ℓ ∈ w473136 u, Real.log ℓ *
      A.w884184 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (w550236 Γ (w904492.w022620 z R₁)) := by
  rw [w706765 hu, ← w956688 hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [w087282, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (w851229 ℓ d hΓ hy hz hR hg le top (by exact_mod_cast hu) dvd
    (Int.natCast_dvd_natCast.2 ((w222257 hu).1 hℓ)))
    (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end w339620
end w357961
