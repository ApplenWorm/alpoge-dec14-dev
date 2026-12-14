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
  have ho : T.o ∈ T.L Unit := w421636.w691356
  have lim := (w118141 hS hn).sub (w118141 hS ho)
  rw [w362334 hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨w607361, hnφ⟩ := w388845 hS hn φ
  obtain ⟨w563586, w436574⟩ := w388845 hS ho φ
  have le : S ≤ T.w857491 (-φ) S := (w033000 hS.1).ge.trans (w884251 (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.w650781 T.o (n ⊔ S) (T.w857491 (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (w421636.w306537 (T.w455080 _ ho)
    ((w440715 ((T.C _).sup_mem (T.w455080 _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.w895721 _ le_sup_left)))) h₁
  have h₃ := w629995 w563586 w607361
  have h₄ : 0 ≤ (T.rel (n ⊔ T.w857491 (-φ) S) (T.o ⊔ T.w857491 (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, w436574, w738040.w464316]
  simp only [v498322, v747052.Sub.w972527] at h₃ ⊢
  linarith

variable {A : v746865} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def w502884 (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.tov747052.Sub Unit :=
  (A.pl ℓ).T.w857491 (q * (R₀ - j)) ((A.pl ℓ).w893878 ((q : ℝ≥0) • y)).pt.1

theorem w576864 (q j : ℕ) : w502884 ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := w366062 _ ((A.pl ℓ).w893878 _).pt.2

theorem w651949 (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.w605439 (A.w199037 ℓ S) (w502884 ℓ q y R₀ j) - (A.pl ℓ).T.tow738040.w907786 (w502884 ℓ q y R₀ j) =
      A.w689796 ℓ S ((A.pl ℓ).v885041 ((q : ℝ≥0) • y)) + q * ((1 - w322504.w553964 S) * (R₀ - j - y.v463997)) := by
  have hν := ((A.pl ℓ).v885041 ((q : ℝ≥0) • y)).pt.2
  have e : w502884 ℓ q y R₀ j = (A.pl ℓ).T.w857491 (-(-(q * (R₀ - j - y.v463997)))) ((A.pl ℓ).v885041 ((q : ℝ≥0) • y)).pt.1 := by
    rw [w877358.w261241, ← w571527 _ _ ((A.pl ℓ).T.w455080 _ ((A.pl ℓ).w893878 _).pt.2), w560912.w064075, w502884]
    congr 1
    push_cast
    ring
  have w907786 : (A.pl ℓ).T.tow738040.w907786 ((A.pl ℓ).v885041 ((q : ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).w453492 _ y).2.1
  rw [e, w933950 (A.w087250 ℓ S).1 hν, w823448 _ hν, w907786, (A.w087250 ℓ S).2, w689796, Fintype.card_unit]
  push_cast
  ring

theorem w157543 (hy : A.w152852 y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ} (hw : u ^ (i - j) ∣ w) :
    (A.w199037 ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤ w502884 ℓ (padicValInt ℓ u) y R₀ j := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀ : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.w087250 ℓ (y.step (R₀ - i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val : padicValInt ℓ (u ^ (i - j)) = (i - j) * q := by
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow, hq, padicValInt]
  have h₂ : (q : ℝ) * (R₀ - j) + -(q * (R₀ - i)) ≤ ((i - j) * q : ℕ) := by
    have : (i : ℝ) ≤ (i - j : ℕ) + j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).w255624 _ (hy.smul q).1).1 ⟨q * (R₀ - i), rfl⟩
  simp only [w560912.w927538 hq₀, NNReal.coe_natCast, ← A.w922226] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (w605169 _ _ _).trans (le_trans ?_
    ((w369498 _ ((A.pl ℓ).T.w647272 _ _ hC) ((A.pl ℓ).T.w455080 _ ((A.pl ℓ).w893878 _).pt.2)).2 h₃))
  rw [← w571527 _ _ hC, A.w282760 ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact w884251 h₂ hC

theorem w837321 {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x} (hx : x ∈ (A.w199037 ℓ (w904492.w264436 U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.w199037 ℓ (U j)).1 := by
  rw [w983020] at hx
  exact w004256.1 (w942522.1 hx j (Finset.mem_univ j))

theorem w209960 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.w199037 ℓ (v272779 (w837720 ℚ g) y R₀ e) = (A.w199037 ℓ (v010477 y R₀ e)).map (w904492.w741098 g e) := by
  have split : w904492.w741098 g.adjugate e * w904492.w741098 g e = 1 := by
    rw [← w904492.w582074, mul_adjugate, hg, one_smul, w904492.w593872]
  rw [← w104988 ℓ split, v272779]
  exact congrArg (fun t => A.w199037 ℓ (v747052.Sub.map t _)) (w904492.w902598 (Int.castRingHom ℚ) g e).symm

variable (d : v622112 A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ} {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem w851229 (hΓ : A.v968609 Γ) (hy : A.w152852 y) (hz : A.w152852 z) (hR : w904492.w327685 z R₁) (hg : g.det = 1)
    (le : Γ ≤ v272779 (w837720 ℚ g) y R₀ e)
    (top : w373349 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (w550236 Γ (w904492.w022620 z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * w904492.w741098 g e) j i) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, w224881 z R₁ j * (R₀ - j - y.v463997) ≤
      A.w884184 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (w550236 Γ (w904492.w022620 z R₁)) := by
  have fin := w892656 ℓ (d.summable (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) _
    (w999643 hΓ (w739496 fun j : Fin (2 * R₁) => hz.2 (R₁ - j))))
  have image : (A.w199037 ℓ Γ).map r ≤ (A.w199037 ℓ (v010477 y R₀ e)).map (r * w904492.w741098 g e) := by
    rw [← v747052.Sub.v708928, ← w209960 ℓ hg]
    exact v146988 r ((A.w199037 ℓ).mono le)
  have coords := (A.pl ℓ).T.w957219 (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => w502884 ℓ (padicValInt ℓ u) y R₀ j ⊔ A.w199037 ℓ (z.step (R₁ - j)))
    (X := (A.w199037 ℓ Γ).map r ⊔ A.w199037 ℓ (w904492.w022620 z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := v041526.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact v041526.2 ⟨_, w893910 j (w837321 ℓ hc) fun i => w157543 ℓ hy hu hℓ (dvd j i), _,
        w837321 ℓ hs j, rfl⟩
  have tau : A.w546686 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (w550236 Γ (w904492.w022620 z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.w199037 ℓ Γ).map r ⊔ A.w199037 ℓ (w904492.w022620 z R₁)) := by
    rw [w546686, show v747052.Sub.map _ _ = _ from top, w557385, A.w789482, w182493, v747052.Sub.v117787]
  rw [← tau] at coords
  rw [w308600 ℓ hR _ ((A.pl ℓ).w453492 _ y).2.1, w988747 R₁ fun a => A.w689796 ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (w651949 ℓ _ j _).ge.trans
    (w277160 (A.w087250 ℓ _).1 (w576864 ℓ _ _))

theorem w587118 (hΓ : A.v968609 Γ) (hy : A.w152852 y) (hz : A.w152852 z) (hR : w904492.w327685 z R₁) (hg : g.det = 1)
    (le : Γ ≤ v272779 (w837720 ℚ g) y R₀ e)
    (top : w373349 (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (w550236 Γ (w904492.w022620 z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * w904492.w741098 g e) j i) :
    A.w464261 u z y + Real.log u * ∑ j, w224881 z R₁ j * (R₀ - j - y.v463997) ≤ ∑ ℓ ∈ w473136 u, Real.log ℓ *
      A.w884184 ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (w550236 Γ (w904492.w022620 z R₁)) := by
  rw [w706765 hu, ← w956688 hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [w087282, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (w851229 ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((w222257 hu).1 hℓ))) (Real.log_natCast_nonneg _)

end w339620
end w357961
