module

public import P.M54562
public import P.M54162
import P.M93406
import P.M71103
import P.M07387
import P.M65838

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace w357961.w645948
open v747052 v747052.Sub v556251 w904492 v746865 w903466

section w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) {z : w560912 𝔏}

theorem w314693 (z : w560912 𝔏) (q : ℝ≥0) (a : ℝ) : z.step a ≤ (q • z).step (q * a) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [w903466.zero_smul', NNReal.coe_zero, zero_mul, w560912.w767154, ite_eq_left le_rfl]
    exact le_top
  · rw [w560912.w927538 hq, mul_div_cancel_left₀ a (NNReal.coe_ne_zero.2 hq)]

theorem w038783 (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.w857491 (i * q) (v.w199037 (z.step (R - i))) ≤ v.T.w857491 (R * q) (v.w893878 (q • z)).pt.1 := by
  have mem : ∀ S, v.w199037 S ∈ v.T.C Unit := fun S => (v.pure S).1
  have h := (v.w255624 _ (w560912.w534226 hz q)).1 ⟨q * (R - i), rfl⟩
  rw [show i * q = R * q + -(q * (R - i)) by ring, w571527 _ _ (mem _),
    w369498 _ (v.T.w647272 _ _ (mem _)) (v.T.w455080 _ (v.w893878 (q • z)).pt.2)]
  exact ((w369498 _ (mem _) (mem _)).2 (v.w199037.mono (w314693 z q _))).trans h

theorem w059901 {S : v.T.Sub Unit} (hS : v.T.v229830 S) (z : w560912 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.v463997) * q * v.T.v857391 S - (v.T.rel S (v.T.w857491 (R * q) (v.w893878 (q • z)).pt.1)).toReal ≤
      v.T.w605439 S (v.v885041 (q • z)).pt.1 := by
  have hL := (v.w893878 (q • z)).pt.2
  have w577662 := w366062 (R * q) hL
  have h := w677473 hS w577662 (φ := 0) (X := S ⊓ v.T.w857491 (R * q) (v.w893878 (q • z)).pt.1)
    (inf_le_right.trans_eq (v556251.w972527 _).symm) (by rw [neg_zero, w033000 hS.1]; exact inf_le_left)
    (by rw [v.T.w961613]; exact w421636.w306537 hS.1 w577662)
  rw [w421636.w969105 inf_le_left, v.T.w961613] at h
  rw [v.w261241, w560912.w064075, show q * z.v463997 = -((R - z.v463997) * q) + R * q by ring, w571527 _ _ (v.T.w455080 _ hL),
    w933950 hS w577662]
  linarith
end w877358

variable {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem w239019 (e n : ℕ) : w373349 (trunc ℤ n e) (E.w915440 e) ≤ (E.w629235 e).w324956 1 n := by
  refine le_iSup_of_le e ?_
  rw [w593872, w814341, w373349, w791793]
  exact v146988 _ (E.w194391 le_rfl)

theorem w371211 (h : E.w932892 (u, 1)) (e : ℕ) : w322504.w553964 (w373349 (ev u e) (E.w915440 e)) = E.w687699 e := by
  rw [w373349, w408247]
  exact E.w371211 h e

include d in
theorem w661151 (h₀ : E.w932892 (0, 1)) (hu : u ≠ 0) (hoff : E.w932892 (u, 1)) (fin : A.w152852 z) (hz : w327685 z R)
    (e : ℕ) : padicValInt ℓ u * ((E.w629235 e).w625229 1 z R - z.v463997 * E.w687699 e) -
      2 * R * A.w884184 ℓ (ev 0 e) (E.w915440 e) ≤
      A.w689796 ℓ (w373349 (ev u e) (E.w915440 e)) ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have det : (1 : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by simp
  have key := w932121 ℓ hu (n := 2 * R) (U := fun i => z.step (R - i))
    (fun i j h => z.anti (sub_le_sub_left (Nat.cast_le.2 h) _))
    (by rw [← hz.2.1]; congr 1; push_cast; ring)
    (𝔫 := (A.pl ℓ).T.w857491 (R * (padicValInt ℓ u : ℝ≥0)) ((A.pl ℓ).w893878 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1)
    (fun i => by rw [A.w922226]; exact w038783 (A.pl ℓ) fin.1 (padicValInt ℓ u) R i)
    (Γ := E.w915440 e) (by rw [w371211 E hoff, w371211 E (by exact_mod_cast h₀)]) (w239019 E e _)
    (by rw [w373349, w325762]; exact (E.w629235 e).w871760 det _ _)
  have w958772 := w892656 ℓ (d.summable (ev 0 e) _ (w797744 E.tov999155 E.fin e))
  have pos : ∀ {n : ℕ} (S : A.M.Sub (Fin n)), 0 ≤ padicValInt ℓ u * w322504.w553964 S := fun S =>
    mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 S)
  have w020107 := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) w958772,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * w322504.w553964 ((E.w629235 e).w324956 1 (2 * R)))⟩
  have w415429 := ENNReal.toReal_mono w020107 key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top w020107 (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.add_ne_top.1 w020107).1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (pos _),
    ENNReal.toReal_ofReal (pos _), ENNReal.toReal_mul, ENNReal.toReal_natCast, ← w868590, w657597.w476950 _ det,
    E.w541162] at w415429
  have low := w059901 (A.pl ℓ) (A.w087250 ℓ (w373349 (ev u e) (E.w915440 e))).1 z (padicValInt ℓ u) R
  rw [(A.w087250 ℓ _).2, w371211 E hoff] at low
  rw [w657597.w625229, w022620, E.w541162, w689796]
  push_cast at w415429 low
  linarith

theorem w104825 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, f (E.v498322 i) =
    ∑ e ∈ Finset.range (2 * E.w492462), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.w492462 - i).toNat) (fun e => E.w492462 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, v999155.v498322, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem w772897 : ∑ e ∈ Finset.range (2 * E.w492462), E.w687699 (e + 1) = E.w492462 + ∑ v, (E.z v).v463997 := by
  have w865349 := E.w872725 0
  have zero : w322504.w553964 (E.w915440 0) = 0 := by rw [w791961 (E.w915440 0) ⊥, w322504.w629957]
  rw [zero_add (2 * E.w492462)] at w865349
  refine (Finset.sum_range_sub (fun e => w322504.w553964 (E.w915440 e)) _).trans ?_
  rw [zero, w865349, A.mass, Finset.sum_add_distrib]
  simp [v999155.w492462, add_comm]

theorem w207766 (z : A.M.F) (R : ℕ) : (E.w629235 0).w625229 1 z R = 0 := by
  have e : E.w629235 0 = w657597.const ⊥ := w657597.ext (funext fun e' => (E.w561718 e').trans (w657597.w068711 e').symm)
  rw [e, w657597.w625229, w657597.w494597 _ (by simp), w657597.w729159, w738055, bot_inf_eq, w322504.w629957, w322504.w629957,
    mul_zero, sub_zero]

theorem w745154 (hz : w327685 z R) {e : ℕ} (he : 2 * E.w492462 < e) : (E.w629235 e).w625229 1 z R = z.v463997 := by
  have top : E.w629235 e = w657597.const ⊤ := w657597.ext (funext fun e' => (E.w421981 he e').trans (w657597.w951173 e').symm)
  rw [top, w657597.w625229, w657597.w494597 _ (by simp), w657597.w729159, w800802, top_inf_eq, w022620, w918782,
    Fin.sum_univ_eq_sum_range fun i => w322504.w553964 (z.step (R - i)), ← hz.w499633, w322504.v296260, add_sub_cancel_right]

theorem w903050 (hz : w327685 z R) : (E.h A.mass).w625229 1 z R =
    ∑ e ∈ Finset.range (2 * E.w492462), (E.w629235 (e + 1)).w625229 1 z R - E.w492462 * z.v463997 := by
  have ae : (fun a : ℝ => (E.w629235 (E.v498322 a)).w625229 1 z R - if a < 0 then z.v463997 else 0) =ᵐ[volume]
      fun a => (E.w629235 (E.v498322 a)).w625229 1 z R - if a ≤ 0 then z.v463997 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, (if (i : ℝ) ≤ 0 then z.v463997 else 0) = E.w492462 * z.v463997 := by
    have : (Finset.Ioc (-(E.w492462 : ℤ)) E.w492462).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.w492462 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [w095602 one_pos (r := E.w492462) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, w104825 E fun e => (E.w629235 e).w625229 1 z R]
  · simp only [div_one, one_mul, v999155.v498322, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.w492462 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [w745154 E hz (by rw [v999155.v498322]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.w492462 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.v498322 a = 0 by rw [v999155.v498322]; omega, w207766,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

include d in
theorem w123694 (h₀ : E.w932892 (0, 1)) (hu : u ≠ 0) (hoff : E.w932892 (u, 1)) (fin : A.w152852 z) (hz : w327685 z R) :
    padicValInt ℓ u * ((E.h A.mass).w625229 1 z R - z.v463997 * ∑ v, (E.z v).v463997) -
      2 * R * ∑ e ∈ Finset.range (2 * E.w492462), A.w884184 ℓ (ev 0 (e + 1)) (E.w915440 (e + 1)) ≤
      (A.pl ℓ).b (E.v892529 (u, 1)) ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have w501155 := E.w093978 hoff.1
  rw [E.w775319 hoff] at w501155
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.w492462)) =>
    w661151 d E ℓ h₀ hu hoff fin hz (e + 1)
  rw [w308600 ℓ w501155 _ ((A.pl ℓ).w453492 _ 0).2.1]
  simp only [E.w542641 hoff, ← w408247]
  rw [w104825 E fun e => A.w689796 ℓ (w373349 (ev u e) (E.w915440 e)) _, w903050 E hz]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, w772897]
  ring

end w357961.w645948
