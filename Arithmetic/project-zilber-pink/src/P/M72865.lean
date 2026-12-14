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
  · simp [w560912.w767154]
  · rw [w560912.w927538 hq, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hq)]

theorem w038783 (hz : (Set.range z.step).Finite) (q : ℝ≥0) (R i : ℝ) :
    v.T.w857491 (i * q) (v.w199037 (z.step (R - i))) ≤ v.T.w857491 (R * q) (v.w893878 (q • z)).pt.1 := by
  have hC : ∀ S, v.w199037 S ∈ v.T.C Unit := fun S => (v.pure S).1
  refine ((v556251.w369498 _ (hC _) (hC _)).2 (v.w199037.monotone (w314693 z q (R - i)))).trans ?_
  rw [show (i : ℝ) * q = R * q + -(q * (R - i)) by ring, v556251.w571527 _ _ (hC _)]
  exact (v556251.w369498 _ (v.T.w647272 _ _ (hC _)) (v.T.w455080 Unit (v.w893878 (q • z)).pt.2)).2
    ((v.w255624 (q • z) (w560912.w534226 hz q)).1 ⟨q * (R - i), rfl⟩)

theorem w059901 {S : v.T.Sub Unit} (hS : v.T.v229830 S) (z : w560912 𝔏) (q : ℝ≥0) (R : ℝ) :
    (R - z.v463997) * q * v.T.v857391 S - (v.T.rel S (v.T.w857491 (R * q) (v.w893878 (q • z)).pt.1)).toReal ≤
      v.T.w605439 S (v.v885041 (q • z)).pt.1 := by
  set 𝔫 := v.T.w857491 (R * q) (v.w893878 (q • z)).pt.1
  have hL : 𝔫 ∈ v.T.L Unit := v556251.w366062 _ (v.w893878 (q • z)).pt.2
  have h := v556251.w677473 (φ := 0) (X := S ⊓ 𝔫) hS hL
    (by rw [v747052.Sub.w972527]; exact inf_le_right) (by rw [neg_zero, v556251.w033000 hS.1]; exact inf_le_left)
    (by rw [w924590.w961613]; exact w421636.w306537 hS.1 hL)
  rw [w421636.w969105 inf_le_left, w924590.w961613] at h
  rw [w877358.w261241, w560912.w064075, show v.T.w857491 _ _ = v.T.w857491 (-((R - z.v463997) * q)) 𝔫 by
    rw [← v556251.w571527 _ _ (v.T.w455080 Unit (v.w893878 (q • z)).pt.2)]; ring_nf, v556251.w933950 hS hL]
  linarith
end w877358

variable {A : v746865} (d : v622112 A) {k : ℕ} (E : w494126 A k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}

theorem w239019 (e n : ℕ) : w373349 (trunc ℤ n e) (E.w915440 e) ≤ (E.w629235 e).w324956 1 n := by
  unfold w373349 w904492.w657597.w324956
  rw [w791793]
  refine le_trans ?_ (le_iSup _ e)
  rw [w904492.w593872, v747052.Sub.w814341]
  exact v747052.Sub.v750146.2 ((E.w194391 le_rfl).trans (v747052.Sub.v870348 _ _))

theorem w371211 (h : E.w932892 (u, 1)) (e : ℕ) : w322504.w553964 (w373349 (ev u e) (E.w915440 e)) = E.w687699 e := by
  unfold w373349; rw [w408247]; exact E.w371211 h e

include d in
theorem w661151 (h₀ : E.w932892 (0, 1)) (hu : u ≠ 0) (hoff : E.w932892 (u, 1)) (fin : A.w152852 z) (hz : w327685 z R)
    (e : ℕ) : padicValInt ℓ u * ((E.w629235 e).w625229 1 z R - z.v463997 * E.w687699 e) -
      2 * R * A.w884184 ℓ (ev 0 e) (E.w915440 e) ≤
      A.w689796 ℓ (w373349 (ev u e) (E.w915440 e)) ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  set q : ℝ≥0 := (padicValInt ℓ u : ℝ≥0)
  have hqr : (q : ℝ) = (padicValInt ℓ u : ℝ) := NNReal.coe_natCast _
  set U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have key := w932121 (n := 2 * R) (U := U)
    (𝔫 := (A.pl ℓ).T.w857491 (R * q) ((A.pl ℓ).w893878 (q • z)).pt.1) ℓ hu
    (fun i j hij => z.anti (sub_le_sub_left (Nat.cast_le.2 hij) _))
    (by simp only [U]; rw [← hz.2.1]; congr 1; push_cast; ring)
    (fun i => by rw [v746865.w922226, ← hqr]; exact w038783 (A.pl ℓ) fin.1 q R i)
    (by rw [w371211 E hoff e, w371211 E (u := 0) (by exact_mod_cast h₀) e])
    (w239019 E e _) (by unfold w373349; rw [w325762]; exact w904492.w657597.w871760 _ (by simp) _ _)
  have w240723 : A.w546686 ℓ (ev 0 e) (E.w915440 e) ≠ ∞ :=
    v746865.w892656 ℓ (d.summable _ _ (v746865.w797744 E.tov999155 E.fin e))
  have hfin := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top (2 * R)) w240723,
    ENNReal.ofReal_ne_top (r := padicValInt ℓ u * w322504.w553964 ((E.w629235 e).w324956 1 (2 * R)))⟩
  have w688553 := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfin (le_self_add.trans key)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) w240723) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 _)),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 _)),
    ENNReal.toReal_natCast, v746865.w922226, w904492.w657597.w476950 _ (by simp), w904492.v999155.w541162,
    ← hqr] at w688553
  have hb := w059901 (A.pl ℓ) ((A.pl ℓ).pure (w373349 (ev u e) (E.w915440 e))) z q R
  rw [(A.pl ℓ).w324993, w322504.w230914, w371211 E hoff] at hb
  have hcon : w022620 z R = w264436 fun j : Fin (2 * R) => U j := rfl
  change _ ≤ (A.pl ℓ).T.w605439 (A.w199037 ℓ (w373349 (ev u e) (E.w915440 e))) ((A.pl ℓ).v885041 (q • z)).pt.1
  rw [v746865.w922226, w904492.w657597.w625229, hcon, w904492.v999155.w541162, v746865.w868590, ← hqr]
  push_cast at w688553 hb ⊢
  linarith

theorem w104825 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, f (E.v498322 i) =
    ∑ e ∈ Finset.range (2 * E.w492462), f (e + 1) := by
  refine Finset.sum_bij' (fun i _ => (E.w492462 - i).toNat) (fun e _ => (E.w492462 : ℤ) - e)
    ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢
  all_goals first | omega | (simp only [w904492.v999155.v498322, Int.ceil_intCast]; congr 1; omega)

theorem w772897 : ∑ e ∈ Finset.range (2 * E.w492462), E.w687699 (e + 1) = E.w492462 + ∑ v, (E.z v).v463997 := by
  have h0 : w322504.w553964 (E.w915440 0) = 0 :=
    le_antisymm ((w322504.w168669 le_top).trans (by simp [w322504.w038050])) (w322504.w847496 _)
  have hl := E.w872725 0
  rw [zero_add] at hl
  refine (Finset.sum_range_sub (fun e => w322504.w553964 (E.w915440 e)) _).trans ?_
  simpa [h0, A.mass, Finset.sum_add_distrib, show E.w492462 = ∑ v, E.R v from rfl, add_comm] using hl

theorem w207766 (z : A.M.F) (R : ℕ) : (E.w629235 0).w625229 1 z R = 0 := by
  have hrk : (E.w629235 0).v857391 = 0 := by simp [w904492.v999155.w541162, w904492.v999155.w687699]
  have w560890 := (E.w629235 0).w476950 (g := 1) (by simp) (2 * R)
  simp only [w904492.w657597.w625229, hrk, mul_zero, sub_zero] at w560890 ⊢
  exact le_antisymm ((w322504.w168669 inf_le_left).trans w560890.le) (w322504.w847496 _)

theorem w745154 (hz : w327685 z R) {e : ℕ} (he : 2 * E.w492462 < e) : (E.w629235 e).w625229 1 z R = z.v463997 := by
  have hb : E.w629235 e = w904492.w657597.const ⊤ := by
    unfold w904492.v999155.w629235 w904492.w657597.const
    congr 1
    funext e'
    rw [E.w421981 he, w904492.w800802]
  rw [hb, w904492.w657597.w625229, w904492.w657597.w494597 _ (by simp), w904492.w657597.w729159, w904492.w800802, top_inf_eq,
    w904492.w022620, w904492.w918782, Fin.sum_univ_eq_sum_range (fun i => w322504.w553964 (z.step ((R : ℝ) - i))),
    ← hz.w499633]
  simp [w322504.v296260]

theorem w903050 (hz : w327685 z R) : (E.h A.mass).w625229 1 z R =
    ∑ e ∈ Finset.range (2 * E.w492462), (E.w629235 (e + 1)).w625229 1 z R - E.w492462 * z.v463997 := by
  set c : ℕ → ℝ := fun e => (E.w629235 e).w625229 1 z R with hc
  have hae : (fun a : ℝ => c (E.v498322 a) - if a < 0 then z.v463997 else 0) =ᵐ[volume]
      fun a => c (E.v498322 a) - if a ≤ 0 then z.v463997 else 0 := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    simp [lt_iff_le_and_ne, show a ≠ 0 from ha]
  rw [show (E.h A.mass).w625229 1 z R = ∫ a, c (E.v498322 a) - if a ≤ 0 then z.v463997 else 0 from
    integral_congr_ae hae, w095602 one_pos (r := E.w492462)]
  · have hneg : Finset.filter (fun i : ℤ => (i : ℝ) ≤ 0) (Finset.Ioc (-(E.w492462 : ℤ)) E.w492462) =
        Finset.Ioc (-(E.w492462 : ℤ)) 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]; omega
    simp only [mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite, hneg, Int.card_Ioc,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, w104825 E c]
    simp [hc]
  · intro a
    simp only [div_one, one_mul, w904492.v999155.v498322, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_le,
      Int.cast_zero]
  · intro a ha
    have hidx : 2 * E.w492462 < E.v498322 a := by
      have : ⌈a⌉ ≤ -(E.w492462 : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
      simp only [w904492.v999155.v498322]; omega
    simp [hc, w745154 E hz hidx, show a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.w492462]]
  · intro a ha
    have hidx : E.v498322 a = 0 := by
      have : (E.w492462 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; linarith)
      simp only [w904492.v999155.v498322]; omega
    simp [hc, hidx, w207766, show ¬ a ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) E.w492462]]

include d in
theorem w123694 (h₀ : E.w932892 (0, 1)) (hu : u ≠ 0) (hoff : E.w932892 (u, 1)) (fin : A.w152852 z) (hz : w327685 z R) :
    padicValInt ℓ u * ((E.h A.mass).w625229 1 z R - z.v463997 * ∑ v, (E.z v).v463997) -
      2 * R * ∑ e ∈ Finset.range (2 * E.w492462), A.w884184 ℓ (ev 0 (e + 1)) (E.w915440 (e + 1)) ≤
      (A.pl ℓ).b (E.v892529 (u, 1)) ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z)) := by
  have hI : w327685 (E.v892529 (u, 1)) E.w492462 := E.w775319 hoff ▸ E.w093978 hoff.1
  rw [v746865.w308600 ℓ hI _ (((A.pl ℓ).w453492 _ z).2.1)]
  have w424931 : ∀ i : ℤ, (E.v892529 (u, 1)).step i = w373349 (ev u (E.v498322 i)) (E.w915440 (E.v498322 i)) :=
    fun i => by rw [E.w542641 hoff, w373349, w408247]
  simp only [w424931]
  rw [w104825 E fun e => A.w689796 ℓ (w373349 (ev u e) (E.w915440 e)) ((A.pl ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))]
  refine (le_of_eq ?_).trans (Finset.sum_le_sum fun e _ => w661151 d E ℓ h₀ hu hoff fin hz (e + 1))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, w772897, w903050 E hz]
  ring

end w357961.w645948
