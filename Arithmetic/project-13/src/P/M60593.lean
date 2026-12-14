import P.M29951
import P.M65838
import P.M34102
import P.M13400
import P.M55892
import P.M07097
import P.M88122

section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w733280

variable (A : v166225) {k : ℕ} (E : A.B.w494126 k)

theorem w740316 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.w689796 ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [w585747.w689796, A.B.w922226, (A.v132842 ℓ).w422231, v556251.w753899 n.pt.2]

theorem w349116 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.v132842 ℓ).w907786 n = 0) :
    A.B.w689796 ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := v556251.w034898 (ι := Unit) n.pt.2
  rw [v556251.w972527] at top
  rw [w585747.w689796, A.B.w922226, (A.v132842 ℓ).w557385, top]
  exact mul_eq_zero_of_right _ hn

theorem w308600 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : w327685 y R) {n : A.X ℓ}
    (hn : (A.v132842 ℓ).w907786 n = 0) :
    (A.v132842 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.w689796 ℓ (y.step i) n := by
  rw [(A.v132842 ℓ).w832949 y ((w438137.2 hy).v328050 one_pos) n hn]
  simp only [← A.B.w922226]
  exact hy.w266065 (fun S => A.B.w689796 ℓ S n) (w740316 A ℓ n) (w349116 A ℓ hn)

theorem w627213 (u : ℤ) (e : ℕ) : w837720 A.F (w645948.ev u e) = w781849 ((u : A.F), 1) e := by
  ext r i
  simp [w781849]

theorem w104825 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, f (E.v498322 i) =
    ∑ e ∈ Finset.range (2 * E.w492462), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.w492462 - i).toNat) (fun e => E.w492462 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, v999155.v498322, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem w772897 : ∑ e ∈ Finset.range (2 * E.w492462), E.w687699 (e + 1) = E.w492462 + ∑ v, (E.z v).v463997 := by
  have w865349 := E.w872725 0
  have zero : w322504.w553964 (E.w915440 0) = 0 := by rw [v747052.Sub.w791961 (E.w915440 0) ⊥, w322504.w629957]
  rw [zero_add (2 * E.w492462)] at w865349
  refine (Finset.sum_range_sub (fun e => w322504.w553964 (E.w915440 e)) _).trans ?_
  rw [zero, w865349, A.v296260, Finset.sum_add_distrib]
  simp [v999155.w492462, add_comm]

theorem w207766 (z : A.M.F) (R : ℕ) : (E.w629235 0).w625229 1 z R = 0 := by
  have e : E.w629235 0 = w657597.const ⊥ := w657597.ext
      (funext fun e' => (E.w561718 e').trans (w657597.w068711 e').symm)
  rw [e, w657597.w625229, w657597.w494597 _ (by simp), w657597.w729159, w738055, bot_inf_eq, w322504.w629957,
      w322504.w629957,
    mul_zero, sub_zero]

theorem w745154 {z : A.M.F} {R : ℕ} (hz : w327685 z R) {e : ℕ} (he : 2 * E.w492462 < e) :
    (E.w629235 e).w625229 1 z R = z.v463997 := by
  have top : E.w629235 e = w657597.const ⊤ := w657597.ext
      (funext fun e' => (E.w421981 he e').trans (w657597.w951173 e').symm)
  rw [top, w657597.w625229, w657597.w494597 _ (by simp), w657597.w729159, w800802, top_inf_eq, w022620, w918782,
    Fin.sum_univ_eq_sum_range fun i => w322504.w553964 (z.step (R - i)), ← hz.w499633, w322504.v296260,
        add_sub_cancel_right]

theorem w903050 {z : A.M.F} {R : ℕ} (hz : w327685 z R) : (E.h A.v296260).w625229 1 z R =
    ∑ e ∈ Finset.range (2 * E.w492462), (E.w629235 (e + 1)).w625229 1 z R - E.w492462 * z.v463997 := by
  have ae : (fun a : ℝ => (E.w629235 (E.v498322 a)).w625229 1 z R - if a < 0 then z.v463997 else 0) =ᵐ[volume]
      fun a => (E.w629235 (E.v498322 a)).w625229 1 z R - if a ≤ 0 then z.v463997 else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.w492462 : ℤ)) E.w492462, (if (i : ℝ) ≤ 0 then z.v463997 else 0) =
      E.w492462 * z.v463997 := by
    have : (Finset.Ioc (-(E.w492462 : ℤ)) E.w492462).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.w492462 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [w095602 one_pos (r := E.w492462) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, w104825 A E fun e => (E.w629235 e).w625229 1 z R]
  · simp only [div_one, one_mul, v999155.v498322, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.w492462 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [w745154 A E hz (by rw [v999155.v498322]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.w492462 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.v498322 a = 0 by rw [v999155.v498322]; omega, w207766,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end w733280

open w733280 in
theorem w050896 (h : w860690) : w733280 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have w501155 := E.w093978 hoff.1
  rw [E.w775319 hoff] at w501155
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.w492462)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [w308600 A ℓ w501155 ((A.v132842 ℓ).w453492 _ 0).2.1]
  simp only [E.w542641 hoff, ← w627213]
  rw [w104825 A E fun e => A.B.w689796 ℓ ((E.w915440 e).map (w837720 A.F (w645948.ev u e))) _,
      w903050 A E hz, w574944]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    w772897 A E]
  ring

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w904492 w903466 w357961.v747052.Sub w439130.w906888

theorem w268256 : w250124 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : w110438 g = (s, 1) := by simp [hg, w110438]
  have idx : E.v498322 ((E.w492462 : ℝ) - j) = j + 1 := by
    rw [v999155.v498322, show ((E.w492462 : ℝ) - j : ℝ) =
        ((E.w492462 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have w324956 := v522024.w854636 E.tov999155 hk det (pt ▸ hs) ((E.w492462 : ℝ) - j) (j + 1)
  rw [pt, E.w775319 hs, show E.v565840.step ((E.w492462 : ℝ) - j) =
      E.w629235 (j + 1) from congrArg E.w629235 idx] at w324956
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.w915440 (j + 1)).v663963 (w741098 g (j + 1)) ≤ (E.w629235 (j + 1)).w324956 g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, v747052.Sub.v117787]; exact v698166 _ (E.w194391 le_rfl))
  have unit := (w879700 det (j + 1)).isUnit
  have back : E.w915440 (j + 1) = ((E.w915440 (j + 1)).v663963 (w741098 g (j + 1))).map
      (w741098 g (j + 1)) := by
    rw [w922803 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), v915491,
      Matrix.mul_nonsing_inv _ unit, w814341]
  refine back.le.trans (v146988 _ ((low.trans w324956).trans (w096462 fun i => w560912.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w539729

theorem w378541 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem w906252 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem w556850 {R : Type} [CommRing R] (a : R) (e : ℕ) :
    w904492.w781849 (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • w904492.v724479 R e i := by
  ext x c
  simp [w904492.w781849, w904492.v724479, Matrix.sum_apply, Fin.val_inj]

theorem w874540 {K : Type} [Field K] {M : w322504.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (w904492.w264436 V).map (w904492.v724479 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (w904492.w380618 V x).1 hx i
  convert hx' using 1
  funext k
  simp [w830422, w904492.v724479, Fin.val_inj]

variable (A : v166225) (ℓ : Nat.Primes)

theorem w296820 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.v129527) {S S' : (A.v132842 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem w548138 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.v129527) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.w199037 ℓ S) ≤ (A.v132842 ℓ).T.o := by
  refine (A.B.w432884 ℓ t S).trans ?_
  rw [← (A.v132842 ℓ).w557385, ← A.B.w922226]
  exact (A.B.w199037 ℓ).mono le_top

theorem w881688 (a : A.v129527) (V : A.M.Sub Unit) :
    V.map (v341367 (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : v089970 A.M.W (v341367 (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [w830422]
  rw [e]
  exact V.1.smul_mem _ hx

end w539729

open w539729 in
theorem w578580 : ∀ (h : w250124), w539729 := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.v892529 ((s : A.F), 1)).step ((E.w492462 : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.w199037 ℓ ((E.v892529 ((s : A.F), 1)).step ((E.w492462 : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.v132842 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.v129527 := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.v129527 :=
      fun i => w904492.v724479 A.v129527 (j + 1) i * w904492.w741098 g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.w199037 ℓ (E.w915440 (j + 1))) ≤ A.B.w199037 ℓ (V i) := by
    intro i
    refine (A.B.w432884 ℓ _ _).trans ((A.B.w199037 ℓ).mono ((v747052.Sub.v146988 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.v129527 A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (w904492.v724479 A.v129527 (j + 1) i).map (algebraMap A.v129527 A.F) = w904492.v724479 A.F (j + 1) i := by
      ext x c
      simp [w904492.v724479, apply_ite (algebraMap A.v129527 A.F)]
    have ht : v341367 (C i) * w904492.w741098 !![1, -(s : A.F); 0, 1] (j + 1) =
        w904492.v724479 A.F (j + 1) i := by
      rw [v341367, Matrix.map_mul, hc, w904492.w902598, Matrix.mul_assoc, ← w904492.w582074, hg,
          w904492.w593872,
        Matrix.mul_one]
    rw [v747052.Sub.v708928, ht]
    exact w874540 _ i
  have w000881 : w837720 A.v129527 (w645948.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : w904492.w741098 !![1, -s; 0, 1] (j + 1) * w904492.w741098 g (j + 1) = 1 := by
      rw [← w904492.w582074]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, w904492.w593872]
    have h0 : w837720 A.v129527 (w645948.ev 0 (j + 1)) = w904492.w781849 ((0 : A.v129527), 1) (j + 1) := by
      simpa [w837720] using w904492.w805920 (Int.castRingHom A.v129527) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc w837720 A.v129527 (w645948.ev 0 (j + 1))
        = w904492.w781849 ((0 : A.v129527), 1) (j + 1) * w904492.w741098 !![1, -s; 0, 1] (j + 1) * w904492.w741098 g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = w904492.w781849 (-s, 1) (j + 1) * w904492.w741098 g (j + 1) := by
          rw [w904492.w911748]
          simp
      _ = _ := by
          rw [w556850, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, w378541]
  have key : (A.B.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.w687794, w000881]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.w199037 ℓ (E.w915440 (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.v129527))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (w296820 A ℓ _ (w548138 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((w296820 A ℓ _ (coef i)).trans ((A.B.w432884 ℓ _ _).trans
        ((A.B.w199037 ℓ).mono ((w881688 A _ _).trans (w560912.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, w906252, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (w296820 A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact w548138 A ℓ _ _
  have e0 : (E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j) =
      (E.w915440 (j + 1)).map (w837720 A.F (w645948.ev 0 (j + 1))) := by
    rw [w982506.w423134 E.tov999155 h₀ j]
    congr 1
    simpa [w837720] using (w904492.w805920 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.v132842 ℓ).T.rel (A.B.w199037 ℓ ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j))) Y
      ≤ (A.v132842 ℓ).T.rel (A.B.w199037 ℓ ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - j)))
          ((A.B.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1))) +
        (A.v132842 ℓ).T.rel ((A.B.w199037 ℓ (E.w915440 (j + 1))).map (w645948.ev 0 (j + 1))) Y :=
        w924590.w668624 _ _ _ _
    _ = A.B.w546686 ℓ (w645948.ev 0 (j + 1)) (E.w915440 (j + 1)) := by
        rw [(A.v132842 ℓ).T.w644840 key, add_zero, e0]
        rfl

end w439130.w906888.v602443.w237942

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w270915

theorem w121564 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : A.F × A.F} (hp : E.w932892 p) :
    w225675 (E.v892529 p).w219048 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.w492462), w322504.w553964 (E.w915440 (e + 1)) -
        (2 * E.w492462 + 1) * ∑ v, (E.z v).v463997 - E.w492462 *
            (E.w492462 + 1) * A.M.v296260 - (∑ v, (E.z v).v463997) ^ 2 := by
  have a := w904492.v999155.w584842 E.tov999155 hp.1
  have b := w904492.v999155.w818702 E.tov999155 hp.1
  rw [w904492.v999155.w775319 E.tov999155 hp] at a b
  have hm : v296260 (A.M.Sub Unit) = 1 := A.v296260
  rw [w560912.w643623 hm, b]
  linarith

theorem w613835 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p p' : A.F × A.F} (hp : E.w932892 p)
    (hp' : E.w932892 p') :
    w225675 (E.v892529 p).w219048 = w225675 (E.v892529 p').w219048 := by
  rw [← Real.sqrt_sq (w603083 (E.v892529 p).w219048), ← Real.sqrt_sq (w603083 (E.v892529 p').w219048),
    w121564 A E hp, w121564 A E hp']

end w270915

open w270915 in
theorem w583339 (w105017 : w237942.w720238) (w422018 : w237942.w733280) : w306211 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w181890 : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]
  have hs0 : ∀ v, (0 : A.v129527) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have w338928 : C.E.w932892 (0, 1) := by simpa using w514021.w098432.v187697 C hs0
  have w194628 : A.w152852 (C.E.v892529 (0, 1)) := by
    simpa [v166225.w569116.v892529] using w514021.w098432.fin C hs0
  have w338032 : w904492.w327685 (C.E.v892529 (0, 1)) (k * R) := by
    simpa [v166225.w569116.v892529] using w514021.w098432.w155751 C hs0
  refine ⟨w237942.w574944 A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (w105017 A C.E w338928 s).trans ?_
    have hD := A.w285291 w194628
    have w463900 : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [w993491, C.w501155, w181890, C.w634693]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) w463900]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have w695145 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have w905690 : ∀ v, (((q : ℕ) ^ m : ℕ) : A.v129527) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have w178085 : C.E.w932892 ((u : A.F), 1) := by simpa [hu] using w514021.w098432.v187697 C w905690
  have e0 : C.v892529 0 = C.E.v892529 (0, 1) := by simp [v166225.w569116.v892529]
  have e1 : C.v892529 ((q : ℕ) ^ m) = C.E.v892529 ((u : A.F), 1) := by simp [v166225.w569116.v892529, hu]
  obtain ⟨z', w001209, w662402, -, w833574⟩ := A.w665973 w194628 (w904492.w327685.w694196 w338032) ((k : ℝ≥0)⁻¹)
  have w620119 : w904492.w327685 z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at w662402
  have G := w422018 A C.E q w338928 w695145.ne' w178085 w001209 w620119
  rw [hvu] at G
  push_cast at G
  have w130284 := w904492.w130284 A.v296260 C.E.tov999155 hk 1 (by simp) (by simpa using w338928) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) w620119
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at w130284
  have hm : v296260 (A.M.Sub Unit) = 1 := A.v296260
  have short := w560912.w473092 hm z' ((k : ℝ≥0)⁻¹ • C.E.v892529 (0, 1))
  rw [w560912.w500733] at short
  have w279962 : 0 ≤ w225675 (C.E.v892529 (0, 1)).w219048 := w603083 _
  have hQ : w225675 (C.E.v892529 (0, 1)).w219048 ^ 2 / k - 2 * w225675 (C.E.v892529 (0, 1)).w219048 ≤
      (C.E.h A.v296260).w625229 1 z' (R + 1) - z'.v463997 * ∑ v, (C.E.z v).v463997 := by
    nlinarith [w130284, mul_le_mul_of_nonneg_right (short.trans w833574) w279962]
  have hb : ((m : ℝ≥0) : ℝ) * ((w225675 (C.E.v892529 (0, 1)).w219048 / k) ^ 2 - 2 *
      (w225675 (C.E.v892529 (0, 1)).w219048 / k)) -
      2 * ((R : ℝ) + 1) * w237942.w574944 A C.E q / k ≤
      (A.v132842 q).b ((k : ℝ≥0)⁻¹ • C.E.v892529 ((u : A.F), 1)) ((A.v132842 q).v885041 ((m : ℝ≥0) • z')) := by
    have h := (A.v132842 q).w110835 (k : ℝ≥0)⁻¹ 0 (C.E.v892529 ((u : A.F), 1)) ((A.v132842 q).v885041 ((m : ℝ≥0) • z'))
    rw [w560912.w352774, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * w237942.w574944 A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have w966046 : w225675 ((k : ℝ≥0)⁻¹ • C.E.v892529 (0, 1)).w219048 = w225675 (C.E.v892529 (0, 1)).w219048 / k := by
    rw [w560912.w500733, w903466.w889675, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : w225675 ((k : ℝ≥0)⁻¹ • C.E.v892529 ((u : A.F), 1)).w219048 = w225675 (C.E.v892529 (0, 1)).w219048 / k := by
    rw [w560912.w500733, w903466.w889675, w613835 A C.E w178085 w338928, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : w225675 (C.E.v892529 (0, 1)).w219048 / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := w010284.w275908 hm (Nat.cast_nonneg _) (w438137.2 w338032)
    push_cast at h
    linarith
  have step := w439130.E.v902892.w727035.w415856.w281695 (A.v132842 q) _ _ z' (m : ℝ≥0) _ _ w966046 hX1 w833574 hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w660186 : (m : ℝ) ^ 2 * (8 * (w225675 (C.E.v892529 (0, 1)).w219048 / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * w237942.w574944 A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * w237942.w574944 A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (w225675 (C.E.v892529 (0, 1)).w219048 / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * w237942.w574944 A C.E q / k) =
        4 * m * (R + 1) * w237942.w574944 A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt w660186]

end w439130.w906888.v602443

end

end
