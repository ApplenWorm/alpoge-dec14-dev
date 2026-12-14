import P.M56708
import P.M17792
import P.M12300
import P.M07097

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w439130.w906888.v602443.w514021
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w357961.w904492 v747052.Sub

namespace w018014
variable (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w477330 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.tow058570.v968609 S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, v089970 A.M.W (w223589 A.F e) x = fun k => x (e.symm k) :=
    w216599 e.symm _ (fun k => by simp [w223589]) fun k i hi => by
      simp only [w223589, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (w998530 fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem w769495 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => w998530 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.tow058570.v968609 S := eq S ▸ v747052.v968609.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (v747052.v968609.w530411 hS hS)
  rw [eq (v747052.Sub.map _ _), ← eq S, A.dg.w530411 S S hS hS] at h
  linarith

theorem w195057 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.tow058570.v968609 (S j)) →
    A.dg.deg (v747052.Sub.v361912 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.tow058570.v968609 (S j)) → A.dg.deg (v747052.Sub.v361912 S : A.M.Sub (ι × J)) = ∑ j,
        A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine w477330 A ((Equiv.refl ι).prodCongr e) (v747052.v968609.v361912 fun j => hS (e j)) fun x => ?_
    rw [v089462, v089462]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (w769495 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.tow058570.v968609 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.w530411 _ _ (hS none) (v747052.v968609.v361912 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine w477330 A e (v747052.v968609.w530411 (hS none) (v747052.v968609.v361912 hS')) fun x => ?_
    rw [v089462, w509559, v089462, Option.forall]
    rfl

theorem w296861 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.tow058570.v968609 (U j)) :
    A.dg.deg (w904492.w264436 U) = ∑ j, A.dg.deg (U j) := by
  rw [← w195057 A ι U h]
  refine w477330 A (Equiv.uniqueProd ι Unit) (v747052.v968609.v361912 h) fun x => ?_
  rw [v089462, w904492.w380618]
  rfl

theorem w135169 (y : A.M.F) {R : ℕ} (hy : w327685 y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.v957260 (y.step ((R : ℝ) - j)) := by
  rw [v166225.D, hy.w266065 A.v957260 A.w978364 A.w379882,
    w982506.w988747 R fun a => A.v957260 (y.step a)]

end w018014

open w018014 in
theorem w387501 : w018014 := by
  intro A k E
  rw [w982506.lam, w296861 A (U :=
      fun i : w982506.w775258 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w135169 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end w439130.w906888.v602443.w514021

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w582614

theorem w811178 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ v232916 t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    unfold v232916 at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem v187697 {A : v166225} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z)
    {s : A.v129527}
    (hs : ∀ v, s ≠ N v) : C.E.w932892 ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.v957874 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [w904492.v999155.v957874, C.E.cast v, C.w858857 v, w837720, w353126.v272779, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem w844267 (step : w514021.w511547) (zero : w514021.w065523) {A : v166225} {k : ℕ}
    (E : A.B.w494126 k)
    (s : A.v129527) (hp : E.w932892 ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.v957260 ((E.w915440 (j + 1)).map (w781849 ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (w514021.w903616 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem w877953 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end w582614

open w582614 in
theorem w062323 : w514021.w098432 → w514021.w504114 → w514021.w065523 →
    w514021.w511547 →
    w514021.w622358 → w514021.w359073 → w582614 := by
  intro fiber sum zero step taylor w868153 A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := v187697 C hs
  have hR : C.E.w492462 = k * R := by simp [w904492.v999155.w492462, C.range]
  have hx : (C.E.w492462 : ℝ) = k * R := by exact_mod_cast hR
  rw [v166225.w569116.v892529, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.w285291 (C.w501155 v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.w492462 with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, w993491, hk]
    simpa using hD
  · have w274198 := w844267 step zero C.E s hp (2 * C.E.w492462)
    have hw : A.B.tow058570.v968609 (C.E.w915440 (2 * C.E.w492462)) :=
      (C.E.w686196 (fun v => (C.E.fin v).2) (2 * C.E.w492462) (2 * C.E.w492462)).2
    have w786356 := taylor A s (2 * C.E.w492462) (C.E.w915440 (2 * C.E.w492462)) hw
    have w656176 := w868153 A C.E (2 * C.E.w492462) ∅ h1 (by omega)
    simp only [C.w501155, C.w634693, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at w656176
    unfold w514021.w903616 at w274198
    push_cast at w274198 w786356 w656176
    rw [hx] at w274198 w786356 w656176
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra w713276
      rw [not_nonempty_iff] at w713276
      simp [w904492.v999155.w492462] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (w811178 (C.E.one v)).trans (C.w634693 ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have w667311 := Real.log_two_gt_d9
    have w463900 := w877953 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold w993491
    nlinarith

end w439130.w906888.v602443

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 NumberField w439130.w906888 w439130.w906888.w682013

namespace w705835

theorem w475398 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem w956460 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine w475398 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end w705835

open w705835 in
theorem w925628 : w705835 := by
  intro A k R H N z C π hP
  have w713276 : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    w475398 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => w837720 _ (C.E.w858857 v), fun v => ?_, fun v w hvw e => w713276 hvw ?_,
    fun v => A.w420401 π (C.E.z v), C.E.R, fun v => A.w267651 π (C.E.int v)⟩, fun _ => rfl,
        fun _ => rfl, rfl⟩,
    w956460 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (w637941 π.1) (π.1 : ℕ)]
    simp only [w837720, Matrix.map_apply, C.w858857, w353126.v272779] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end w439130.w906888.v602443.w514021

end

end

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w273078
variable {A : v166225}

theorem w675803 (π : A.w682678) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.v129527)
    (S : A.M.Sub κ) :
    A.B.red π (S.v663963 (v341367 t)) ≤ (A.B.red π S).v663963 (t.map π.v163401) := by
  rw [← v747052.Sub.v750146]
  exact (A.B.w026524 π t _).trans ((A.B.red π).monotone (v747052.Sub.v142627 _ _))

theorem w491604 (π : A.w682678) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (w982506.lam z R) ≤ w982506.lam (fun v => A.w420401 π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := w675803 π (fun (_ : Unit) i => if i = j then (1 : A.v129527) else 0)
      ((z j.1).step (R j.1 - j.2))
  have e₁ : v341367 (fun (_ : Unit) i => if i = j then (1 : A.v129527) else 0) = fun _ i => if i =
      j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [v341367, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.v129527) else 0) π.v163401 =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem w864523 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k}
    (h : E.w540751 π E') (e : ℕ) :
    A.B.red π (E.w915440 e) ≤ E'.w915440 e := by
  rw [w982506.w344192 E.tov999155 E.cast E.one, w982506.w344192 E' h.1 E.one, h.2.2,
      funext h.2.1]
  have h₁ := w675803 π (w837720 A.v129527 (w982506.co E.w858857 E.R e)) (w982506.lam E.z E.R)
  have e₁ : v341367 (w837720 A.v129527 (w982506.co E.w858857 E.R e)) =
      w837720 A.F (w982506.co E.w858857 E.R e) := by
    ext i j
    simp [v341367, w837720]
  have e₂ : (w837720 A.v129527 (w982506.co E.w858857 E.R e)).map π.v163401 =
      w837720 _ (w982506.co E.w858857 E.R e) := by
    ext i j
    simp [w837720]
  rw [e₁, e₂] at h₁
  exact h₁.trans (v747052.Sub.v698166 _ (w491604 π E.z E.R))

theorem w236813 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k}
    (h : E.w540751 π E') (s : A.v129527)
    (e : ℕ) :
    w919496.rel ((E'.w915440 e).map (w781849 (π.v163401 s, 1) e) : (A.v163401 π).M.Sub Unit)
      (A.v040221 π ((E.w915440 e).map (w781849 ((s : A.F), 1) e))) ≤
          w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) := by
  have low := A.B.w026524 π (w781849 (s, 1) e) (E.w915440 e)
  rw [w904492.w805920, v341367, w904492.w805920, map_one, map_one] at low
  refine (w919496.w895721 _ low).trans ?_
  rw [← w322504.w377411, ← A.B.w884336 π (E.w915440 e), ← w322504.w462199 (w864523 E h e)]
  exact ENNReal.toReal_mono (w322504.w306537 _ _) (w924590.w112482 _ _ _ _)

theorem v187697 {k : ℕ} (E : A.B.w494126 k) {π : A.w682678} {E' : w904492.v999155 (A.v163401 π).M k} (h : E.w540751 π E')
    {s : A.v129527}
    (hs : E'.w932892 (π.v163401 s, 1)) : E.w932892 ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.w858857 v 0 0 : A.v129527) * s + (E.w858857 v 0 1 : A.v129527) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [w904492.v999155.v957874, E.cast v, w837720] using h₀
  simpa [w904492.v999155.v957874, h.1 v, w837720] using congrArg π.v163401 int

end w273078

open w273078 in
theorem w314736 : w273078 := by
  intro A k E π E' s h hs'
  have hp := v187697 E h hs'
  have w181890 : E'.w492462 = E.w492462 := by rw [w904492.v999155.w492462, h.2.2, w904492.v999155.w492462]
  have hx : w510657 (E'.v892529 (π.v163401 s, 1)) 1 E.w492462 :=
    w438137.2 (w181890 ▸ E'.w775319 hs' ▸ E'.w093978 hs'.1)
  have hy : w510657 (A.w420401 π (E.v892529 ((s : A.F), 1))) 1 E.w492462 :=
    w438137.2 (v166225.w267651 π (E.w775319 hp ▸ E.w093978 hp.1))
  have mean : (E'.v892529 (π.v163401 s, 1)).v463997 = (A.w420401 π (E.v892529 ((s : A.F), 1))).v463997 := by
    rw [v166225.w194888, ← E.w775319 hp, ← E'.w775319 hs', E.w818702 hp.1, E'.w818702 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact v166225.w194888 π (E.z v)
  have l1 : ∫ a, w919496.rel ((E'.v892529 (π.v163401 s, 1)).step a)
      ((A.w420401 π (E.v892529 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 (E'.w915440 (j + 1)) - w322504.w553964 (E.w915440 (j + 1))) := by
    rw [w095602 one_pos (r := E.w492462) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => w919496.w644840 (by rw [hy.w694196.low a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => w919496.w644840 (by rw [hx.2.2 a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [w982506.w988747 _
      fun a => w919496.rel ((E'.v892529 (π.v163401 s, 1)).step a) ((A.w420401 π (E.v892529 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [v166225.w345391, w982506.w423134 E.tov999155 hp, ← w181890,
        w982506.w423134 E' hs']
    exact w236813 E h s _
  have law := (w560912.w542077 hx.w694196 hy.w694196).1
  rw [w560912.w349975 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.w492462.cast_nonneg (α := ℝ))]

end w439130.w906888.v602443.w514021

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w647684

theorem w446117 {A : v166225} (π : A.w682678) (s : A.v129527) : v749107 (w356867 (π.2 s)) =
    (Pair.v163401 π s, 1) := by
  simp [w356867, v749107, Pair.v163401, WittVector.constantCoeff_apply]

end w647684

open w647684 in
theorem w520436 : w647684 := by
  intro A k R H N z C π E' s w418967 hinj hoff
  have inj : Function.Injective (fun v => w910115 (N v : ZMod π.1)) :=
    w075803.w353126.w001125.comp hinj
  unfold v568159
  rw [w080701.w986345 π.1 _ _ _ E' (fun v => w910115 (N v : ZMod π.1)) (fun v => by simp)
      (fun v => ?_)
    (fun v => ?_), w446117, E'.w775319 hoff]
  · simp [w904492.v999155.v957874, w418967.1 v, C.w858857 v, w837720, w910115, v749107]
  · rw [inj.extend_apply, w418967.2.1 v, C.w501155 v]

end w439130.w906888.v602443.w514021

end

end
