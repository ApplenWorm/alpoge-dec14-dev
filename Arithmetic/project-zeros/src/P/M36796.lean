module
public import P.M64361
import P.M09407

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace w915910
variable (m : w915910 v642603)
theorem w425382 : ∃ (J : w473935 v642603) (Δ : ℕ → w473935 v642603), m.v892800 J ∧ w887255 w142571.v818032 J Δ := by
  refine ⟨_, _, ?_, w993984.w793317 m (Ultrafilter.of_le (atTop : Filter ℝ))⟩
  exact fun _ _ hs on => (w993984.w537292 m).tendsto hs on

private theorem w717082 {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {w a b : X}
    (hn : w225675 w ^ 2 = w225675 (a ⊞₂ b) ^ 2) (hi : w530770 w a + w530770 w b = w225675 (a ⊞₂ b) ^ 2) : w = a ⊞₂ b :=
  w966426 ((pow_le_pow_iff_left₀ (w603083 _) (w603083 _) two_ne_zero).1 hn.le) hi.ge

private theorem w802344 {I : Finset v642603} {x x' : w142571 v642603} {w150348 ϱ : ℝ} (h0 : 0 ≤ w150348)
    (hx : x.w892331 I) (hx' : x'.w892331 I) (hc : ∀ ϱ, w150348 ≤ ϱ → (x.lift ϱ I).v887503 ∧ (x'.lift ϱ I).v887503)
    (w041845 : w150348 ≤ ϱ) (ϑ : ℝ) :
    w445076 m.F (w911996.v908891 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (w445076 m.F (w911996.v908891 (x.lift w150348 I) (x'.lift w150348 I) ϑ) - ϑ) := by
  have hf : w993984.w855058 w150348 I (w911996.v908891 x x' ϑ).x :=
    ⟨h0, fun b => by cases b <;> simpa [w911996.v908891],
      fun t ht b => by cases b <;> simp [w911996.v908891, hc t ht]⟩
  have w573381 : w803745 (w911996.v908891 x x' ϑ).v := fun _ => ⟨true, fun _ => by simp [w911996.v908891]⟩
  have le := w993984.w224142 m hf w573381 (Set.mem_Ici.2 le_rfl) w041845 w041845
  simp only [w993984.w346631] at le
  refine ⟨?_, by linarith⟩
  rw [m.rep.w845403 w348829 m.w218559 (hc ϱ w041845).1 (hc ϱ w041845).2, add_sub_cancel_left]
  exact integral_nonneg fun _ => le_max_right _ _

private theorem w128925 {I I' : Finset v642603} {x y x' y' : w142571 v642603} (w040329 : x.v887503) (w093081 : y.v887503)
    (w137440 : x'.v887503) (w426575 : y'.v887503) (hx : x.w892331 I) (hy : y.w892331 I) (hx' : x'.w892331 I') (hy' : y'.w892331 I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have w : ∀ {z : w142571 v642603} {K : Finset v642603}, z.v887503 → z.w892331 K →
      ∀ a, (m.F z).step a ∈ {S | v747052.v968609 (w127576 w142571.v887503 m.F K) Unit S} :=
    fun c o a => v747052.v968609.gen ⟨_, a, c, o, rfl⟩
  have mean : ∀ {z : w142571 v642603}, z.v887503 → (m.F z).v463997 = 0 :=
    fun c => (m.rep.w499633 w348829 m.w218559 c).1
  rw [m.add I I' x x' w040329 w137440 hx hx' hd, m.add I I' y y' w093081 w426575 hy hy' hd]
  exact w322504.Indep.w274476 (m.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _) m.mass
    (w w040329 hx) (w w137440 hx')
    (w w093081 hy) (w w426575 hy') ((mean w040329).trans (mean w093081).symm)

variable {m} {J : w473935 v642603} {Δ : ℕ → w473935 v642603} (w513829 : m.v892800 J) (h : w887255 w142571.v818032 J Δ)
  {M : w322504.{0} ℚ} {F : w142571 v642603 → M.F} (r : v208099 w142571.v818032 J M F)

include w513829 h r
theorem v892800.w844922 {I : Finset v642603} {x x' : w142571 v642603} (hx : x.w892331 I) (hx' : x'.w892331 I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨w150348, w970925⟩ := eventually_atTop.1
    ((hx.w284666.and hx'.w284666).and (eventually_ge_atTop (0 : ℝ)))
  have hc : ∀ ϱ, w150348 ≤ ϱ → (x.lift ϱ I).v887503 ∧ (x'.lift ϱ I).v887503 := fun ϱ w041845 => (w970925 ϱ w041845).1
  have h0 : 0 ≤ w150348 := (w970925 w150348 le_rfl).2
  have w658416 := fun ϱ (w041845 : w150348 ≤ ϱ) =>
    m.rep.v758105 w348829 m.w218559 (hc ϱ w041845).1 (hc ϱ w041845).2
  have lim : ∀ {y y' : w142571 v642603}, y.w892331 I → y'.w892331 I → ∀ ϑ : ℝ,
      Tendsto (fun ϱ : ℝ => w445076 m.F (w911996.v908891 (y.lift ϱ I) (y'.lift ϱ I) ϑ)) atTop
        (𝓝 (J (w911996.v908891 y y' ϑ))) :=
    fun hy hy' ϑ => (w513829 (w911996.v908891 _ _ ϑ) I (w993984.w962907 ⟨I, hy⟩ ⟨I, hy'⟩ ϑ)
      (w993984.w981716 hy hy' ϑ)).congr fun ϱ => by rw [← w993984.w346631]
  have hsq : Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I)) ^ 2) atTop
      (𝓝 (dist (F x) (F x') ^ 2)) := by
    have hint : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0,
        (w445076 m.F (w911996.v908891 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ +
          (w445076 m.F (w911996.v908891 (x'.lift ϱ I) (x.lift ϱ I) ϑ) - ϑ))) atTop
        (𝓝 (∫ ϑ in Set.Ioi 0, (J (w911996.v908891 x x' ϑ) - ϑ + (J (w911996.v908891 x' x ϑ) - ϑ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (w658416 w150348 le_rfl).1 ?_
      · filter_upwards [eventually_ge_atTop w150348] with ϱ w041845 using (w658416 ϱ w041845).1.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop w150348] with ϱ w041845
        refine Eventually.of_forall fun ϑ => ?_
        have a := w802344 m h0 hx hx' hc w041845 ϑ
        have b := w802344 m h0 hx' hx (fun t ht => (hc t ht).symm) w041845 ϑ
        rw [Real.norm_of_nonneg (by linarith [a.1, b.1])]
        linarith [a.2, b.2]
      · exact Eventually.of_forall fun ϑ =>
          ((lim hx hx' ϑ).sub_const ϑ).add ((lim hx' hx ϑ).sub_const ϑ)
    rw [(r.v758105 w982588 h ⟨I, hx⟩ ⟨I, hx'⟩).2]
    refine (hint.const_mul 2).congr' ?_
    filter_upwards [eventually_ge_atTop w150348] with ϱ w041845 using (w658416 ϱ w041845).2.symm
  simpa only [Real.sqrt_sq dist_nonneg] using hsq.sqrt

theorem v892800.w453896 (ϱ : ℝ≥0) (I : Finset v642603) (x x' : w142571 v642603) (hx : x.w892331 I) (hx' : x'.w892331 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have shift := (w513829.w844922 h r hx hx').comp
    (tendsto_atTop_add_const_left atTop (ϱ : ℝ) tendsto_id)
  refine tendsto_nhds_unique (w513829.w844922 h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)) ?_
  exact shift.congr fun t => by simp only [Function.comp, id, hx.v737122, hx'.v737122]

omit w513829 in
private theorem w666983 {I : Finset v642603} {x x' : w142571 v642603} (hc : w142571.w882850 I x x') :
    w530770 (F x) (F x') = w142571.w401833 I x x' := by
  have n : ∀ {z : w142571 v642603}, z.w892331 I → w225675 (F z) ^ 2 = w142571.w401833 I z z := fun hz => by
    rw [(r.w499633 w982588 h ⟨I, hz⟩).2, hz.v118927]
  have e := v758105 (F x) (F x')
  rw [n hc.1, n hc.2.1, r.w075569 w982588 h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc,
    w142571.w705745 hc.1 hc.2.1] at e
  linarith

private theorem v892800.w948057 {I I' : Finset v642603} {x y x' y' : w142571 v642603} (hx : x.w892331 I)
    (hy : y.w892331 I) (hx' : x'.w892331 I') (hy' : y'.w892331 I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique
    (((w513829.w844922 h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((w513829.w844922 h r hx hy).pow 2).add ((w513829.w844922 h r hx' hy').pow 2))
  filter_upwards [eventually_ge_atTop 0, hx.w284666, hy.w284666,
    hx'.w284666, hy'.w284666] with ϱ h0 c c' d d'
  rw [w142571.w326206 hx hx' hd h0, w142571.w326206 hy hy' hd h0]
  exact w128925 m c c' d d' (hx.lift h0) (hy.lift h0) (hx'.lift h0) (hy'.lift h0) hd

theorem v892800.add (I I' : Finset v642603) (x x' : w142571 v642603) (hx : x.w892331 I) (hx' : x'.w892331 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' := by
  have z : (w142571.v665726 : w142571 v642603).w892331 I := w142571.w413883
  have z' : (w142571.v665726 : w142571 v642603).w892331 I' := w142571.w413883
  have sq := fun {y y' : w142571 v642603} (hy : y.w892331 I) (hy' : y'.w892331 I') =>
    w513829.w948057 h r hx hy hx' hy' hd
  have d0 := sq z z'
  have d1 := sq hx z'
  have d2 := sq z hx'
  have d3 := w513829.w948057 h r hx z z' hx' hd
  have w594299 : w142571.v665726.add x' = x' := by rw [w142571.add_comm', w142571.w020905]
  simp only [w142571.w020905, w594299, r.zero, dist_self, ← w225675.eq_1, dist_comm (0 : M.F)] at d0 d1 d2 d3
  have e1 := v758105 (F (x.add x')) (F x)
  have e2 := v758105 (F (x.add x')) (F x')
  have w694113 := v758105 (F x) (F x')
  refine w717082 ?_ ?_ <;> rw [w909958] <;> linarith

theorem v892800.lift (ϱ : ℝ≥0) (I : Finset v642603) (x : w142571 v642603) (hx : x.w892331 I) :
    F (x.lift ϱ I) = (ϱ • F (w142571.F (w253013 I))) ⊞₂ F x := by
  have hL : (x.lift ϱ I).w892331 I := hx.lift ϱ.coe_nonneg
  have w809109 := hx.w628933 ϱ.coe_nonneg ϱ.coe_nonneg
  have c0 := hx.w628933 ϱ.coe_nonneg le_rfl
  have c1 := hx.w628933 le_rfl le_rfl
  rw [hx.v038501] at c0 c1
  have hT : (w142571.F (w253013 I)).w892331 I := w809109.2.1.2.1
  have n : ∀ {z : w142571 v642603}, z.w892331 I → w225675 (F z) ^ 2 = w142571.w401833 I z z := fun hz => by
    rw [(r.w499633 w982588 h ⟨I, hz⟩).2, hz.v118927]
  have n1 := n hL
  have w570428 := n hT
  have w074350 := n hx
  have w399631 := w666983 h r w809109.2.1
  have w514551 := w666983 h r c0.1
  have w760360 := w666983 h r c1.2.1.symm
  have l1 := w142571.w958102 hx hL ϱ.coe_nonneg
  have w079641 := w142571.w958102 hx hT ϱ.coe_nonneg
  have w166225 := w142571.w958102 hx hx ϱ.coe_nonneg
  have w456038 := w142571.w367426 I (w142571.F (w253013 I)) (x.lift ϱ I)
  have w475049 := w142571.w367426 I x (x.lift ϱ I)
  have w303567 := w142571.w367426 I x (w142571.F (w253013 I))
  refine w717082 ?_ ?_ <;>
    rw [w909958, w889675, w126598] <;> try rw [w659468]
  · linear_combination n1 + l1 + (ϱ : ℝ) * w456038 + w475049 + (ϱ : ℝ) * w079641 + w166225 + (ϱ : ℝ) * w303567
      - (ϱ : ℝ) ^ 2 * w570428 - w074350 - 2 * (ϱ : ℝ) * w760360
  · linear_combination (ϱ : ℝ) * w399631 + w514551 + (ϱ : ℝ) * w079641 + w166225 + (ϱ : ℝ) * w303567
      - (ϱ : ℝ) ^ 2 * w570428 - w074350 - 2 * (ϱ : ℝ) * w760360
end w915910

end w357961
