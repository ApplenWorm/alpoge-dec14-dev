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
theorem w425382 : ∃ (J : w473935 v642603) (Δ : ℕ → w473935 v642603), m.v892800 J ∧ w887255 w142571.v818032 J Δ :=
  ⟨_, _, fun _ _ => (w993984.w537292 m).tendsto, w993984.w793317 m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def w481695 (f : w473935 v642603) (x x' : w142571 v642603) (ϑ : ℝ) : ℝ :=
  (f (w911996.v908891 x x' ϑ) - ϑ) + (f (w911996.v908891 x' x ϑ) - ϑ)

private theorem w948057 {I I' : Finset v642603} {x y x' y' : w142571 v642603} (w040329 : x.v887503) (w093081 : y.v887503)
    (w137440 : x'.v887503) (w426575 : y'.v887503) (hx : x.w892331 I) (hy : y.w892331 I) (hx' : x'.w892331 I') (hy' : y'.w892331 I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : w142571 v642603} (hz : z.v887503) => (m.rep.w499633 w348829 m.w218559 hz).1
  rw [m.add I I' x x' w040329 w137440 hx hx' hd, m.add I I' y y' w093081 w426575 hy hy' hd]
  exact w322504.Indep.w274476 (m.prod.v255836 hd) (v747052.w192405 _) (v747052.w192405 _) m.mass
    (fun a => .gen ⟨x, a, w040329, hx, rfl⟩) (fun a => .gen ⟨x', a, w137440, hx', rfl⟩) (fun a => .gen ⟨y, a, w093081, hy, rfl⟩)
    (fun a => .gen ⟨y', a, w426575, hy', rfl⟩) ((mean w040329).trans (mean w093081).symm)

private theorem w802344 {I : Finset v642603} {x x' : w142571 v642603} {w150348 ϱ : ℝ}
    (h : w993984.w855058 w150348 I fun b : Bool => if b then x' else x) (w041845 : w150348 ≤ ϱ) (ϑ : ℝ) :
    w445076 m.F (w911996.v908891 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (w445076 m.F (w911996.v908891 (x.lift w150348 I) (x'.lift w150348 I) ϑ) - ϑ) := by
  have low := m.w218559.w727006.w699726 _ (fun _ => true)
    (w993984.w962907 (h.chain ϱ w041845 false) (h.chain ϱ w041845 true) ϑ) fun _ _ => rfl
  have w517091 := w993984.w224142 m (s := w911996.v908891 x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici w041845 w041845
  simp only [w993984.w346631] at w517091
  exact ⟨sub_nonneg.2 (by simpa [w911996.v908891] using low), sub_le_sub_right w517091 ϑ⟩

variable {m} {J : w473935 v642603} {Δ : ℕ → w473935 v642603} (w513829 : m.v892800 J) (h : w887255 w142571.v818032 J Δ)
  {M : w322504.{0} ℚ} {F : w142571 v642603 → M.F} (r : v208099 w142571.v818032 J M F)

include w513829 in
private theorem v892800.w742654 {I : Finset v642603} {x x' : w142571 v642603} (hx : x.w892331 I) (hx' : x'.w892331 I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => w445076 m.F (w911996.v908891 (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (w911996.v908891 x x' ϑ))) := by
  simpa only [w993984.w346631] using w513829 _ I (w993984.w962907 ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (w993984.w981716 hx hx' ϑ)

include w513829 h r
theorem v892800.w844922 {I : Finset v642603} {x x' : w142571 v642603} (hx : x.w892331 I) (hx' : x'.w892331 I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨w150348, start⟩ := w993984.w154597 (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : w993984.w855058 w150348 I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ w041845 => by
      rintro (_ | _)
      exacts [start.chain ϱ w041845 true, start.chain ϱ w041845 false]⟩
  have formula := fun ϱ w041845 =>
    m.rep.v758105 w348829 m.w218559 (start.chain ϱ w041845 false) (start.chain ϱ w041845 true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, w481695 (w445076 m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, w481695 J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (w481695 (w445076 m.F) (x.lift w150348 I) (x'.lift w150348 I))
      ((eventually_ge_atTop w150348).mono fun ϱ w041845 => (formula ϱ w041845).1.aestronglyMeasurable)
      ((eventually_ge_atTop w150348).mono fun ϱ w041845 => .of_forall fun ϑ => ?_) (formula w150348 le_rfl).1
      (.of_forall fun ϑ => ((w513829.w742654 hx hx' ϑ).sub_const ϑ).add ((w513829.w742654 hx' hx ϑ).sub_const ϑ))
    have left := m.w802344 start w041845 ϑ
    have right := m.w802344 start' w041845 ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, w481695 J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.v758105 w982588 h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop w150348).mono fun ϱ w041845 => ?_)
  exact (congrArg _ (formula ϱ w041845).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem v892800.w453896 (ϱ : ℝ≥0) (I : Finset v642603) (x x' : w142571 v642603) (hx : x.w892331 I) (hx' : x'.w892331 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := w513829.w844922 h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.v737122, hx'.v737122] at lim
  exact tendsto_nhds_unique lim ((w513829.w844922 h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem v892800.w948057 {I I' : Finset v642603} {x y x' y' : w142571 v642603} (hx : x.w892331 I) (hy : y.w892331 I)
    (hx' : x'.w892331 I') (hy' : y'.w892331 I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((w513829.w844922 h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((w513829.w844922 h r hx hy).pow 2).add ((w513829.w844922 h r hx' hy').pow 2))
  filter_upwards [hx.w284666, hy.w284666, hx'.w284666,
    hy'.w284666, eventually_ge_atTop 0] with ϱ w040329 w093081 w137440 w426575 w041845
  rw [w142571.w326206 hx hx' hd w041845, w142571.w326206 hy hy' hd w041845]
  exact m.w948057 w040329 w093081 w137440 w426575 (hx.lift w041845) (hy.lift w041845) (hx'.lift w041845) (hy'.lift w041845) hd

private theorem v892800.w968400 {I I' : Finset v642603} {x x' : w142571 v642603} (hx : x.w892331 I) (hx' : x'.w892331 I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := w513829.w948057 h r hx (hx.v563462 (ξ := (2 : ℝ≥0)) (by norm_num)) hx' w142571.w413883 hd
  have w560302 := w513829.w948057 h r hx w142571.w413883 w142571.w413883 hx' hd
  have w617739 : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using w903466.w373261 1 2 (F x)
  rw [w142571.w020905, r.w414092 w982588 h ⟨I, hx⟩ two_ne_zero, w617739, r.zero] at double
  rw [w142571.w020905, w142571.add_comm', w142571.w020905, r.zero, dist_comm 0] at w560302
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans w560302.symm)

theorem v892800.add (I I' : Finset v642603) (x x' : w142571 v642603) (hx : x.w892331 I) (hx' : x'.w892331 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  w167761 (w513829.w968400 h r hx hx' hd)
    (by rw [w142571.add_comm', w513829.w968400 h r hx' hx hd.symm, dist_comm])

omit w513829 in
private theorem w666983 {I : Finset v642603} {x x' : w142571 v642603} (hc : w142571.w882850 I x x') :
    w530770 (F x) (F x') = w142571.w401833 I x x' := by
  rw [w530770, (r.w499633 w982588 h ⟨I, hc.1⟩).2, (r.w499633 w982588 h ⟨I, hc.2.1⟩).2,
    r.w075569 w982588 h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, w142571.w705745 hc.1 hc.2.1, hc.1.v118927, hc.2.1.v118927]
  ring

theorem v892800.lift (ϱ : ℝ≥0) (I : Finset v642603) (x : w142571 v642603) (hx : x.w892331 I) :
    F (x.lift ϱ I) = (ϱ • F (w142571.F (w253013 I))) ⊞₂ F x := by
  have top : (w142571.F (w253013 I)).w892331 I := w142571.w861120 le_rfl
  have up : (x.lift ϱ I).w892331 I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : w142571 v642603}, z.w892331 I → w225675 (F z) ^ 2 = w142571.w401833 I z z := fun hz => by
    rw [(r.w499633 w982588 h ⟨I, hz⟩).2, hz.v118927]
  have up_top := w666983 h r (hx.w628933 ϱ.coe_nonneg le_rfl).2.1
  have w171984 := w666983 h r (hx.w628933 ϱ.coe_nonneg le_rfl).1
  have w844827 := w666983 h r (hx.w628933 le_rfl le_rfl).2.1
  rw [hx.v038501] at w171984 w844827
  have expand := fun {z : w142571 v642603} (hz : z.w892331 I) => w142571.w958102 hx hz ϱ.coe_nonneg
  have self : w225675 (F (x.lift ϱ I)) ^ 2 =
      w530770 (F (x.lift ϱ I)) (ϱ • F (w142571.F (w253013 I))) + w530770 (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, w659468, up_top, w171984, w142571.w367426 I _ (x.lift ϱ I),
      w142571.w367426 I x]
  have box : w225675 (ϱ • F (w142571.F (w253013 I)) ⊞₂ F x) ^ 2 = w225675 (F (x.lift ϱ I)) ^ 2 := by
    rw [self, w909958, w889675, mul_pow, sq top, sq hx, w126598, w659468, w044525 _ (F x), w844827, up_top,
      w171984, expand top, expand hx, w142571.w367426 I x (w142571.F _)]
    ring
  exact w966426 ((sq_eq_sq₀ (w603083 _) (w603083 _)).1 box).ge (box.trans self).le
end w915910

end w357961
