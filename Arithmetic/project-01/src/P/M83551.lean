module

public import P.M78255
import P.M03214
import P.M27911
import P.M80717
import P.M13674

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [w855532 N] [DecidableEq N]

namespace v208099
variable {Q : w142571 N → Prop} {J : w473935 N} {Δ : ℕ → w473935 N} {M : w322504.{0} ℚ} {F : w142571 N → M.F}
  (r : v208099 Q J M F) (hQ : w518198 Q) (h : w887255 Q J Δ)

omit [DecidableEq N] in
private theorem w962907 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (w911996.v908891 x x' ϑ).v225906 Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem w708340 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ} (w573381 : w803745 v)
    {x : κ → w142571 N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : w083718 v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (w694990 F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, w573381⟩)

include r h in
private theorem w745794 {x : w142571 N} (hx : Q x) : (F x).v463997 = 0 := by
  have deg := r.w708340 (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.w727006.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [w933597 r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem w845403 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (w911996.v908891 x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂w560912.w663959 (F x) (F x') := by
  have snd := w560912.w495244 (F x) (F x')
  have w303964 : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (w560912.w663959 (F x) (F x')) := snd.add (integrable_const ϑ)
  have w481695 : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (w560912.w663959 (F x) (F x')) :=
    w496227.w350915 ((w560912.w811940 (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (w911996.v908891 x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂w560912.w663959 (F x) (F x') := by
    rw [← r.deg _ (w962907 hx hx' ϑ), w694990, ← w636193 r.mass]
    simp only [w911996.v908891, apply_ite F]
  simp only [deg, split]
  rw [integral_add w303964 w481695, integral_add snd (integrable_const ϑ), ← w560912.w734201, r.w745794 h hx',
    integral_const, w560912.w650176, w322504.w948958, r.mass, one_smul, zero_add]

private theorem w921243 {x : w142571 N} (hx : Q x) :
    (F x).v008408 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine w547288.w198750 fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← w547288.w876408, ← r.zero, ← r.w845403 hQ h hx hQ.zero, h.pair I _ _ ϑ hx hQ.zero hI.w742381,
    hI.w262073]

theorem w818045 {x : w142571 N} (hx : Q x) (b : ℝ) : w322504.w553964 ((F x).step b) = w228818 x.norm b := by
  rw [← w322504.w230914, ← w560912.w212221, r.w921243 hQ h hx, w547288.w510837]
theorem w409765 {x : w142571 N} (hx : Q x) (h0 : x ≠ w142571.v665726) (b : ℝ) : (F x).v008408 {b} = 0 := by
  rw [r.w921243 hQ h hx, w547288.w917303 (mt (hQ.plus hx).v627964.1 h0)]

private theorem w394196 {x x' : w142571 N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (w370961 : 0 ≤ ϑ) :
    J (w911996.v908891 x x' ϑ) - ϑ = w560912.w282760 (F x) (F x') ϑ := by
  rw [r.w845403 hQ h hx hx', w560912.w888895 _ _ _ w370961, add_sub_cancel_left]

theorem v758105 {x x' : w142571 N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (w911996.v908891 x x' ϑ) - ϑ) + (J (w911996.v908891 x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (w911996.v908891 x x' ϑ) - ϑ) + (J (w911996.v908891 x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => w560912.w282760 (F x) (F x') ϑ + w560912.w282760 (F x') (F x) ϑ)
      (fun ϑ => (J (w911996.v908891 x x' ϑ) - ϑ) + (J (w911996.v908891 x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ w370961 => by
    simp only [r.w394196 hQ h hx hx' (le_of_lt w370961), r.w394196 hQ h hx' hx (le_of_lt w370961)]
  refine ⟨((w560912.w119537 _ _).add (w560912.w119537 _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ w560912.w282760 y y' ϑ := fun _ _ _ => integral_nonneg fun _ => w919496.w858848 _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, w560912.w299754,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem w762187 {x x' : w142571 N} (hx : Q x) (hx' : Q x') : J (w911996.v908891 x x' 0) ≤ dist (F x) (F x') := by
  have e := r.w394196 hQ h hx hx' le_rfl
  simp only [sub_zero, w560912.w282760] at e
  exact e.trans_le (w560912.w756970 (L := M.Sub Unit) r.mass _ _)
theorem w075569 {I : Finset N} {x x' : w142571 N} (hx : Q x) (hx' : Q x') (hc : w142571.w882850 I x x') :
    dist (F x) (F x') = w142571.w368385 I x x' := by
  have comm : w142571.w368385 I x' x = w142571.w368385 I x x' := by
    simp only [w142571.w368385, sub_sq_comm (x.v538031 I _)]
  have sq := (r.v758105 hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    w547288.w968456] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem w499633 {x : w142571 N} (hx : Q x) : (F x).v463997 = 0 ∧ w225675 (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.w745794 h hx, by rw [w225675, ← r.zero, r.w075569 hQ h hx hQ.zero hI.w742381, hI.w262073]⟩
theorem w414092 {x : w142571 N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.v563462 ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.w789513 pos one_pos
  have w560302 := hI.w846101 pos one_pos
  rw [w142571.w955736] at chain w560302
  refine w547288.w579368 ?_ ?_
  · rw [(r.w499633 hQ h (hQ.scale hx pos)).2, (r.w499633 hQ h hx).2, (hQ.plus hx).w946668 pos]
  · rw [r.w075569 hQ h (hQ.scale hx pos) hx chain, w560302, (r.w499633 hQ h hx).2]
theorem w103269 {I : Type*} (l : Filter I) (Q' : w142571 N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' w142571.v665726)
    (M' : I → w322504.{0} ℚ) (hM' : ∀ i, (M' i).v296260 = 1) (F' : ∀ i, w142571 N → (M' i).F)
    (h0 : ∀ i, F' i w142571.v665726 = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q' →
      Tendsto (fun i => w445076 (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : w756613 ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => w322504.w553964 (M := M' i) (w.eval (w647159 Q' (F' i)))) l
      (𝓝 (w322504.w553964 (M := M) (w.eval (w647159 Q' F)))) := by
  refine w756613.w727262 l M' _ M _ (fun v a => ?_) w
  refine w547288.w654428 l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = w142571.v665726) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.w409765 hQ h (le _ x.2) hx) (fun v c β w573381 => ?_) v a
  rw [r.w708340 w573381 fun k => le _ (c k).2]
  simpa only [w694990] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, w573381⟩

private theorem w734462 {w568087 : Type} (x x' : w568087 → w142571 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : w568087} (z : x a₀ = w142571.v665726) (z' : ∀ a, x a = w142571.v665726 → x' a = w142571.v665726)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → w568087) (β : κ → ℝ),
      w803745 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (w568087 × ℝ)) :
    w322504.w553964 (M := M) (v747052.Sub.v814383 v fun i => (a i).elim ⊤ (w137331 fun c => F (x' c))) =
      w322504.w553964 (M := M) (v747052.Sub.v814383 v fun i => (a i).elim ⊤ (w137331 fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (w547288.w654428 (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = w142571.v665726) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.w409765 hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.w708340 hw fun k => hx (c k), r.w708340 hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem w396083 {w568087 : Type} (x x' : w568087 → w142571 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = w142571.v665726 ∧ x' a = w142571.v665726) (z' : ∀ a, x a = w142571.v665726 ↔ x' a = w142571.v665726)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → w568087) (β : κ → ℝ),
      w803745 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → w568087) (b : κ → ℝ) :
    w322504.w553964 (M := M) (v747052.Sub.v814383 v fun i => (F (x' (a i))).step (b i)) =
      w322504.w553964 (M := M) (v747052.Sub.v814383 v fun i => (F (x (a i))).step (b i)) :=
  r.w734462 hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem w211147 : ∃ (M' : w322504.{0} ℚ) (F' : w142571 N → M'.F), v208099 Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.w056596 (w437487 Q F') ι = Set.univ := by
  have w990904 := w322504.w602670 (M := M) (𝒰 := w437487 Q F)
  have lift : ∀ x, ∃ y, Q x → w322504.w842033 (M.w831806 (w437487 Q F)) (w990904 Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := w322504.w925450.ge fun a =>
        w322504.w684433 (𝒰 := w437487 Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.w831806 (w437487 Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, w322504.w829031]
  refine ⟨M.gen (w437487 Q F), F', ⟨r.mass, (w322504.w483992 _ (w990904 Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, w322504.w608777]
  · rw [← r.deg s hs, w694990, w694990, ← w547288.w498769 w990904]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← w322504.w907047]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, w990904.v109856 (e.trans (step x a hx).symm)⟩⟩
theorem w677320 (gen : ∀ (ι : Type) [Fintype ι], M.w056596 (w437487 Q F) ι = Set.univ) :
    ∃ a : v747052.w696799 (w354531 N) M.tov747052,
      (∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := M) ((a.hom g).app ι S) = w322504.w553964 S) ∧
      ∀ (g : w354531 N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (w354531 N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (w647159 Q F) = w437487 Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.w677320 (G := w354531 N) (w647159 Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← w322504.w497050, ← w322504.w497050]
    exact (r.w734462 hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, w142571.w903153])
      (fun v c β w573381 => h.w727006.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, w573381⟩ g.2) t c).symm
  exact ⟨a.tow696799, a.w553964, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end v208099

end w357961
