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
private theorem w962907 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    (w911996.v908891 x x' ϑ).v225906 Q :=
  ⟨fun b => by cases b <;> simpa [w911996.v908891], fun _ => ⟨true, fun _ => by simp [w911996.v908891]⟩⟩

include r in
private theorem w708340 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (w573381 : w803745 v) {x : κ → w142571 N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) :
    w083718 v (fun i => F (x i)) β = J ⟨v, x, β⟩ := by
  rw [← r.deg (⟨v, x, β⟩ : w911996 N ρ κ) ⟨hx, w573381⟩, w694990]

include r h in
private theorem w745794 {x : w142571 N} (hx : Q x) : (F x).v463997 = 0 := by
  have w573381 : (w911996.v930599 (fun _ : Unit => x) fun _ => 0).v225906 Q :=
    ⟨fun _ => hx, fun j => ⟨j, fun j' => by simp [w911996.v930599]⟩⟩
  have e := h.w727006.diag (fun _ : Unit => x) (fun _ => 0) fun _ => hx
  rw [← r.deg _ w573381, w694990] at e
  simpa [w911996.v930599, w933597 r.mass] using e

include r hQ h
theorem w845403 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (w911996.v908891 x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂w560912.w663959 (F x) (F x') := by
  have hm : (w560912.w663959 (F x) (F x')).real Set.univ = 1 := by rw [w560912.w650176]; exact r.mass
  have i₂ := w560912.w495244 (F x) (F x')
  calc J (w911996.v908891 x x' ϑ) = w083718 (fun _ _ => 1) (fun b => if b = true then F x' else F x)
        (fun b => if b = true then ϑ else 0) := by
        rw [← r.deg _ (w962907 hx hx' ϑ), w694990]
        congr 1
        funext b
        cases b <;> rfl
    _ = ∫ p, (p.2 + ϑ + max (p.1 - p.2 - ϑ) 0) ∂w560912.w663959 (F x) (F x') := by
        rw [w636193 r.mass]
        refine integral_congr_ae (.of_forall fun p =>
          show max p.1 (p.2 + ϑ) = p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 from ?_)
        rw [← max_add_add_left]
        congr 1 <;> ring
    _ = _ := by
        have i₁ : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (w560912.w663959 (F x) (F x')) :=
          i₂.add (integrable_const ϑ)
        have i₃ : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (w560912.w663959 (F x) (F x')) :=
          ((((w560912.w317781 _ _).sub (w560912.w039952 _ _)).integrable one_le_two).sub
            (integrable_const ϑ)).pos_part
        rw [integral_add i₁ i₃, integral_add i₂ (integrable_const ϑ), integral_const, hm,
          ← w560912.w734201, w745794 r h hx', one_smul, zero_add]

private theorem w921243 {x : w142571 N} (hx : Q x) :
    (F x).v008408 = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine w547288.w198750 fun ϑ => ?_
  have e := h.pair I x w142571.v665726 ϑ hx hQ.zero hI.w742381
  rw [w845403 r hQ h hx hQ.zero, hI.w262073, r.zero, w547288.w876408] at e
  linarith

private theorem w394196 {x x' : w142571 N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (w370961 : 0 ≤ ϑ) :
    J (w911996.v908891 x x' ϑ) - ϑ = w560912.w282760 (F x) (F x') ϑ := by
  rw [w845403 r hQ h hx hx', w560912.w888895 _ _ _ w370961]
  ring
theorem w818045 {x : w142571 N} (hx : Q x) (b : ℝ) : w322504.w553964 ((F x).step b) = w228818 x.norm b := by
  rw [← w322504.w230914, ← w560912.w212221, w921243 r hQ h hx, w547288.w510837]
theorem w409765 {x : w142571 N} (hx : Q x) (h0 : x ≠ w142571.v665726) (b : ℝ) : (F x).v008408 {b} = 0 := by
  rw [w921243 r hQ h hx]
  exact w547288.w917303 (fun e => h0 ((hQ.plus hx).v627964.1 e)) b
theorem v758105 {x x' : w142571 N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (w911996.v908891 x x' ϑ) - ϑ) + (J (w911996.v908891 x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (w911996.v908891 x x' ϑ) - ϑ) + (J (w911996.v908891 x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => (J (w911996.v908891 x x' ϑ) - ϑ) + (J (w911996.v908891 x' x ϑ) - ϑ))
      (fun ϑ => w560912.w282760 (F x) (F x') ϑ + w560912.w282760 (F x') (F x) ϑ) (Set.Ioi 0) := fun ϑ w370961 => by
    simp only [w394196 r hQ h hx hx' (le_of_lt w370961), w394196 r hQ h hx' hx (le_of_lt w370961)]
  have i₁ := w560912.w119537 (F x) (F x')
  have i₂ := w560912.w119537 (F x') (F x)
  refine ⟨(i₁.add i₂).congr_fun e.symm measurableSet_Ioi, ?_⟩
  have nn : 0 ≤ ∫ ϑ in Set.Ioi 0, (w560912.w282760 (F x) (F x') ϑ + w560912.w282760 (F x') (F x) ϑ) :=
    integral_nonneg fun _ => add_nonneg (integral_nonneg fun _ => w919496.w858848 _ _)
      (integral_nonneg fun _ => w919496.w858848 _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi e, w560912.w299754,
    Real.sq_sqrt (mul_nonneg zero_le_two nn)]
theorem w762187 {x x' : w142571 N} (hx : Q x) (hx' : Q x') : J (w911996.v908891 x x' 0) ≤ dist (F x) (F x') := by
  simp only [w845403 r hQ h hx hx', zero_add, sub_zero, w560912.w848414]
  exact w560912.w756970 (L := M.Sub Unit) r.mass _ _
theorem w075569 {I : Finset N} {x x' : w142571 N} (hx : Q x) (hx' : Q x') (hc : w142571.w882850 I x x') :
    dist (F x) (F x') = w142571.w368385 I x x' := by
  have sym : w142571.w368385 I x' x = w142571.w368385 I x x' := by
    simp only [w142571.w368385, ← neg_sub (x.v538031 I _), neg_sq]
  have e : Set.EqOn (fun ϑ => (J (w911996.v908891 x x' ϑ) - ϑ) + (J (w911996.v908891 x' x ϑ) - ϑ))
      (fun ϑ => w480239 (w142571.w368385 I x x') ϑ + w480239 (w142571.w368385 I x x') ϑ)
      (Set.Ioi 0) := fun ϑ _ => by
    simp only [h.pair I x x' ϑ hx hx' hc, h.pair I x' x ϑ hx' hx hc.symm, sym, add_sub_cancel_left]
  have d := (v758105 r hQ h hx hx').2
  rw [setIntegral_congr_fun measurableSet_Ioi e, w547288.w968456] at d
  exact (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 d
theorem w499633 {x : w142571 N} (hx : Q x) : (F x).v463997 = 0 ∧ w225675 (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ⟨w745794 r h hx, ?_⟩
  rw [w225675, ← r.zero, w075569 r hQ h hx hQ.zero hI.w742381, hI.w262073]
theorem w414092 {x : w142571 N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.v563462 ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have w474137 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hs : Q (x.v563462 ξ) := hQ.scale hx w474137
  have s₁ : x.v563462 1 = x := funext fun t => by simp [w142571.v563462]
  have c := hI.w789513 w474137 one_pos
  have d := hI.w846101 w474137 one_pos
  rw [s₁] at c d
  refine w547288.w579368 ?_ ?_
  · rw [(w499633 r hQ h hs).2, (w499633 r hQ h hx).2, (hQ.plus hx).w946668 w474137]
  · rw [w075569 r hQ h hs hx c, d, (w499633 r hQ h hx).2]
theorem w103269 {I : Type*} (l : Filter I) (Q' : w142571 N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' w142571.v665726)
    (M' : I → w322504.{0} ℚ) (hM' : ∀ i, (M' i).v296260 = 1) (F' : ∀ i, w142571 N → (M' i).F)
    (h0 : ∀ i, F' i w142571.v665726 = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 N ρ κ), s.v225906 Q' →
      Tendsto (fun i => w445076 (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : w756613 ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => w322504.w553964 (M := M' i) (w.eval (w647159 Q' (F' i)))) l
      (𝓝 (w322504.w553964 (M := M) (w.eval (w647159 Q' F)))) := by
  refine w756613.w727262 l M' (fun i => w647159 Q' (F' i)) M (w647159 Q' F) (fun v a => ?_) w
  refine w547288.w654428 l M' hM' (fun i (c : {x // Q' x}) => F' i c.1) M r.mass
    (fun c => F c.1) (fun c => c.1 = w142571.v665726) (a₀ := ⟨w142571.v665726, z⟩) rfl
    (fun i c (hc : c.1 = _) => show F' i c.1 = 0 by rw [hc, h0])
    (fun c (hc : c.1 = _) => show F c.1 = 0 by rw [hc, r.zero])
    (fun c hc b => w409765 r hQ h (le _ c.2) hc b) (fun v a β w573381 => ?_) v a
  have t := lim ⟨v, fun k => (a k).1, β⟩ ⟨fun k => (a k).2, w573381⟩
  rw [← w708340 r w573381 (fun k => le _ (a k).2) β] at t
  simpa only [w694990] using t

private theorem w734462 {w568087 : Type} (x x' : w568087 → w142571 N) (hx : ∀ a, Q (x a))
    (hx' : ∀ a, Q (x' a)) {a₀ : w568087} (z : x a₀ = w142571.v665726)
    (z' : ∀ a, x a = w142571.v665726 → x' a = w142571.v665726)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → w568087)
      (β : κ → ℝ), w803745 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (w568087 × ℝ)) :
    w322504.w553964 (M := M) (v747052.Sub.v814383 v fun i => (a i).elim ⊤ (w137331 fun c => F (x' c))) =
      w322504.w553964 (M := M) (v747052.Sub.v814383 v fun i => (a i).elim ⊤ (w137331 fun c => F (x c))) := by
  refine tendsto_nhds_unique tendsto_const_nhds (w547288.w654428 (⊤ : Filter Unit)
    (fun _ => M) (fun _ => r.mass) (fun _ c => F (x' c)) M r.mass (fun c => F (x c))
    (fun c => x c = w142571.v665726) z
    (fun _ c hc => show F (x' c) = 0 by rw [z' c hc, r.zero])
    (fun c hc => show F (x c) = 0 by rw [hc, r.zero])
    (fun c hc b => w409765 r hQ h (hx c) hc b) (fun v a β w573381 => ?_) v a)
  show Tendsto (fun _ => w083718 v (fun k => F (x' (a k))) β) ⊤ (𝓝 (w083718 v (fun k => F (x (a k))) β))
  rw [w708340 r w573381 (fun k => hx' (a k)), w708340 r w573381 (fun k => hx (a k)), e v a β w573381]
  exact tendsto_const_nhds

theorem w396083 {w568087 : Type} (x x' : w568087 → w142571 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = w142571.v665726 ∧ x' a = w142571.v665726) (z' : ∀ a, x a = w142571.v665726 ↔ x' a = w142571.v665726)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → w568087) (β : κ → ℝ),
      w803745 v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → w568087) (b : κ → ℝ) :
    w322504.w553964 (M := M) (v747052.Sub.v814383 v fun i => (F (x' (a i))).step (b i)) =
      w322504.w553964 (M := M) (v747052.Sub.v814383 v fun i => (F (x (a i))).step (b i)) := by
  obtain ⟨a₀, h₀, -⟩ := z
  exact w734462 r hQ h x x' hx hx' h₀ (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem w211147 : ∃ (M' : w322504.{0} ℚ) (F' : w142571 N → M'.F), v208099 Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.w056596 (w437487 Q F') ι = Set.univ := by
  classical
  let φ := w322504.w842033 (M.w831806 (w437487 Q F)) (w322504.w602670 Unit)
  have mem : ∀ x, Q x → F x ∈ Set.range φ := fun x hx => by
    rw [w322504.w925450]
    exact fun a => w322504.w684433 (.gen ⟨x, a, hx, rfl⟩)
  let F' : w142571 N → (M.gen (w437487 Q F)).F := fun x => if hx : Q x then (mem x hx).choose else 0
  have hF' : ∀ x, Q x → φ (F' x) = F x := fun x hx => by
    simpa only [F', hx, ↓reduceDIte] using (mem x hx).choose_spec
  refine ⟨_, F', ⟨w322504.w602670.v296260.symm.trans r.mass, ?_, fun s hs => ?_⟩, fun ι _ => ?_⟩
  · refine (w322504.w483992 _ _).injective (?_ : φ (F' w142571.v665726) = φ 0)
    exact (hF' _ hQ.zero).trans (r.zero.trans (w322504.w608777 _ _).symm)
  · rw [← r.deg s hs, w694990, w694990,
      ← w547288.w498769 w322504.w602670 s.v (fun i => F' (s.x i)) s.β]
    exact congrArg (w083718 s.v · s.β) (funext fun i => hF' _ (hs.1 i))
  · refine Set.eq_univ_of_univ_subset ?_
    rw [← w322504.w907047 (𝒰 := w437487 Q F) (ι := ι)]
    refine w322504.w056596.mono fun U hU => w322504.w684433 (.gen ?_)
    obtain ⟨x, a, hx, e⟩ := hU
    refine ⟨x, a, hx, w322504.w602670.v109856 ?_⟩
    rw [e, ← hF' x hx, w322504.w829031]
theorem w677320 (gen : ∀ (ι : Type) [Fintype ι], M.w056596 (w437487 Q F) ι = Set.univ) :
    ∃ a : v747052.w696799 (w354531 N) M.tov747052,
      (∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := M) ((a.hom g).app ι S) = w322504.w553964 S) ∧
      ∀ (g : w354531 N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (w354531 N) ({x // Q x} × ℝ) :=
    { smul := fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have w370625 : Set.range (w647159 Q F) = w437487 Q F := Set.ext fun U =>
    ⟨fun ⟨p, e⟩ => ⟨p.1.1, p.2, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨b, hb⟩ := w322504.w677320 (G := w354531 N) M (w647159 Q F)
      (fun ι _ => by rw [w370625]; exact gen ι) (by
    intro g ι κ _ _ a t
    rw [← w322504.w497050, ← w322504.w497050]
    exact (w734462 r hQ h (fun c : {x // Q x} => c.1) (fun c => c.1.move g.1)
      (fun c => c.2) (fun c => hQ.move c.2 g.2) (a₀ := ⟨w142571.v665726, hQ.zero⟩) rfl
      (fun c (hc : c.1 = _) => show c.1.move g.1 = _ by rw [hc, w142571.w903153])
      (fun v a' β w573381 => h.w727006.move ⟨v, fun i => (a' i).1, β⟩ g.1 ⟨fun i => (a' i).2, w573381⟩ g.2)
      t a).symm)
  exact ⟨b.tow696799, b.w553964, fun g x c hx => hb g (⟨x, hx⟩, c)⟩
end v208099

end w357961
