module
public import P.M70853
import P.M82066
import P.M69555
import P.M64012

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [w855532 N] [DecidableEq N] {Q : w142571 N → Prop} {J f : w473935 N} {Δ : ℕ → w473935 N}

namespace w733841
variable (R : w733841 Q f)
variable (hQ : w518198 Q) (hf : v602443 Q f) (hp : w478303 Q f) {x : w142571 N}

include hQ hf hp
private theorem w217317 : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
private theorem w687136 (hx : Q x) (β t : ℝ) : R.w025756 x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.w217317 hQ hf hp) (R.T.w647272 _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))
theorem w094537 (hx : Q x) (β : ℝ) : Antitone (R.w025756 x β) := fun s _ hst =>
  le_inf inf_le_left (R.w623520 hQ hf hp hx (Real.exp_pos s) (Real.exp_le_exp.2 hst) β)
private theorem w676975 (hx : Q x) (β : ℝ) : R.T.w622294 (Set.range (R.w025756 x β)) (R.w617739 x β) ∧
    ∀ φ, R.T.tow924590.w623087 atTop (R.w025756 x β) fun _ => R.T.w247121 φ (R.w617739 x β) :=
  v556251.w281191 (R.w687136 hQ hf hp hx β) (R.w094537 hQ hf hp hx β)
private theorem w120979 (hx : Q x) (β : ℝ) : R.w617739 x β ∈ R.T.C Unit := (R.w676975 hQ hf hp hx β).1.1
private theorem w764193 (hx : Q x) (β t : ℝ) : R.w617739 x β ≤ R.w025756 x β t :=
  (R.w676975 hQ hf hp hx β).1.2.1 _ ⟨t, rfl⟩
private theorem w473988 (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.w282760 (R.w617739 x β) φ = φ * w228818 x.norm β := by
  refine tendsto_nhds_unique (v556251.w711344 (R.w120979 hQ hf hp hx β) (R.w764193 hQ hf hp hx β)
    ((R.w676975 hQ hf hp hx β).2 φ)) (((w886614 x.norm β hφ).comp
      Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [Function.comp_apply, w025756, R.w903863 hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ,
    (hQ.plus hx).w946668 (Real.exp_pos t)]
theorem w696797 (hx : Q x) (β : ℝ) :
    R.T.v229830 (R.w617739 x β) ∧ R.T.v857391 (R.w617739 x β) = w228818 x.norm β := by
  have e : R.T.v857391 (R.w617739 x β) = w228818 x.norm β := (R.w473988 hQ hf hp hx β zero_le_one).trans
      (one_mul _)
  refine ⟨(v556251.w482162 (R.w120979 hQ hf hp hx β) ?_).2 fun φ hφ => by
    rw [e, R.w473988 hQ hf hp hx β hφ], e⟩
  rw [v556251.w972527]
  exact (R.w764193 hQ hf hp hx β 0).trans inf_le_left
theorem w185364 (hx : Q x) : Antitone (R.w617739 x) := fun β β' h =>
  (R.w676975 hQ hf hp hx β).1.2.2 _ (R.w120979 hQ hf hp hx β') (by
    rintro _ ⟨t, rfl⟩
    exact (R.w764193 hQ hf hp hx β' t).trans (inf_le_inf_left _ (v556251.w884251
      (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t))))))
set_option linter.unusedVariables false in
theorem w822552 (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.w617739 (x.v563462 ξ) (ξ * β) = R.w617739 x β := by
  have e : R.w025756 (x.v563462 ξ) (ξ * β) = R.w025756 x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [Function.comp_apply, w025756, w142571.w429633, Real.exp_add, Real.exp_log hξ,
        mul_assoc]
  simp only [w617739, e, (add_right_surjective (Real.log ξ)).range_comp]
theorem w732028 (β : ℝ) : R.w617739 w142571.v665726 β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨hP, hr⟩ := R.w696797 hQ hf hp hQ.zero β
  rw [w142571.w895962, w493911] at hr
  split_ifs at hr ⊢
  · refine (hP.v561332 v556251.w891229.1 ?_ ?_).trans (v556251.w972527 _)
    · rw [v556251.w972527]; exact (R.w764193 hQ hf hp hQ.zero β 0).trans inf_le_left
    · rw [hr, v556251.w891229.2]; simp
  · exact (v556251.w762388.1.v561332 hP bot_le (by rw [hr, v556251.w762388.2])).symm
theorem w807556 (hx : Q x) : R.T.w171192 (Set.range fun β => R.T.w857491 (-β) (R.w617739 x β)) (R.U x) := by
  have hr := R.w696797 hQ hf hp hx
  have hi : ∀ b, R.T.v857391 (R.w617739 x b) - (if b < 0 then (Fintype.card Unit : ℝ) else 0) =
      w228818 x.norm b - if b < 0 then 1 else 0 := fun b => by simp [(hr b).2]
  obtain ⟨n, hn, hs, w573381⟩ := v556251.w817543 (fun b => (hr b).1) (R.w185364 hQ hf hp hx)
    ((w218560 x.norm).congr (.of_forall fun b => (hi b).symm))
  have hU := R.mem x hx
  have le : n ≤ R.U x := hs.2.2 _ hU (by
    rintro _ ⟨b, rfl⟩
    have h1 : R.w617739 x b ≤ R.T.w857491 b (R.U x) := by
      simpa [w025756, w142571.w955736] using (R.w764193 hQ hf hp hx b 0).trans inf_le_right
    calc R.T.w857491 (-b) (R.w617739 x b) ≤ R.T.w857491 (-b) (R.T.w857491 b (R.U x)) :=
          (v556251.w369498 _ (R.w120979 hQ hf hp hx b) (R.T.w647272 _ _ hU)).2 h1
      _ = R.U x := by rw [← v556251.w571527 _ _ hU, neg_add_cancel, v556251.w033000 hU])
  have h0 := (R.w903584 hQ hf (fun I y y' ϑ h h' h'' => (hp I y y' ϑ h h' h'').le)
      hx).choose_spec.2
  have w961853 : R.T.tow738040.w907786 n = 0 := by
    rw [w573381]; exact (integral_congr_ae (.of_forall hi)).trans (w812549 _)
  obtain rfl : n = R.U x := by
    by_contra w713276
    exact (R.T.tow738040.w391940 Unit (show (⟨n, hn⟩ : R.T.L Unit) < ⟨R.U x, R.w213857 hx⟩ from
      lt_of_le_of_ne le fun h => w713276 (congrArg Subtype.val h))).ne (w961853.trans h0.symm)
  exact hs
theorem w520897 (a : R.T.w696799 (w354531 N)) (ha : ∀ (g : w354531 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : w354531 N) (hx : Q x) (β : ℝ) : a.app g (R.w617739 x β) = R.w617739 (x.move g.1) β := by
  have ho : a.app g R.T.o = R.T.o := by simpa [v556251.w972527] using a.o g Unit
  have e : a.app g '' Set.range (R.w025756 x β) = Set.range (R.w025756 (x.move g.1) β) := by
    rw [← Set.range_comp]; congr 1; funext t
    have hs := hQ.scale hx (Real.exp_pos t)
    rw [Function.comp_apply, w025756, w025756, a.v467638 g (R.w217317 hQ hf hp) (R.T.w647272 _ _ (R.mem _ hs)),
      a.w857491 _ _ _ (R.mem _ hs), ha g _ hs, w142571.w705097, ho]
  have h := a.w024594 g (by rintro _ ⟨t, rfl⟩; exact R.w687136 hQ hf hp hx β t) (R.w676975 hQ hf
      hp hx β).1
  rw [e] at h
  refine h.v633342 ?_
  rw [w617739, v556251.w891779]
  split_ifs with hc
  exacts [hc.choose_spec, absurd ⟨_, h⟩ hc]
private theorem w636376 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → w142571 N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.w282760 (v747052.Sub.v814383 v fun i => R.w025756 (y i) (b i) t) φ) atTop
      (𝓝 (R.T.w282760 (v747052.Sub.v814383 v fun i => R.w617739 (y i) (b i)) φ)) :=
  v556251.w711344 (v556251.w603950 v fun i => R.w120979 hQ hf hp (hy i) (b i))
    (fun t => Finset.sup_mono_fun fun i _ => v747052.Sub.w766337 _ (R.w764193 hQ hf hp (hy i) (b i) t))
    (v556251.w559696 v fun i => (R.w676975 hQ hf hp (hy i) (b i)).2 φ)
set_option linter.unusedVariables false in
theorem w012813 {w568087 : Type} (x x' : w568087 → w142571 N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = w142571.v665726 ∧ x' a = w142571.v665726) (c : ℝ) (hc : 0 < c)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → w568087) (ξ β : κ → ℝ),
      (∀ i, 0 < ξ i) → w803745 v → f ⟨v, fun i => (x' (a i)).v563462 (ξ i), fun i => c * β i⟩ =
        c * f ⟨v, fun i => (x (a i)).v563462 (ξ i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → w568087) (b : κ → ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.w282760 (v747052.Sub.v814383 v fun i => R.w617739 (x' (a i)) (c * b i)) (c * φ) =
      c * R.T.w282760 (v747052.Sub.v814383 v fun i => R.w617739 (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have ho := R.w217317 hQ hf hp
  have hs : ∀ {y : w142571 N}, Q y → ∀ t, Q (y.v563462 (Real.exp t)) := fun hy t => hQ.scale hy
      (Real.exp_pos t)
  let V : (w568087 × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.w857491 p.2 (R.U ((x p.1.1).v563462 (Real.exp
      p.1.2)))
  let V' : (w568087 × ℝ) × ℝ → R.T.Sub Unit := fun p => R.T.w857491 (c * p.2) (R.U ((x' p.1.1).v563462 (Real.exp
      p.1.2)))
  have hvol := fun {ι : Type} [Fintype ι] (E P : w801853 ℤ _ ι) => w801853.w819844 R.T.tow738040
      R.T.tow738040 V V'
    (fun p => v556251.w366062 _ (R.w213857 (hs (hx _) _))) (fun p => v556251.w366062 _ (R.w213857 (hs
        (hx' _) _)))
    (⟨c, hc.le⟩ : ℝ≥0) (fun v α w573381 =>
    R.w897175 hQ (fun p : w568087 × ℝ => (x p.1).v563462 (Real.exp p.2)) (fun p => (x' p.1).v563462
        (Real.exp p.2))
      (fun p => hs (hx _) _) (fun p => hs (hx' _) _) ⟨(a₀, 0), by simp [h₀, h₀', w142571.w955736]⟩ c
      (fun v a β w573381 => e v (fun i => (a i).1) (fun i => Real.exp (a i).2) β (fun i => Real.exp_pos
          _) w573381) hc v w573381
      (fun j => (α j).1) (fun j => (α j).2)) E P
  have key : ∀ t, R.T.w282760 (v747052.Sub.v814383 v fun i => R.w025756 (x' (a i)) (c * b i) t) (c * φ) =
      c * R.T.w282760 (v747052.Sub.v814383 v fun i => R.w025756 (x (a i)) (b i) t) φ := fun t => by
    obtain ⟨P, hP⟩ := w801853.w148252 (R := ℤ) (((a₀, 0), φ) : (w568087 × ℝ) × ℝ) ρ
    obtain ⟨E, hE⟩ := w801853.w517662 v
      (fun i => .w636857 1 (.gen (((a₀, 0), 0) : (w568087 × ℝ) × ℝ)) (.gen ((a i, t), Real.exp t * b
          i))) P
    have h := (hvol E P).2
    have hm : ∀ i, Real.exp t * (c * b i) = c * (Real.exp t * b i) := fun i => mul_left_comm _ _ _
    rw [hE, hE, hP, hP] at h
    simp only [V, V', w801853.eval, v747052.Sub.w814341, h₀, h₀', Real.exp_zero, w142571.w955736, R.U_zero,
      mul_zero, v556251.w033000 ho, w924590.w899563] at h
    simp only [v556251.w282760, w025756, hm, v556251.w943659 _ ho]
    rw [h, ENNReal.toReal_mul]
    exact congrArg (· * _) (ENNReal.coe_toReal _)
  exact tendsto_nhds_unique (R.w636376 hQ hf hp v (fun i => hx' (a i)) (fun i => c * b i)
      (c * φ))
    (((R.w636376 hQ hf hp v (fun i => hx (a i)) b φ).const_mul c).congr fun t => (key
        t).symm)
end w733841

end w357961
