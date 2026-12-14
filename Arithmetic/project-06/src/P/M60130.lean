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

include hQ in
private theorem w217317 : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
private theorem w687136 (hx : Q x) (β t : ℝ) : R.w025756 x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.w217317 hQ) (R.T.w647272 _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))

include hQ hf hp
theorem w094537 (hx : Q x) (β : ℝ) : Antitone (R.w025756 x β) := fun t _ h =>
  le_inf inf_le_left (R.w623520 hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
private theorem w359947 (hx : Q x) (β : ℝ) : R.T.w622294 (Set.range (R.w025756 x β)) (R.w617739 x β) :=
  (v556251.w281191 (R.w687136 hQ hx β) (R.w094537 hQ hf hp hx β)).1
private theorem w120979 (hx : Q x) (β : ℝ) : R.w617739 x β ∈ R.T.C Unit := (R.w359947 hQ hf hp hx β).1
private theorem w764193 (hx : Q x) (β t : ℝ) : R.w617739 x β ≤ R.w025756 x β t := (R.w359947 hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
private theorem w492868 (hx : Q x) (β φ : ℝ) :
    R.T.tow924590.w623087 atTop (R.w025756 x β) fun _ => R.T.w247121 φ (R.w617739 x β) :=
  (v556251.w281191 (R.w687136 hQ hx β) (R.w094537 hQ hf hp hx β)).2 φ
private theorem w473988 (hx : Q x) (β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.w282760 (R.w617739 x β) φ = φ * w228818 x.norm β := by
  refine tendsto_nhds_unique
    (v556251.w711344 (R.w120979 hQ hf hp hx β) (R.w764193 hQ hf hp hx β) (R.w492868 hQ hf hp hx β φ))
    (((w886614 x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [w025756, R.w903863 hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).w946668 (Real.exp_pos t),
    Function.comp_apply]
theorem w696797 (hx : Q x) (β : ℝ) :
    R.T.v229830 (R.w617739 x β) ∧ R.T.v857391 (R.w617739 x β) = w228818 x.norm β := by
  have rk : R.T.v857391 (R.w617739 x β) = w228818 x.norm β := (R.w473988 hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho : R.w617739 x β ≤ R.T.o.pow Unit := (R.w764193 hQ hf hp hx β 0).trans (inf_le_left.trans (v747052.Sub.w972527 _).ge)
  exact ⟨(v556251.w482162 (R.w120979 hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.w473988 hQ hf hp hx β hφ, rk⟩
theorem w185364 (hx : Q x) : Antitone (R.w617739 x) := fun β β' h => by
  refine (R.w359947 hQ hf hp hx β).2.2 _ (R.w120979 hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.w764193 hQ hf hp hx β' t).trans (inf_le_inf_left _ (v556251.w884251
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
set_option linter.unusedVariables false in
theorem w822552 (hx : Q x) {ξ : ℝ} (hξ : 0 < ξ) (β : ℝ) : R.w617739 (x.v563462 ξ) (ξ * β) = R.w617739 x β := by
  have e : R.w025756 (x.v563462 ξ) (ξ * β) = R.w025756 x β ∘ fun t => t + Real.log ξ := by
    funext t
    simp only [w025756, Function.comp_apply, Real.exp_add, Real.exp_log hξ, w142571.w429633, mul_assoc]
  rw [w617739, w617739, e, (add_right_surjective _).range_comp]
theorem w732028 (β : ℝ) : R.w617739 w142571.v665726 β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.w696797 hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).v627964.2 rfl, w493911] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.v561332 v556251.w891229.1 pure.2.1 ?_).trans (v747052.Sub.w972527 _)
    rw [v556251.w891229.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (v556251.w762388.1.v561332 pure bot_le (rk.trans v556251.w762388.2.symm).le).symm
theorem w807556 (hx : Q x) : R.T.w171192 (Set.range fun β => R.T.w857491 (-β) (R.w617739 x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.w696797 hQ hf hp hx β).2
  obtain ⟨n, hn, sup, w907786⟩ := v556251.w817543 (fun β => (R.w696797 hQ hf hp hx β).1)
    (R.w185364 hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using w218560 _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, w812549] at w907786
  obtain ⟨-, -, w151938⟩ := R.w903584 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le : n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h : R.w617739 x β ≤ R.T.w857491 β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, w142571.w955736] using (R.w764193 hQ hf hp hx β 0).trans inf_le_right
    have := (v556251.w369498 (-β) (R.w120979 hQ hf hp hx β) (R.T.w647272 _ _ hC)).2 h
    rwa [← v556251.w571527 _ _ hC, neg_add_cancel, v556251.w033000 hC] at this
  exact v556251.w507113 hn (R.w213857 hx) le (w151938.trans w907786.symm).le ▸ sup
theorem w520897 (a : R.T.w696799 (w354531 N)) (ha : ∀ (g : w354531 N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g : w354531 N) (hx : Q x) (β : ℝ) : a.app g (R.w617739 x β) = R.w617739 (x.move g.1) β := by
  have e : ∀ t, a.app g (R.w025756 x β t) = R.w025756 (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [v747052.Sub.w972527] at ho
    rw [w025756, a.v467638 g (R.w217317 hQ) (R.T.w647272 _ _ (R.mem _ hs)), ho, a.w857491 g _ _ (R.mem _ hs), ha g _ hs,
      w142571.w705097, w025756]
  have := a.w024594 g (Set.forall_mem_range.2 (R.w687136 hQ hx β)) (R.w359947 hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.w025756 x β = _ from funext e] at this
  exact this.v633342 (R.w359947 hQ hf hp (hQ.move hx g.2) β)
private theorem w636376 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {y : κ → w142571 N}
    (hy : ∀ i, Q (y i)) (b : κ → ℝ) (φ : ℝ) :
    Tendsto (fun t => R.T.w282760 (v747052.Sub.v814383 v fun i => R.w025756 (y i) (b i) t) φ) atTop
      (𝓝 (R.T.w282760 (v747052.Sub.v814383 v fun i => R.w617739 (y i) (b i)) φ)) :=
  v556251.w711344 (v556251.w603950 v fun i => R.w120979 hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => v747052.Sub.w766337 _ (R.w764193 hQ hf hp (hy i) _ t))
    (v556251.w559696 v fun i => R.w492868 hQ hf hp (hy i) _ φ)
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
  refine tendsto_nhds_unique (R.w636376 hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.w636376 hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x : w568087 → w142571 N) (p : w568087 × Set.Ioi (0 : ℝ)) : w142571 N := (x p.1).v563462 p.2
  let U (p : (w568087 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.w857491 p.2 (R.U (y x p.1))
  let U' (p : (w568087 × Set.Ioi (0 : ℝ)) × ℝ) := R.T.w857491 (c * p.2) (R.U (y x' p.1))
  have hy : ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy' : ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀ : w568087 × Set.Ioi (0 : ℝ) := (a₀, ⟨1, one_pos⟩)
  have z : y x p₀ = w142571.v665726 ∧ y x' p₀ = w142571.v665726 := by simp only [y, p₀, w142571.w955736, h₀, h₀', and_self]
  have ho := R.w217317 hQ
  obtain ⟨B, hB⟩ := w801853.w148252.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := w801853.w517662.{0} v (fun i => (w801853.gen (p₀, 0)).w636857 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t * b i))) B
  have key := (w801853.w819844 R.T.tow738040 R.T.tow738040 U U' (fun p => v556251.w366062 _ (R.w213857 (hy _)))
    (fun p => v556251.w366062 _ (R.w213857 (hy' _))) ⟨c, hc.le⟩
    (fun v α w573381 => R.w897175 hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β w573381 => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) w573381) hc v w573381
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, w801853.eval, w924590.w899563, U, U', z.1, z.2, R.U_zero, mul_zero, v556251.w033000 ho,
    v747052.Sub.w814341, ← v556251.w943659 _ ho, mul_left_comm c] at key
  simp only [v556251.w282760, w025756]
  rw [key, ENNReal.toReal_mul]
  rfl
end w733841

end w357961
