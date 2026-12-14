module
public import P.M73510
import P.M36795
import P.M31879
import P.M50030
import P.M13429
import P.M44795

@[expose] public section
open scoped NNReal
noncomputable section
namespace w357961.w560388.w043008
open w903466 w080701

section w895936
variable {Γ Δ : Type}

private theorem w865791 {Z : w131897 → Γ} {w847231 : ℕ → w131897 → Δ} {g : ℕ → w328301} (h : w353212 Z w847231 g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => w847231 l ω) Z := by
  induction N with
  | zero => exact (w894829.w473203 (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (w847231 (N + 1)) (v908891 (fun ω (l : Fin (N + 1)) => w847231 l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.v084743 ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] [Fintype Δ]

theorem w775217 {Z : w131897 → Γ} {e : w131897 → Δ} (he : w369767 e) (ind : Indep e Z) {Ξ x a b : W.M.F} (w943557 : v050344 Z Ξ)
    (hx : v050344 (v908891 Z e) x) (hN : w521195 a) (ha : v050344 e a) (hb : v050344 Z b) (w305471 : w623087 Ξ x (a ⊞₂ b))
    (w224517 : ∀ {Θ : Type} (V : w131897 → Θ), Indep V Z →
      ∃ w264715, w560912.w880964 Ξ w264715 ∧ w560912.w746031 Ξ w264715 b ∧ ∀ y, v050344 V y → w560912.w746031 Ξ w264715 y) : w225675 (w831599 Z x) ≤ w225675 b := by
  obtain ⟨w847231, g, rfl, w483730⟩ := w565168.v654149 he ind
  have w628787 := (w616886 w483730 hx).2
  have w052772 := (w616886 w483730 (w565168.w005887 (ha.mono (w894829.w240671 Z _)) (hb.mono (w894829.w918754 Z _)))).2
  rw [w106827 ind (w894829.w656511 Z) hN ha hb, w565168.w606451 hb] at w052772
  have d3 := w115140.w279383 (Ξ := Ξ) w628787 w052772 fun N => by
    obtain ⟨w264715, w234234, w088736, keep⟩ := w224517 _ (w865791 w483730 N)
    refine ⟨Ξ, w264715, w234234, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [w497732, hb _ (w483730.keep i)]
      refine (w352282.w543049 w234234).box _ (keep _ ?_) _ w088736
      exact (w483730.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [w623087, ← w943557 _ (w483730.keep i), w115140.w614683]
      exact w305471
  exact (pow_le_pow_iff_left₀ (w603083 _) (w603083 _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end w895936

section Top
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))}

theorem w121951 (hL : w369767 L) : Indep (w117678 p j ∘ L) (v040221 p j ∘ L) :=
  (w368836.w099685 hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (w368836.w773052 (by simp))
    (w368836.w800284 fun _ _ e => (w368836.w925359 j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem w948107 (L : w131897 → ZMod (p ^ (j + 1))) : w704569 L (v908891 (v040221 p j ∘ L) (w117678 p j ∘ L)) :=
  fun _ _ e => w368836.w770522 fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (w368836.w925359 j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem w291798 (hL : w369767 L) : v050344 (v040221 p j ∘ L) (w532075 W (j + 1) L) :=
  (w140289 _).1.w381257 fun i hi => (w866599 (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← w619936 le j.le_succ, ← w619936 le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem w821106 (hγ : ∀ i, w485894 p (γ i)) (hL : w369767 L) :
    w901719 D (j + 1) γ L = D.w173384 (γ j) (w117678 p j ∘ L) ⊞₂ w901719 D j γ (v040221 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (w368836.w775807 hL)
  rw [w901719, w368836.w447227 flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), w661912]
  refine congrArg _ (w352282.w660159 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (w480008 (Finset.mem_range.1 hi) j.le_succ _).symm

theorem w535709 (hγ : ∀ i, w485894 p (γ i)) (hL : w369767 L) {Θ : Type} (V : w131897 → Θ)
    (hV : Indep V (v040221 p j ∘ L)) : ∃ w264715, w560912.w880964 (w532075 W (j + 1) L) w264715 ∧
      w560912.w746031 (w532075 W (j + 1) L) w264715 (w901719 D j γ (v040221 p j ∘ L)) ∧ ∀ y, v050344 V y → w560912.w746031 (w532075 W (j + 1) L) w264715 y := by
  obtain ⟨e, he, ind⟩ := w264918 (ZMod p) (hV.2.1.v908891 hV.1)
  obtain ⟨g, move, keep⟩ := w894829.w855205 (w368836.w143573 hL j.lt_succ_self) he (w121951 hL) (w894829.w473203 ind)
  have hL' := hL.w205776 g
  have low : v040221 p j ∘ w205776 g L = v040221 p j ∘ L := keep
  have top : w117678 p j ∘ w205776 g L = e := move
  have w211100 : Indep (w205776 g L) V := (ind.v084743 hV.symm).1.mono
    (fun _ _ e => w948107 (w205776 g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.w503276 w211100
  obtain ⟨w224517, -, -, w990904, w882600⟩ := w802348 (D := D) hL' hB
  have w118672 : w532075 W (j + 1) (w205776 g L) = w532075 W (j + 1) L := by
    rw [← w077661 _ g L hL, w291798 hL g keep]
  rw [w118672] at w224517 w990904 w882600
  refine ⟨_, w224517, ?_, fun y hy => w882600 y (hy.v187697 off)⟩
  have up : w901719 D j γ (v040221 p j ∘ w205776 g L) = _ := w540388 j.le_succ hγ hL'
  rw [← low, up]
  refine w990904 _ fun i => ?_
  split_ifs
  exacts [hγ i, w485894.const 0]

theorem w550225 (hγ : ∀ i, w485894 p (γ i)) (hL : w369767 L) {x : W.M.F} (hx : v050344 L x)
    (w305471 : w623087 (w532075 W (j + 1) L) x (w901719 D (j + 1) γ L)) :
    w225675 (w831599 (v040221 p j ∘ L) x) ≤ w225675 (w901719 D j γ (v040221 p j ∘ L)) := by
  have top := w368836.w143573 hL j.lt_succ_self
  rw [w821106 hγ hL] at w305471
  exact w775217 top (w121951 hL) (w291798 hL) (hx.mono (w948107 L)) ((D.w228972 (hγ j)).w252960 _ top)
    ((D.eqv _ (hγ j)).v062926 top) ((w309439 hγ).eqv.v062926 (hL.comp (w884073 j.le_succ))) w305471
    (w535709 hγ hL)
end Top

end w357961.w560388.w043008
