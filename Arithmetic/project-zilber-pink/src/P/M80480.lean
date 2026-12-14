module
public import P.M37555
import P.M36795
import P.M31879
import P.M50030
import P.M60858
import P.M44795

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w560388.w043008
open _root_.w357961
open w903466 w080701

section w895936
variable {Γ Δ : Type}

private theorem w865791 {Z : w131897 → Γ} {w847231 : ℕ → w131897 → Δ} {g : ℕ → w328301} (h : w353212 Z w847231 g)
    (N : ℕ) : Indep (fun ω (l : Fin (N + 1)) => w847231 l ω) Z := by
  induction N with
  | zero =>
    refine (w894829.w473203 (h.ind 0)).mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    rw [Fin.fin_one_eq_zero l]
    exact e
  | succ N ih =>
    refine ((h.ind (N + 1)).v084743 ih.symm).2.symm.mono (fun _ _ e => funext fun l => ?_)
      fun _ _ e => e
    refine Fin.lastCases ?_ (fun l => ?_) l
    exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) l]

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] [Fintype Δ]

theorem w775217 {Z : w131897 → Γ} {e : w131897 → Δ} (he : w369767 e) (ind : Indep e Z) {Ξ x a b : W.M.F}
    (w943557 : v050344 Z Ξ) (hx : v050344 (v908891 Z e) x) (hN : w521195 a) (ha : v050344 e a) (hb : v050344 Z b)
    (w305471 : w623087 Ξ x (a ⊞₂ b))
    (w224517 : ∀ {Θ : Type} (V : w131897 → Θ), Indep V Z →
      ∃ w264715, w560912.w880964 Ξ w264715 ∧ w560912.w746031 Ξ w264715 b ∧ ∀ y, v050344 V y → w560912.w746031 Ξ w264715 y) :
    w225675 (w831599 Z x) ≤ w225675 b := by
  obtain ⟨w847231, g, rfl, h⟩ := w565168.v654149 he ind
  have ly := (w616886 h (w565168.w005887 (ha.mono (w894829.w240671 Z _))
    (hb.mono (w894829.w918754 _ (w847231 0))))).2
  rw [w106827 ind (fun _ _ e => e) hN ha hb, w565168.w606451 hb] at ly
  have bound := w115140.w279383 (Ξ := Ξ) (w616886 h hx).2 ly fun N => by
    obtain ⟨w264715, o, w091031, w983981⟩ := w224517 _ (w865791 h N)
    refine ⟨Ξ, w264715, o, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [w497732, hb _ (h.keep i)]
      refine (w352282.w543049 o).box _ (w983981 _ ?_) _ w091031
      have w379032 : v050344 (w847231 i) (g i • a) := by simpa only [h.move] using ha.smul (g i)
      exact w379032.mono fun ω ω' e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [w623087, ← w943557 _ (h.keep i), w115140.w614683]
      exact w305471
  nlinarith [w603083 (w831599 Z x), w603083 b, sq_nonneg (w831518 Ξ (w831599 Z x) b)]

end w895936

section Top
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))}

private theorem w125467 :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (w117678 p j x, v040221 p j x) := fun x y e =>
  w368836.w770522 fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (w368836.w925359 j.le_succ).1 (congrArg Prod.snd e) i hi
    · exact congrArg Prod.fst e

private theorem w245101 :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (w117678 p j x, v040221 p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2
    ⟨w125467, by simp only [Fintype.card_prod, ZMod.card, pow_succ, mul_comm]⟩

theorem w121951 (hL : w369767 L) : Indep (w117678 p j ∘ L) (v040221 p j ∘ L) :=
  w115140.w882778 (w368836.w879404 hL w245101)

theorem w948107 (L : w131897 → ZMod (p ^ (j + 1))) :
    w704569 L (v908891 (v040221 p j ∘ L) (w117678 p j ∘ L)) :=
  fun _ _ e => w125467 (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e))

theorem w291798 (hL : w369767 L) : v050344 (v040221 p j ∘ L) (w532075 W (j + 1) L) :=
  (w140289 _).1.w381257 fun i hi => (w866599 (hL.1.comp _)).mono fun _ _ e => by
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simpa only [Function.comp, w619936 hi j.le_succ] using congrArg (v040221 p i) e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem w821106 (hγ : ∀ i, w485894 p (γ i)) (hL : w369767 L) :
    w901719 D (j + 1) γ L = D.w173384 (γ j) (w117678 p j ∘ L) ⊞₂ w901719 D j γ (v040221 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (w368836.w775807 hL)
  unfold w901719
  rw [w368836.w447227 flat fun i hi => mem (γ i) ⟨i, hi⟩ (hγ i), w661912]
  refine congrArg _ (w352282.w660159 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (w480008 (Finset.mem_range.1 hi) j.le_succ _).symm

theorem w535709 (hγ : ∀ i, w485894 p (γ i)) (hL : w369767 L) {Θ : Type} (V : w131897 → Θ)
    (hV : Indep V (v040221 p j ∘ L)) : ∃ w264715, w560912.w880964 (w532075 W (j + 1) L) w264715 ∧
      w560912.w746031 (w532075 W (j + 1) L) w264715 (w901719 D j γ (v040221 p j ∘ L)) ∧
      ∀ y, v050344 V y → w560912.w746031 (w532075 W (j + 1) L) w264715 y := by
  obtain ⟨I, hI⟩ := hV.1.v908891 hV.2.1
  obtain ⟨d, J, hIJ, hd, dep⟩ := w565168.w890656 (ZMod p) I
  have w214234 := w188743 dep hI hIJ.symm
  let f := (Equiv.ofBijective _ (w245101 (p := p) (j := j))).symm
  let L' := fun ω => f (d ω, v040221 p j (L ω))
  have low : v040221 p j ∘ L' = v040221 p j ∘ L := funext fun ω => congrArg Prod.snd (f.symm_apply_apply _)
  have hL' : w369767 L' := w115140.w523873
    (w250976.2 ⟨hd, hL.comp (w884073 j.le_succ), w894829.w067952 w214234⟩) f
  have w422133 : Indep L' V :=
    ((w214234.v084743 hV).2.mono (w894829.w656511 V) (w894829.w733382 f _)).symm
  obtain ⟨B, hB, off⟩ := hL'.w503276 w422133
  obtain ⟨o, -, -, w798844, w506237⟩ := w802348 (D := D) hL' hB
  have w596062 : w532075 W (j + 1) L' = w532075 W (j + 1) L := by
    rw [(w760382 (W := W) hL').2, (w760382 (W := W) hL).2, low]
  rw [← w596062, ← low]
  refine ⟨_, o, ?_, fun y hy => w506237 y (hy.v187697 off)⟩
  rw [show w901719 D j γ (v040221 p j ∘ L') = _ from w540388 j.le_succ hγ hL']
  exact w798844 _ fun i => by split_ifs; exacts [hγ i, w485894.const 0]

theorem w550225 (hγ : ∀ i, w485894 p (γ i)) (hL : w369767 L) {x : W.M.F} (hx : v050344 L x)
    (w305471 : w623087 (w532075 W (j + 1) L) x (w901719 D (j + 1) γ L)) :
    w225675 (w831599 (v040221 p j ∘ L) x) ≤ w225675 (w901719 D j γ (v040221 p j ∘ L)) := by
  have he : w369767 (w117678 p j ∘ L) := w368836.w143573 hL j.lt_succ_self
  obtain ⟨𝒦, -, mem, w252960, -⟩ := D.flat (w368836.w775807 hL)
  rw [w821106 hγ hL] at w305471
  exact w775217 he (w121951 hL) (w291798 hL) (hx.mono (w948107 L))
    (w252960 _ (mem (γ j) ⟨j, j.lt_succ_self⟩ (hγ j))).1 ((D.eqv _ (hγ j)).v062926 he)
    ((w309439 hγ).eqv.v062926 (hL.comp (w884073 j.le_succ))) w305471
    fun V hV => w535709 hγ hL V hV

end Top

end w357961.w534253.w357961.w560388.w043008
