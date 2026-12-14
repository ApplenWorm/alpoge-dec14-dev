module

public import P.M05610
public import P.M47848

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w312722)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w855494
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w855494

open w903466 v767560 Module

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {G : w583508 W j}
  (T : w860538 (w596133 W j) (w071100 G))

def w982633 (w053045 : Submodule (ZMod p) (v954643 p)) : T.N.F := T.low (w332852 G w053045)

def w858857 (d₀ : ℕ) (w053045 : Submodule (ZMod p) (v954643 p)) : T.N.F := T.w779923.w392085 (w332852 G w053045 d₀)

def w202753 (D : v873289 W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.w779923.w392085 (w100423 D η l (1 : w234091 p j) d₀)

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d₀ : ℕ}

include h hG

private theorem w806917 (d₀ : ℕ) :
    ∀ᶠ d in atTop, w560912.w746031 (w385731 G d₀) (w100423 D η l (1 : w234091 p j) d₀) (w071100 G d) := by
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [w710765 h hG] using w053063 h hG (w053045 := ⊥) bot_le hd

theorem w637344 (d₀ : ℕ) : w560912.w880964 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) :=
  (T.w762379 (w521168 h hG (w492106 d₀)).1 (w806917 h hG d₀)).1

theorem w157811 (hB : w053045 ≤ w691908 p d₀) :
    w560912.w746031 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) (w858857 T d₀ w053045) :=
  (T.w762379 (w521168 h hG (w492106 d₀)).1 (w806917 h hG d₀)).2.1 _ (w053063 h hG hB le_rfl)

theorem w803567 (hB : w053045 ≤ w691908 p d₀) :
    w560912.w746031 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) (w982633 T w053045) := by
  refine (T.w762379 (w521168 h hG (w492106 d₀)).1 (w806917 h hG d₀)).2.2 _ (w305012 h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact w053063 h hG hB hd

theorem w900853 (hB : w053045 ≤ w691908 p d₀) :
    T.w779923.w392085 (w332852 G w053045 d₀ ⊞₂ w100423 D η l (1 : w234091 p j) d₀) = w858857 T d₀ w053045 ⊞₂ w202753 T D η l d₀ := by
  refine (T.w689340 ?_).2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  simpa only [w710765 h hG] using w131631 h hG (w053045 := ⊥) bot_le hB hd

theorem w096195 {φ : w042895 p} (hφ : w736061 p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.w779923.w392085 (w096572 D η l G φ) = w858857 T d₀ (LinearMap.ker φ ⊓ w691908 p d₀) ⊞₂ w202753 T D η l d₀ := by
  rw [w602559 h hG hφ hd]
  exact w900853 T h hG inf_le_right

theorem w490259 : w982633 T ⊥ = 0 := by
  rw [w982633, show w332852 G ⊥ = w071100 G from funext fun _ => w710765 h hG]
  exact T.w890511

theorem w076317 (hB : w053045 ≤ w691908 p d₀) : (w982633 T w053045).v463997 = 0 := by
  refine T.w515279 (w305012 h hG hB) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have h0 := (w386418 h hG (w053045 := ⊥) (d := d) bot_le).1; rw [w710765 h hG] at h0
  rw [(w386418 h hG (hB.trans (w237055 hd))).1.v463997, h0.v463997, sub_zero]

theorem w733512 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) :
    dist (w982633 T w053045) (w982633 T w815867) ^ 2 = w521941 w053045 w815867 := by
  rw [w982633, w982633, T.w153796 (w305012 h hG hB) (w305012 h hG hB') (r := √(w521941 w053045 w815867)) ?_,
    Real.sq_sqrt (w800538 hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := w237055 (p := p) hd
  exact ⟨w184241 h hG (hB.trans hm) (hB'.trans hm), w279778 h hG (hB.trans hm) (hB'.trans hm)⟩

theorem w984175 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥) :
    w530770 (w982633 T w053045) (w982633 T w815867) = 0 := by
  have hn : ∀ {B}, B ≤ w691908 p d₀ → w225675 (w982633 T B) ^ 2 = w521941 B ⊥ := fun hB => by
    rw [w225675, ← w490259 T h hG]; exact w733512 T h hG hB bot_le
  unfold w530770
  rw [hn hB, hn hB', w733512 T h hG hB hB']
  simp only [w521941]
  rw [inf_bot_eq, inf_bot_eq, w231040, finrank_bot]
  push_cast; ring

theorem w887612 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥) :
    w982633 T w053045 ⊞₂ w982633 T w815867 = w982633 T (w053045 ⊔ w815867) := by
  refine T.w419447 (w305012 h hG hB) (w305012 h hG hB') (w305012 h hG (sup_le hB hB')) ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hm := w237055 (p := p) hd
  exact ⟨w184241 h hG (hB.trans hm) (hB'.trans hm),
    (w161295 h hG (hB.trans hm) (hB'.trans hm) w231040 le_rfl).1⟩

theorem w197725 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥) :
    w982633 T w053045 ⊞₂ w858857 T d₀ w815867 = w858857 T d₀ (w053045 ⊔ w815867) := by
  have e : ∀ᶠ d in atTop, w332852 G w053045 d ⊞₂ w332852 G w815867 d₀ = w332852 G (w053045 ⊔ w815867) d₀ ⊞₂ w071100 G d := by
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact (w161295 h hG hB hB' w231040 hd).1
  have ha := (w312722 (w071100 G) (w332852 G (w053045 ⊔ w815867) d₀)).congr (e.mono fun _ h => h.symm)
  rw [w982633, w858857, T.w214741 (w305012 h hG hB) ha ?_, T.w321749 ha e, ← T.w654159]
  · rfl
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact (w161295 h hG hB hB' w231040 hd).2

theorem w769271 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥)
    (sup : w053045 ⊔ w815867 = w691908 p d₀) : w560912.w880964 (w982633 T w053045) (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) := by
  have o := w637344 T h hG d₀; show _ ⊞₂ _ = 0
  rw [← o.symm.w184614 (w803567 T h hG hB).symm (w157811 T h hG hB').symm,
    w197725 T h hG hB hB' w231040, sup]
  exact o

theorem w914994 (hB : w053045 ≤ w815867) (hB' : w815867 ≤ w691908 p d₀) :
    0 ≤ w530770 (w982633 T w053045) (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) := by
  rw [← w900853 T h hG hB']
  refine T.w577069 (w305012 h hG (hB.trans hB')) _ ?_
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [w217303 h hG hB hB' hd, ← w710765 h hG, w217303 h hG bot_le hB' hd, sub_zero]

theorem w061248 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) :
    dist (w858857 T d₀ w053045 ⊞₂ w202753 T D η l d₀) (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) ^ 2 = w521941 w053045 w815867 := by
  rw [(w637344 T h hG d₀).symm.w933315 (w157811 T h hG hB).symm (w157811 T h hG hB').symm,
    w858857, w858857, (T.w689340 (u := w332852 G w053045 d₀) (u' := w332852 G w815867 d₀) ?_).1, w279778 h hG hB hB',
    Real.sq_sqrt (w800538 hB hB')]
  filter_upwards [eventually_ge_atTop d₀] with d hd
  exact w522977 h hG hB hB' hd

theorem w488959 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (sup : w053045 ⊔ w815867 = w691908 p d₀) :
    w530770 (w858857 T d₀ w053045 ⊞₂ w202753 T D η l d₀) (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) = 0 := by
  have o := w637344 T h hG d₀
  have hn : ∀ {B}, B ≤ w691908 p d₀ → w225675 (w858857 T d₀ B ⊞₂ w202753 T D η l d₀) ^ 2 = w521941 B (w691908 p d₀) :=
    fun hB => by
      rw [w225675, ← show w858857 T d₀ (w691908 p d₀) ⊞₂ w202753 T D η l d₀ = 0 from o]
      exact w061248 T h hG hB le_rfl
  unfold w530770
  rw [hn hB, hn hB', w061248 T h hG hB hB']
  have := Submodule.finiteDimensional_of_le hB; have := Submodule.finiteDimensional_of_le hB'
  have e := Submodule.finrank_sup_add_finrank_inf_eq w053045 w815867
  rw [sup] at e
  simp only [w521941]
  rw [inf_eq_left.2 hB, inf_eq_left.2 hB']
  have e' : (finrank (ZMod p) (w691908 p d₀) : ℝ) +
      finrank (ZMod p) (w053045 ⊓ w815867 : Submodule (ZMod p) (v954643 p)) =
    finrank (ZMod p) w053045 + finrank (ZMod p) w815867 := by exact_mod_cast e
  linear_combination (Real.log p) * e'

theorem w362074 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) :
    (w858857 T d₀ w053045 ⊞₂ w202753 T D η l d₀) ⊞₂ (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) =
      T.w779923.w392085 (w332852 G (w053045 ⊔ w815867) d₀ ⊞₂ w332852 G (w053045 ⊓ w815867) d₀) ⊞₂ w202753 T D η l d₀ ⊞₂
        w202753 T D η l d₀ := by
  have o := (w637344 T h hG d₀).symm
  have kX := (w157811 T h hG hB).symm; have kY := (w157811 T h hG hB').symm
  have e : w858857 T d₀ w815867 ⊞₂ w858857 T d₀ w053045 = T.w779923.w392085 (w332852 G (w053045 ⊔ w815867) d₀ ⊞₂ w332852 G (w053045 ⊓ w815867) d₀) := by
    rw [w661912, ← (w945061 h hG hB hB').2]
    refine ((T.w689340 ?_).2).symm
    filter_upwards [eventually_ge_atTop d₀] with d hd
    exact w522977 h hG hB hB' hd
  rw [← o.w184614 (o.w867545 kX o.w472739) kY,
    w661912 (w858857 T d₀ w053045 ⊞₂ w202753 T D η l d₀) (w858857 T d₀ w815867), ← o.w184614 kY kX, e]

end w357961.w534253.w357961.w080701.w855494
