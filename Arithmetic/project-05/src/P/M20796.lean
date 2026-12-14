module

public import P.M08678
public import P.M47848

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w855494
open w903466 v767560 Module
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {G : w583508 W j} (T : w860538 (w596133 W j) (w071100 G))

def w982633 (w053045 : Submodule (ZMod p) (v954643 p)) : T.N.F := T.low (w332852 G w053045)
def w858857 (d₀ : ℕ) (w053045 : Submodule (ZMod p) (v954643 p)) : T.N.F := T.w779923.w392085 (w332852 G w053045 d₀)
def w202753 (D : v873289 W) (η l : ℝ) (d₀ : ℕ) : T.N.F := T.w779923.w392085 (w100423 D η l (1 : w234091 p j) d₀)

variable [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w478944 p η l) (hG : w767388 D η l j G)
  {w053045 w815867 : Submodule (ZMod p) (v954643 p)} {d₀ : ℕ}
include h hG

private theorem w220249 (d₀ : ℕ) : w560912.w880964 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) ∧
    (∀ u, w560912.w746031 (w385731 G d₀) (w100423 D η l (1 : w234091 p j) d₀) u →
      w560912.w746031 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) (T.w779923.w392085 u)) ∧
    ∀ x, w668408 (w071100 G) x → (∀ᶠ d in atTop, w560912.w746031 (w385731 G d₀) (w100423 D η l (1 : w234091 p j) d₀) (x d)) →
      w560912.w746031 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) (T.low x) :=
  T.w762379 (w521168 h hG (w492106 d₀)).1 ((eventually_ge_atTop d₀).mono fun _ hd =>
    w710765 h hG ▸ w053063 h hG bot_le hd)
theorem w637344 (d₀ : ℕ) : w560912.w880964 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) := (w220249 T h hG d₀).1
theorem w157811 (hB : w053045 ≤ w691908 p d₀) : w560912.w746031 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) (w858857 T d₀ w053045) :=
  (w220249 T h hG d₀).2.1 _ (w053063 h hG hB le_rfl)
theorem w803567 (hB : w053045 ≤ w691908 p d₀) : w560912.w746031 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) (w982633 T w053045) :=
  (w220249 T h hG d₀).2.2 _ (w305012 h hG hB) ((eventually_ge_atTop d₀).mono fun _ hd => w053063 h hG hB hd)
private theorem w066619 (d₀ : ℕ) : w202753 T D η l d₀ ⊞₂ w858857 T d₀ (w691908 p d₀) = 0 := (w661912 _ _).trans (w637344 T h hG d₀)
private theorem w416847 {x : T.N.F} (k : w560912.w746031 (w858857 T d₀ (w691908 p d₀)) (w202753 T D η l d₀) x) :
    w903466.w478944 (w202753 T D η l d₀) (w858857 T d₀ (w691908 p d₀)) x := w903466.w478944.symm (((w637344 T h hG d₀).w584887 _).1 k)

theorem w900853 (hB : w053045 ≤ w691908 p d₀) :
    T.w779923.w392085 (w332852 G w053045 d₀ ⊞₂ w100423 D η l (1 : w234091 p j) d₀) = w858857 T d₀ w053045 ⊞₂ w202753 T D η l d₀ :=
  (T.w689340 ((eventually_ge_atTop d₀).mono fun _ hd => w710765 h hG ▸ w131631 h hG bot_le hB hd)).2
theorem w096195 {φ : w042895 p} (hφ : w736061 p φ) (hd : ∀ i, d₀ ≤ i → φ (Finsupp.single i 1) = 0) :
    T.w779923.w392085 (w096572 D η l G φ) = w858857 T d₀ (LinearMap.ker φ ⊓ w691908 p d₀) ⊞₂ w202753 T D η l d₀ := by
  rw [w602559 h hG hφ hd, w135317, w900853 T h hG inf_le_right]

theorem w490259 : w982633 T ⊥ = 0 := by
  rw [w982633, show w332852 G ⊥ = w071100 G from funext fun _ => w710765 h hG, T.w890511]
theorem w076317 (hB : w053045 ≤ w691908 p d₀) : (w982633 T w053045).v463997 = 0 :=
  T.w515279 (w305012 h hG hB) ((eventually_ge_atTop d₀).mono fun d hd => by
    rw [← w710765 h hG, (w386418 h hG (hB.trans (w237055 hd))).1.v463997, (w386418 h hG bot_le).1.v463997, sub_zero])
theorem w733512 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) : dist (w982633 T w053045) (w982633 T w815867) ^ 2 = w521941 w053045 w815867 := by
  rw [w982633, w982633, T.w153796 (w305012 h hG hB) (w305012 h hG hB') ((eventually_ge_atTop d₀).mono fun d hd =>
    ⟨w184241 h hG (hB.trans (w237055 hd)) (hB'.trans (w237055 hd)),
      w279778 h hG (hB.trans (w237055 hd)) (hB'.trans (w237055 hd))⟩), Real.sq_sqrt (w800538 hB hB')]
theorem w984175 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥) : w530770 (w982633 T w053045) (w982633 T w815867) = 0 := by
  rw [w530770, w225675, w225675, ← w490259 T h hG, w733512 T h hG hB bot_le, w733512 T h hG hB' bot_le, w733512 T h hG hB hB']
  rw [w521941, w521941, w521941, w231040, inf_bot_eq, inf_bot_eq, finrank_bot]
  ring
theorem w887612 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥) :
    w982633 T w053045 ⊞₂ w982633 T w815867 = w982633 T (w053045 ⊔ w815867) :=
  T.w419447 (w305012 h hG hB) (w305012 h hG hB') (w305012 h hG (sup_le hB hB'))
    ((eventually_ge_atTop d₀).mono fun d hd => ⟨w184241 h hG (hB.trans (w237055 hd)) (hB'.trans (w237055 hd)), by
      rw [(w945061 h hG (hB.trans (w237055 hd)) (hB'.trans (w237055 hd))).2, w231040, w710765 h hG]⟩)

theorem w197725 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥) :
    w982633 T w053045 ⊞₂ w858857 T d₀ w815867 = w858857 T d₀ (w053045 ⊔ w815867) := by
  have ev := (eventually_ge_atTop d₀).mono fun d hd => w161295 h hG hB hB' w231040 hd
  have e := ev.mono fun _ hd => hd.1.symm
  rw [w982633, w858857, T.w214741 (w305012 h hG hB) ((w312722 _ _).congr e) (ev.mono fun _ hd => hd.2), w858857, T.w654159,
    T.w321749 (w312722 _ _) e]
theorem w769271 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (w231040 : w053045 ⊓ w815867 = ⊥) (sup : w053045 ⊔ w815867 = w691908 p d₀) :
    w560912.w880964 (w982633 T w053045) (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) := by
  rw [w560912.w880964, ← w903466.w478944.v084743 (w066619 T h hG d₀) (w416847 T h hG (w803567 T h hG hB))
    (w416847 T h hG (w157811 T h hG hB')), w197725 T h hG hB hB' w231040, sup]
  exact w637344 T h hG d₀
theorem w914994 (hB : w053045 ≤ w815867) (hB' : w815867 ≤ w691908 p d₀) :
    0 ≤ w530770 (w982633 T w053045) (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) := by
  rw [← w900853 T h hG hB']
  refine T.w577069 (w305012 h hG (hB.trans hB')) _ ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  rw [← w710765 h hG, w217303 h hG hB hB' hd, w217303 h hG bot_le hB' hd, sub_zero]

private theorem w466786 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) :
    dist (w858857 T d₀ w053045) (w858857 T d₀ w815867) = dist (w332852 G w053045 d₀) (w332852 G w815867 d₀) ∧
      T.w779923.w392085 (w332852 G w053045 d₀ ⊞₂ w332852 G w815867 d₀) = w858857 T d₀ w053045 ⊞₂ w858857 T d₀ w815867 :=
  T.w689340 ((eventually_ge_atTop d₀).mono fun _ hd => w522977 h hG hB hB' hd)
theorem w061248 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) :
    dist (w858857 T d₀ w053045 ⊞₂ w202753 T D η l d₀) (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) ^ 2 = w521941 w053045 w815867 := by
  rw [w903466.w478944.w933315 (w066619 T h hG d₀) (w416847 T h hG (w157811 T h hG hB)) (w416847 T h hG (w157811 T h hG hB')),
    (w466786 T h hG hB hB').1, w279778 h hG hB hB', Real.sq_sqrt (w800538 hB hB')]
theorem w488959 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) (sup : w053045 ⊔ w815867 = w691908 p d₀) :
    w530770 (w858857 T d₀ w053045 ⊞₂ w202753 T D η l d₀) (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) = 0 := by
  have : Module.Finite (ZMod p) w053045 := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) w815867 := Submodule.finiteDimensional_of_le hB'
  have dim := congrArg (Nat.cast : ℕ → ℝ) (Submodule.finrank_sup_add_finrank_inf_eq w053045 w815867)
  have zero : w858857 T d₀ (w691908 p d₀) ⊞₂ w202753 T D η l d₀ = 0 := w637344 T h hG d₀
  rw [sup, Nat.cast_add, Nat.cast_add] at dim
  rw [w530770, w225675, w225675, ← zero, w061248 T h hG hB le_rfl, w061248 T h hG hB' le_rfl, w061248 T h hG hB hB', w521941, w521941,
    w521941, inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination Real.log p * dim
theorem w362074 (hB : w053045 ≤ w691908 p d₀) (hB' : w815867 ≤ w691908 p d₀) :
    (w858857 T d₀ w053045 ⊞₂ w202753 T D η l d₀) ⊞₂ (w858857 T d₀ w815867 ⊞₂ w202753 T D η l d₀) =
      T.w779923.w392085 (w332852 G (w053045 ⊔ w815867) d₀ ⊞₂ w332852 G (w053045 ⊓ w815867) d₀) ⊞₂ w202753 T D η l d₀ ⊞₂ w202753 T D η l d₀ := by
  have o := w066619 T h hG d₀
  have k := w416847 T h hG (w157811 T h hG hB)
  have k' := w416847 T h hG (w157811 T h hG hB')
  rw [← w903466.w478944.v084743 o (k.box o (w216329 o)) k', w661912 _ (w858857 T d₀ w815867), ← w903466.w478944.v084743 o k' k,
    w661912 (w858857 T d₀ w815867), ← (w466786 T h hG hB hB').2, (w945061 h hG hB hB').2]

end w357961.w080701.w855494
