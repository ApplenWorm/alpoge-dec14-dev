module

public import P.M30952
public import P.M15952
import P.M36795

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w502244
open _root_.w357961 _root_.w357961.w080701
open w903466 w894829
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}

def w229237 (x y : w583508 W n) : Prop :=
  ∀ L L', w369767 (v908891 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem w926828 {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) (s : ℤ) :
    w369767 (v908891 (v642264 E₁ E₂ s) E₂) :=
  hE.w153800 fun e => (s : ZMod (p ^ n)) * e

variable {x y z : w583508 W n}
theorem w229237.smul (h : w229237 x y) (c : ℝ≥0) : w229237 (w583508.mul c x) (w583508.mul c y) :=
  fun L L' hL => by simp only [w583508.mul]; rw [← w658576, h L L' hL, w658576]

theorem w229237.w669449 (h : w229237 x y) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    {s s' : ℤ} (hs : (p : ℤ) ∣ s - s') : x (v642264 E₁ E₂ s) ⊞₂ y E₂ = x (v642264 E₁ E₂ s') ⊞₂ y E₂ := by
  obtain ⟨t, ht⟩ := hs
  obtain rfl : s' = s - p * t := by linarith
  have step : ∀ u : ℤ, x (v642264 E₁ E₂ (u + p)) ⊞₂ y E₂ = x (v642264 E₁ E₂ u) ⊞₂ y E₂ := fun u => by
    have e : v642264 E₁ E₂ (u + p) = fun ω => v642264 E₁ E₂ u ω + p * E₂ ω := by
      funext ω; simp only [v642264]; push_cast; ring
    rw [e]; exact h _ _ (w926828 hE u)
  have key (t : ℤ) : x (v642264 E₁ E₂ (s - p * t)) ⊞₂ y E₂ = x (v642264 E₁ E₂ s) ⊞₂ y E₂ := by
    induction t using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; convert (step (s - p * (k + 1))).symm using 4; ring
    | pred k ih => rw [← ih]; convert step (s - p * -k) using 4; ring
  exact (key t).symm

abbrev v272779 (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem w229237.w372104 (h : w229237 x y) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    (s : ℤ) : w501155 x y E₁ E₂ (v272779 p s) = x (v642264 E₁ E₂ s) ⊞₂ y E₂ := by
  have e : w339665 (p := p) E₁ E₂ (v272779 p s) = v642264 E₁ E₂ ((s : ZMod p).val : ℤ) := by
    funext ω; simp [w339665, v642264]
  simp only [w501155, e, w734374, v272779]
  exact h.w669449 hE (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp)

theorem w229237.trans [W.IsDense] (h : w229237 x y) (hx : Eqv x) (hy : w762319 y) (hz : Eqv z)
    (h' : Le y z) : w229237 x z := by
  intro L L' hL
  obtain ⟨D, uD, w951392⟩ := w264918 (ZMod (p ^ n)) hL.1
  have U : w369767 (v908891 D (v908891 L L')) := w250976.2 ⟨uD, hL, w951392⟩
  let w385141 (b : ZMod (p ^ n)) : w131897 → ZMod (p ^ n) := fun ω => D ω + b * L' ω
  let w294945 (a c : ZMod (p ^ n)) : w131897 → ZMod (p ^ n) := fun ω => L ω + a * D ω + c * L' ω
  have w881442 (a b c) : w369767 (v908891 (w385141 b) (v908891 (w294945 a c) L')) :=
    U.comp (w546029
      { toFun := fun q => (q.1 + b * q.2.2, q.2.1 + a * q.1 + c * q.2.2, q.2.2)
        invFun := fun q => (q.1 - b * q.2.2, q.2.1 - a * (q.1 - b * q.2.2) - c * q.2.2, q.2.2)
        left_inv := fun q => by ext <;> simp <;> ring
        right_inv := fun q => by ext <;> simp <;> ring })
  let T (a b c) := y (w385141 b) ⊞₂ (x (w294945 a c) ⊞₂ z L')
  have grp (a b c) : T a b c = (y (w385141 b) ⊞₂ x (w294945 a c)) ⊞₂ z L' ∧
      y (w385141 b) ⊞₂ (z L' ⊞₂ x (w294945 a c)) = (y (w385141 b) ⊞₂ z L') ⊞₂ x (w294945 a c) := by
    obtain ⟨u, v, i⟩ := w250976.1 (w881442 a b c)
    have fx := (hx.v062926 v.v206528).mono (Z' := v908891 (w294945 a c) L') fun _ _ e => congrArg Prod.fst e
    have w001209 := (hz.v062926 v.snd).mono (Z' := v908891 (w294945 a c) L') fun _ _ e => congrArg Prod.snd e
    exact ⟨(w408906 i (hy.w252960 _ u) (hy.eqv.v062926 u) fx w001209).2,
      (w408906 i (hy.w252960 _ u) (hy.eqv.v062926 u) w001209 fx).2⟩
  have w642400 (a b c) : T (a + p) b (c + p * b) = T a b c := by
    obtain ⟨u, v, i⟩ := w250976.1 (w881442 a b c)
    have e : w294945 (a + p) (c + p * b) = fun ω => w294945 a c ω + p * w385141 b ω := by
      funext ω; simp only [w294945, w385141]; ring
    have i' := (i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e).symm
    rw [(grp _ b _).1, (grp a b c).1, w661912 (y _), w661912 (y _), e,
      h (w294945 a c) (w385141 b) (w250976.2 ⟨v.v206528, u, i'⟩)]
  have w187506 (a b c) : T a (b + 1) c = T a b c := by
    obtain ⟨u, -, i⟩ := w250976.1 (w881442 a b c)
    have e : w385141 (b + 1) = fun ω => w385141 b ω + L' ω := by funext ω; simp only [w385141]; ring
    have i' := i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e
    simp only [T]
    rw [w661912 (x _), (grp a (b + 1) c).2, (grp a b c).2, e,
      h' (w385141 b) L' (w250976.2 ⟨u, hL.snd, i'⟩)]
  have m1 := w642400 0 0 p
  have w066881 := w187506 p 0 p
  have w894543 := w642400 0 1 0
  have w258653 := w187506 0 0 0
  simp only [zero_add, mul_zero, add_zero, mul_one] at m1 w066881 w894543 w258653
  obtain ⟨u, v, i⟩ := w250976.1 (w881442 0 0 p)
  have w085608 := (hx.v062926 (w881442 0 0 0).snd.v206528).mono
      fun ω ω' (e : v908891 (w294945 0 p) L' ω = v908891 (w294945 0 p) L' ω') => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [w294945] at e1 ⊢
    linear_combination e1 - (p : ZMod (p ^ n)) * e2
  have w548667 := (hx.v062926 v.v206528).mono (Z' := v908891 (w294945 0 p) L') fun _ _ e => congrArg Prod.fst e
  have w001209 := (hz.v062926 v.snd).mono (Z' := v908891 (w294945 0 p) L') fun _ _ e => congrArg Prod.snd e
  have d := (w408906 i (hy.w252960 _ u) (hy.eqv.v062926 u) ((w140289 _).1.box _ w548667 _ w001209)
    ((w140289 _).1.box _ w085608 _ w001209)).1
  simp only [T] at m1 w066881 w894543 w258653
  rw [← m1, ← w066881, w894543, w258653, dist_self] at d
  have e1 : w294945 0 p = fun ω => L ω + p * L' ω := by funext ω; simp [w294945]
  have e0 : w294945 0 0 = L := by funext ω; simp [w294945]
  rw [← e1, ← e0]; exact dist_eq_zero.1 d.symm

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def v259673 (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun i => v272779 p (c i)

theorem w224038 (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => v272779 p (c i) :=
  OnePoint.coe_injective.comp hc

theorem w612760 (hc : Function.Injective fun i => (c i : ZMod p)) : (v259673 p c).card = k := by
  classical
  rw [v259673, Finset.card_image_of_injective _ (w224038 hc), Finset.card_univ,
    Fintype.card_fin]

theorem w607395 (s : ℤ) : v343061 (K := w702044 p) p (v272779 p s) = ((s : w702044 p) : OnePoint (w702044 p)) := by
  change (OnePoint.map (algebraMap (ZMod p) (w702044 p)) ((s : ZMod p) : OnePoint (ZMod p))) = _
  exact congrArg OnePoint.some (map_intCast _ s)

theorem w024930 {M : w322504.{0} (w702044 p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (v272779 p (c i)) = z i) (s : ℤ) : w512847 p c z s = v812354 p (v259673 p c) w (v272779 p s) := by
  classical
  have hN : (v259673 p c).map (v343061 p) =
      Finset.univ.image fun i => ((c i : w702044 p) : OnePoint (w702044 p)) := by
    rw [v259673, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => w607395 (c i)
  rw [w512847, v812354, hN, w607395]
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w573381
  have ex : ∃ j, ((c j : w702044 p) : OnePoint (w702044 p)) = ((c i : w702044 p) : OnePoint (w702044 p)) := ⟨i, rfl⟩
  have w118672 : v272779 p (c ex.choose) = v272779 p (c i) :=
    (v343061 p).injective (by rw [w607395, w607395, ex.choose_spec])
  have back : Function.invFun (v343061 p) ((c i : w702044 p) : OnePoint (w702044 p)) = v272779 p (c i) := by
    rw [← w607395]; exact Function.leftInverse_invFun (v343061 p).injective _
  rw [dif_pos ex, back, h]
  exact (h _).symm.trans ((congrArg w w118672).trans (h i))

theorem w595728 (hp : 7 ≤ p) : Function.Injective fun v => (((w074350 v : ℕ) : ℤ) : ZMod p) := by
  have small : ∀ v, w074350 v < p := fun v => by fin_cases v <;> simp [w074350] <;> omega
  have inj : Function.Injective w074350 := by decide
  intro i j hij
  simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small j)] at hij
  exact inj hij

theorem w161903 : v259673 p (fun v => (w074350 v : ℤ)) = w070878 p := by
  ext v; simp [v259673, w070878, v272779, w074350, Fin.exists_fin_succ, eq_comm]

end w357961.w534253.w357961.w080701.w502244
