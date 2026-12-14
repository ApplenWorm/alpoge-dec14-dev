module
public import P.M30832
public import P.M87483
public import P.M52519
public import P.M67855
import P.M43373

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.v819237
open w903466 v767560 w080701 w159237
variable {p : ℕ} [Fact p.Prime]

open Classical in
def w752374 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def v918387 {α : Type} (a b c : α) (v : OnePoint (w702044 p)) : α :=
  if v = ((0 : w702044 p) : OnePoint (w702044 p)) then a else if v = ((1 : w702044 p) : OnePoint (w702044 p)) then b else c

theorem w291200 : v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : w702044 p) : OnePoint (w702044 p)) :=
  congrArg OnePoint.some (map_zero (algebraMap (ZMod p) (w702044 p)))
theorem w723175 : v343061 (K := w702044 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : w702044 p) : OnePoint (w702044 p)) :=
  congrArg OnePoint.some (map_one (algebraMap (ZMod p) (w702044 p)))
theorem w880788 : w592841 p = (w752374 p).map (v343061 p) := by
  classical
  rw [w592841, w752374, Finset.map_insert, Finset.map_insert, Finset.map_singleton, w291200, w723175]
  congr
theorem w087446 : (w752374 p).card = 3 := by
  classical
  rw [w752374, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
theorem w594032 {α : Type} [AddCommMonoid α] (a b c : α) : ∑ v ∈ w592841 p, v918387 a b c v = a + b + c := by
  classical
  rw [w592841, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  simp [v918387]
abbrev w544493 (j : ℕ) (s : OnePoint (ZMod p)) : v954643 p := w159237.v231836 (1 : w234091 p j) s

variable {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j} [W.IsDense]

def w527648 (O : w787681 D η l G) (g : w234091 p j) (γ : ℝ → ℝ≥0) (w : v954643 p × ℝ≥0 × ℝ≥0) (u : W.M.F) : Prop :=
  w.1 ≠ 0 ∧ w160238 G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.w779923 u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (v099498 g 1) ⊞₂ w.2.1 • O.G' (v099498 g 0)

def w209440 (g : w234091 p j) : Prop := w352282.w467740 g {0, 1} = w352282.w467740 1 {0, 1}

variable {O : w787681 D η l G} (h : w080701.w478944 p η l) (hG : w767388 D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : w583508 W (j + 1)}
  {g : w234091 p j}
include h hG

theorem w074154 (hq : O.Lift c γ q) (g : w234091 p j) : w527648 O g γ (w135277 (v099498 g 0), c, 0) (q (w864189 (v099498 g 0))) :=
  ⟨w151609.w479567 g 0, by simpa using hq.w414198 h hG g 0, by
    rw [hq.w610311 h hG (w151609.w479567 g 0), w903466.v720974, w360789, w661912]⟩
theorem w172941 (hq : O.Lift c γ q) (g : w234091 p j) : w527648 O g γ (w135277 (v099498 g 1), 0, c) (q (w864189 (v099498 g 1))) :=
  ⟨w151609.w479567 g 1, by simpa using hq.w414198 h hG g 1, by
    rw [hq.w610311 h hG (w151609.w479567 g 1), w903466.v720974, w360789, w661912]⟩

theorem w120120 (hg : w209440 g) : V' O g = V' O 1 := by
  rw [V', V', w352282.w684039 O h hG g zero_ne_one, w352282.w684039 O h hG 1 zero_ne_one, w019895 h hG g 1 _ _ hg]
theorem w554181 (hg : w209440 g) {u : W.M.F} : w160238 G g (w442333 c) u ↔ w160238 G 1 (w442333 c) u := by
  rw [w442333, ← w352282.w886486 zero_ne_one]
  exact ⟨w352282.w703280 h hG hg, w352282.w703280 h hG hg.symm⟩

theorem w444096 (hq : O.Lift c γ q) (hg : w209440 g) (s) :
    w527648 O g γ (w544493 j s, c, c) (w181664 q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, w779923⟩ := w838495 h hG hq 1 s
  have d := w590469 (1 : w234091 p j) s
  refine ⟨d, (w554181 h hG hg).2 mem, ?_⟩
  rw [w779923, ← w120120 h hG hg, (v224196 O h hG g).shift (w931390 O h hG g hq.w740982 d).1]

def w354868 (O : w787681 D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (w702044 p)) : O.T.N.F :=
  w926984 p (w592841 p) (fun v => O.Z.F γ (v918387 (w544493 j (0 : ZMod p)) (w544493 j (1 : ZMod p)) (w544493 j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem w862465 (s : OnePoint (ZMod p)) : w354868 O γ (v343061 p s) = w344779 O γ 1 (w752374 p) s := by
  rw [w354868, w880788, w106677]
  refine w996528 _ s fun v w573381 => congrArg _ ?_
  simp only [w752374, Finset.mem_insert, Finset.mem_singleton] at w573381
  rcases w573381 with rfl | rfl | rfl
  · simp [v918387, w291200]
  · simp [v918387, w723175]
  · exact (ite_eq_right (OnePoint.infty_ne_coe _)).trans (ite_eq_right (OnePoint.infty_ne_coe _))

theorem w482450 (hγ : w485894 p γ) (hg : w209440 g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ w188269 : W.M.F}
    (h₀ : w527648 O g γ (w544493 j (0 : ZMod p), a₀, b₀) u₀) (h₁ : w527648 O g γ (w544493 j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : w527648 O g γ (w544493 j OnePoint.infty, a₂, b₂) w188269) (ha : a₀ + a₁ + a₂ = e) (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (w702044 p)} (hs : s ∉ w592841 p ∨ ∃ t, v343061 p t = s) :
    w926984 p (w592841 p) (w741632 u₀ u₁ w188269) s ∈ w996485 G 1 ∧
      O.w779923 (w926984 p (w592841 p) (w741632 u₀ u₁ w188269) s) = w354868 O γ s ⊞₂ e • V' O 1 := by
  have T := v224196 O h hG g
  set d : OnePoint (w702044 p) → v954643 p := v918387 (w544493 j (0 : ZMod p)) (w544493 j (1 : ZMod p)) (w544493 j OnePoint.infty)
  have all : ∀ v, w527648 O g γ (d v, v918387 a₀ a₁ a₂ v, v918387 b₀ b₁ b₂ v) (w741632 u₀ u₁ w188269 v) := fun v => by
    simp only [d, v918387, w741632]
    split_ifs <;> assumption
  have mem := fun v (_ : v ∈ w592841 p) => (all v).2.1
  have w403448 := fun v => w931390 O h hG g hγ (all v).1
  constructor
  · have := w312847 h hG mem s
    rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum, ← NNReal.coe_sum,
      ← NNReal.coe_sum, w594032, w594032, ha, hb] at this
    exact w160238.w314685 ((w554181 h hG hg).1 this)
  have bot : O.w779923 (w926984 p (w592841 p) (w741632 u₀ u₁ w188269) s) =
      w926984 p (w592841 p) (fun v => O.w779923 (w741632 u₀ u₁ w188269 v)) s := by
    rw [w880788] at mem hs ⊢
    rcases hs with hs | ⟨t, rfl⟩
    exacts [w788233 h hG O w087446.ge mem hs, w911455 h hG O mem t]
  rw [bot, w771558 p _ _ _ s fun v _ => (all v).2.2,
    w496992 T.w485235 fun v _ => w903466.w478944.box T.w485235 (w403448 v).1 (T.keep.smul _),
    w496992 T.w542027 fun v _ => (w403448 v).2, w594032, w594032, ha, hb, ← w120120 h hG hg,
    ← T.shift (w404822 T.w485235 (fun v _ => (w403448 v).1) s)]
  rfl

end w357961.w560388.v819237
