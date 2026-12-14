module

public import P.M89986
public import P.M89833
import P.M95214

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w695525
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, w478944 p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 η l ≤ lo η l')
  (T : ∀ l : Λ, v501792 D n η l)
include h hd

omit h hd in
private def w515110 [NeZero p] (h : w733118 p η Λ) (hp : 3 ≤ p) : w090445 W n η Λ where
  comb := v248192 T
  w952185 _ a b hE := w422331 T h hE a b
  w872667 E t a _ := by
    rw [v248192, v248192, w024786]
    exact w660159 fun α _ => w872667 T t _ _
  gram _ a b hE := w482978 T h hE a b
  sub _ i _ hE ha := w517952 T h hE i ha
  w163620 E a g hE := by
    rw [v248192, w093033]
    exact w660159 fun α _ => (w655635 T h _).eqv g _ ((w834876.1 hE).1 α)
  w018907 _ _ _ _ _ e := w660159 fun α _ => w335628 T _ (e α)
  w381272 _ a _ _ β χ i e hE ha := w682671 T h hE a β χ i e ha
  w215577 E Z κ a ϱ hE ind ha := by
    rw [w225711, w225711]
    exact w548543 (w655635 T h _).eqv (w410997 T h _ ha) hE ind κ
  mass E a hE := by rw [w225711, w177122 T hE h]
  w444638 E Z a hE ind := by
    have x := w768998 hE h (w005155 T E fun q => a ((), q))
    have prod := w986775 ind x.1 (w386961 hE.1) (w768998 hE h ((w031901 T hE h).box _ (w005155 T E _) _
      (v857113 T E))).1 x.2 (w866599 hE.1) (w140289 Z).1.zero (w866599 ind.2.1)
    rw [w225711, (w878789 ind).1, ← w177122 T hE h fun q => a ((), q)]
    simpa using prod.2.1
  w035550 _ _ _ _ := w058570.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := w562430 T h hE ind a b hy.2 hy'.2
  pos E Z a y hE w512847 hy := by
    rw [w225711]
    exact w398690 (w655635 T h _) (w445797 T h _) hE (hy.2.w982659 w512847)
  moment _ a k hE := w533841 T h hE hp a k
  w150450 E E' a ϱ hE w745764 ha := by
    rw [w225711, w225711]
    simpa using v974137 (w655635 T h _).eqv (v171196.1 (w410997 T h _ ha)) hE w745764
  mean _ a hE := (w654121 T h hE a).1.v463997
  unit _ _ β hE := w660159 fun α _ => w500992 T _ (β α) ((w834876.1 hE).1 α)

omit h hd in
private theorem w198103 [NeZero p] (h : w733118 p η Λ) (hp : 3 ≤ p) (l : Λ) (j : Fin n) {E₁ E₂ : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (w515110 T h hp).w389865 l j E₁ E₂ s = w501155 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (w418397 hE s).1
  obtain ⟨h₁, h₂, -⟩ := w250976.1 line
  have two : w369767 fun ω α => ![w339665 E₁ E₂ s, w734374 E₁ E₂ s] α ω := by
    convert line.comp (w546029 (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e : (w515110 T h hp).w389865 l j E₁ E₂ s = v248192 T ![w339665 E₁ E₂ s, w734374 E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, w218675 T h two zero_ne_one, show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide, w715694,
    w360789, w501155, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [w092956 T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).w006941, ← w551830 T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [w092956 T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp

omit h hd in
private theorem w639075 [NeZero p] (h : w733118 p η Λ) (hp : 3 ≤ p) : (w515110 T h hp).w576916 := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have w281919 : 0 ≤ lo η l := mul_nonneg (by linarith [par.w079641]) (by linarith [par.w173977])
  have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
  have w532844 := (T l).w387517 j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.w433810.2.2, par.w173977])
  have one : w392675 ((T l).G j) ((T l).G (j + 1)) 1 = (T l).G (j + 1) := funext fun E => by simp [w392675]
  obtain ⟨h₁, h₂, ind⟩ := w250976.1 (w418397 hE s).1
  have top := (T l).w907751 (j + 1) j.2
  have low := (T l).w907751 j j.2.le
  have norm : w225675 (w501155 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s) ^ 2 = (2 * j + 1) * v489123 η := by
    rw [w501155, w909958, w145035 ind (top.w252960 _ h₁) (top.eqv.v062926 h₁) (low.eqv.v062926 h₂),
      ((T l).w308441 _ j.2 _ h₁).2, ((T l).w308441 _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, w889675, mul_pow, norm, Real.coe_toNNReal _ w281919, NNReal.coe_one, mul_one, smul_smul] at w532844
  simp only [w198103 T h hp l j hE]
  exact ⟨w532844.1.trans (by ring), w532844.2.1⟩

set_option linter.unusedVariables false in
open Classical in
theorem w362210 [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) : ∃ 𝒥 : w090445 W n η Λ, 𝒥.w576916 ∧
    ∀ (l : Λ) (j : Fin n) E, w369767 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  refine ⟨w515110 T ⟨h, hd⟩ (by omega), w639075 T _ _, fun l j E hE => ?_⟩
  simp only [w515110]
  rw [w225711, w092956 T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]

end w357961.w080701
