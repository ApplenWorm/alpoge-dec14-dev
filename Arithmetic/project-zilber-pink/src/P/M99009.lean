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
    have prod := w986775 ind x.1 (w386961 hE.1)
      (w768998 hE h ((w031901 T hE h).box _ (w005155 T E _) _ (v857113 T E))).1 x.2
      (w866599 hE.1) (w140289 Z).1.zero (w866599 ind.2.1)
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

omit [W.IsDense] h hd in
private theorem w231015 {n : ℕ} (x y : w583508 W n) : w392675 x y 1 = y := by
  funext E; simp [w392675]

open Classical in
theorem w362210 [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) :
    ∃ 𝒥 : w090445 W n η Λ, 𝒥.w576916 ∧
    ∀ (l : Λ) (j : Fin n) E, w369767 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  have hw : w733118 p η Λ := ⟨h, hd⟩
  have hp3 : 3 ≤ p := by omega
  refine ⟨w515110 T hw hp3, fun l j E₁ E₂ N s hE hN => ?_, fun l j E hE => ?_⟩
  · have w915672 : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
    obtain ⟨h1, h2, -⟩ := (T l).w387517    j j.2 1 le_rfl N E₁ E₂ s hE (by
      have := (w478944.w433810 (h l l.2)).2.2
      push_cast; linarith [hη.2])
    have key : ∀ v,
        (w515110 T hw hp3).w389865 l j E₁ E₂ v = w501155 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ v := by
      intro v
      obtain ⟨u, -⟩ := w418397 (p := p) hE v
      have ind : ∀ E, w369767 E → ∀ k ≤ n,
          w691392 T (fun q => if q.1 = l ∧ (q.2 : ℕ) + 1 = k then 1 else 0) E = (T l).G k E := by
        rintro E w745764 (_ | k) hk
        · simpa [w691392, (T l).w006941] using
            w728385 (s := Finset.univ) (u := fun _ : Λ × Fin n => (0 : W.M.F)) fun _ _ => rfl
        · rw [w092956 T w745764 hw (l, ⟨k, by omega⟩) fun q e => if_neg fun h' =>
            e (Prod.ext h'.1 (Fin.ext (by simpa using h'.2)))]
          simp
      have w573381 : w369767 fun ω α => ![w339665 E₁ E₂ v, w734374 E₁ E₂ v] α ω := by
        convert u.comp (w546029 (finTwoArrowEquiv (ZMod (p ^ n))).symm) using 2 with ω
        ext α; fin_cases α <;> rfl
      suffices key : v248192 T ![w339665 E₁ E₂ v, w734374 E₁ E₂ v]
          (fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0) = w501155 _ _ E₁ E₂ v by
        cases v <;> exact key
      rw [w218675 T hw w573381 (show (0 : Fin 2) ≠ 1 by decide)]
      have e2 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
      simp only [w501155, Matrix.cons_val_zero, Matrix.cons_val_one, e2, w715694, w360789,
        ← ind _ (w250976.1 u).1 (j + 1) j.2, ← ind _ (w250976.1 u).2.1 j j.2.le]
      congr 2; funext q; simp
    simp only [key]
    obtain ⟨u, -⟩ := w418397 (p := p) hE s
    obtain ⟨hL, hL', w257914⟩ := w250976.1 u
    rw [w231015] at h1 h2
    have w281919 : 0 ≤ lo η l := by unfold lo; nlinarith [(h l l.2).w079641, (h l l.2).w173977]
    simp only [v812354] at h1 h2
    refine ⟨?_, by rw [mul_smul]; exact h2⟩
    rw [h1, w889675, mul_pow, w501155, w909958, w145035 w257914
      (((T l).w907751 _ j.2).w252960 _ hL) (((T l).w907751 _ j.2).eqv.v062926 hL)
      (((T l).w907751 _ j.2.le).eqv.v062926 hL'), ((T l).w308441 _ j.2 _ hL).2,
      ((T l).w308441 _ j.2.le _ hL').2]
    simp [Real.coe_toNNReal _ w281919]; ring
  · rw [show (w515110 T hw hp3).comb = v248192 T from rfl, w225711]
    exact (w092956 T hE hw (l, j) fun q e => if_neg fun h' => e h').trans (by simp)

end w357961.w080701
