import P.M95527

section

noncomputable section

namespace w403962

open MvPolynomial
open w357961.w560388.w574028 (ex w179394)

def w966970 {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop :=
  f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

section w097857

variable {σ : Type} {f g : MvPolynomial σ ℤ} {m n n' : ℕ}

def w969016 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f ∈ MonoidHom.mrange (monomialOneHom ℤ σ) ∧ f.totalDegree ≤ n

theorem w662993 (x : σ) : w969016 (X x : MvPolynomial σ ℤ) 1 :=
  ⟨⟨Multiplicative.ofAdd (Finsupp.single x 1), rfl⟩, (totalDegree_X x).le⟩

theorem w969016.mono (hf : w969016 f n) (h : n ≤ n') :
    w969016 f n' :=
  ⟨hf.1, hf.2.trans h⟩

theorem w969016.mul (hf : w969016 f m) (hg : w969016 g n) :
    w969016 (f * g) (m + n) :=
  ⟨mul_mem hf.1 hg.1, (totalDegree_mul f g).trans (add_le_add hf.2 hg.2)⟩

theorem w969016.pow (hf : w969016 f n) (e : ℕ) :
    w969016 (f ^ e) (e * n) :=
  ⟨pow_mem hf.1 e, (totalDegree_pow f e).trans (Nat.mul_le_mul_left e hf.2)⟩

theorem w969016.v227210 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ}
    (h : ∀ i ∈ t, w969016 (F i) n) : w969016 (∏ i ∈ t, F i) (t.card * n) :=
  ⟨prod_mem fun i hi ↦ (h i hi).1, (totalDegree_finsetProd t F).trans <|
    (Finset.sum_le_card_nsmul t _ n fun i hi ↦ (h i hi).2).trans_eq (smul_eq_mul _ _)⟩

private theorem w969016.w324877 (hf : w969016 f n) (h : n ≤ n') :
    w966970 f n' 1 := by
  classical
  obtain ⟨⟨s, rfl⟩, w795580⟩ := hf
  refine ⟨w795580.trans h, fun a ↦ ?_⟩
  change |(monomial s.toAdd 1 : MvPolynomial σ ℤ).coeff a| ≤ 1
  rw [coeff_monomial]
  split_ifs <;> simp

end w097857

namespace w966970

variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

private theorem v121055 (hf : w966970 f n c) (hg : w966970 g n c') :
    w966970 (f - g) n (c + c') :=
  ⟨(totalDegree_sub f g).trans (max_le hf.1 hg.1), fun a ↦ by
    rw [MvPolynomial.coeff_sub]; exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))⟩

private theorem mono (hf : w966970 f n c) (hn : n ≤ n') (hc : c ≤ c') :
    w966970 f n' c' :=
  ⟨hf.1.trans hn, fun a ↦ (hf.2 a).trans hc⟩

end w966970

private theorem w509294 {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) :
    w969016 (w439130.v896959.w857491 r v) (r ^ 4 + r ^ 2) := by
  have := w969016.v227210 (n := r ^ 2) Finset.univ fun j _ ↦
    ((w662993 (w439130.v896959.v574918.u v j)).pow (ex r j)).mono
      (by simpa using (w179394 hr j).2)
  exact this.mono (le_of_eq (by simp; ring))

private theorem w654674 {r : ℕ} (hr : 1 ≤ r) :
    w969016 (w439130.v896959.w464261 r) (3 * (r ^ 4 + r ^ 2)) := by
  have := w969016.v227210 Finset.univ fun v _ ↦
    (w969016.v227210 (n := r ^ 2) Finset.univ fun j _ ↦
      ((w662993 (w439130.v896959.v574918.u (r := r) v j)).pow (ex r j - 1)).mono
        (by simpa using (Nat.sub_le _ _).trans (w179394 hr j).2))
  exact this.mono (le_of_eq (by simp; ring))

theorem w565664 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) :
    w966970 (w439130.v896959.rel r i) (6 * r ^ 4) 3 := by
  have h₂ : r ≤ r ^ 2 := by nlinarith
  have h₄ : 4 * r ^ 2 ≤ r ^ 4 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hU := w509294 (by omega : 1 ≤ r)
  have hX := w662993 (σ := w439130.v896959.v574918 r)
  have w755456 x := (hX x).w324877 (n' := 6 * r ^ 4) (by omega)
  fin_cases i <;> simp only [w439130.v896959.rel, Fin.reduceFinMk, Matrix.cons_val]
  · rw [mul_add, ← sub_sub]
    exact ((w755456 _).v121055 (((hU 0).mul ((hU 2).mul (hX _))).w324877 (by omega))).v121055
      (((hU 0).mul ((((hX _).pow r).mul (hU 1)).mul (hX _))).w324877 (by omega))
  · rw [mul_sub]
    exact (w755456 _).v121055 ((((hU 1).mul ((hU 2).mul (hX _))).w324877 (by omega)).v121055
      (((hU 1).mul ((((hX _).pow r).mul (hU 0)).mul (hX _))).w324877 (by omega)))
  · exact ((w755456 _).v121055 ((((hX _).pow r).mul (hX _)).w324877 (by omega))).mono le_rfl
      (by norm_num)
  · exact ((w755456 _).v121055 ((((hX _).pow r).mul (hX _)).w324877 (by omega))).mono le_rfl
      (by norm_num)
  · rw [← sub_sub]
    exact ((w755456 _).v121055 (w755456 _)).v121055 (w755456 _)
  · rw [← sub_sub]
    exact ((w755456 _).v121055 (((hX _).mul (hX _)).w324877 (by omega))).v121055
      (((hX _).mul (hX _)).w324877 (by omega))
  · exact ((w755456 _).v121055 ((w654674 (by omega)).w324877
      (by omega))).mono le_rfl (by norm_num)

end w403962
