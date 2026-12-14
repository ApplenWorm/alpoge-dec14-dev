module
public import P.M51105
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w668010
open MvPolynomial w439130.V.w618655

section Laws

variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem w814784 (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w231464 : v992012 g (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.1

private theorem w191211 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : v992012 g (C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 m hm

private theorem w002415 : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using w191211 (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem w480969 (hP : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 hP

private theorem w996726 (hP : v992012 g P) (hQ : v992012 g Q) : v992012 (g + 1) (P + Q) :=
  (w951798 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w797177 (hP : v992012 g P) : P.support.card ≤ 2 ^ g :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.2.2.2.1 hP

end Laws

variable {ι K : Type} [Field K] {w : ι → K} {N N' : ℕ} {x y : K}

theorem w326829 (h : w913216 N w x) (hN : N ≤ N') : w913216 N' w x := by
  obtain ⟨a, b, ha, hb, w055743, hx⟩ := h
  exact ⟨a, b, w814784 hN ha, w814784 hN hb, w055743, hx⟩

theorem w968304 {P : MvPolynomial ι ℤ} (hP : v992012 N P) : w913216 N w (aeval w P) :=
  ⟨P, 1, hP, w002415, by simp, by simp⟩

private theorem w038755 : w913216 0 w (0 : K) :=
  ⟨0, 1, w231464, w002415, by simp, by simp⟩

private theorem w237875 : w913216 0 w (1 : K) :=
  ⟨1, 1, w002415, w002415, by simp, by simp⟩

theorem w969538 (hx : w913216 N w x) (hy : w913216 N' w y) : w913216 (N + N' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, w055743, hx⟩ := hx
  obtain ⟨a', b', ha', hb', w021028, hy⟩ := hy
  refine ⟨a * b' + b * a', b * b', w996726 (w248387 ha hb')
    (by simpa [Nat.add_comm] using w248387 hb ha'), w814784 (by omega) (w248387 hb hb'),
    by rw [map_mul]; exact mul_ne_zero w055743 w021028, ?_⟩
  simp only [map_add, map_mul]
  rw [← hx, ← hy]
  ring

theorem w981805 (hx : w913216 N w x) : w913216 N w (-x) := by
  obtain ⟨a, b, ha, hb, w055743, hx⟩ := hx
  exact ⟨-a, b, w480969 ha, hb, w055743, by rw [map_neg, ← hx]; ring⟩

theorem w257147 (hx : w913216 N w x) (hy : w913216 N' w y) : w913216 (N + N' + 1) w (x - y) := by
  rw [sub_eq_add_neg]
  exact w969538 hx (w981805 hy)

theorem w986659 (hx : w913216 N w x) (hy : w913216 N' w y) : w913216 (N + N') w (x * y) := by
  obtain ⟨a, b, ha, hb, w055743, hx⟩ := hx
  obtain ⟨a', b', ha', hb', w021028, hy⟩ := hy
  refine ⟨a * a', b * b', w248387 ha ha', w248387 hb hb',
    by rw [map_mul]; exact mul_ne_zero w055743 w021028, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy]
  ring

theorem w770396 (hx : w913216 N w x) (hy : w913216 N' w y) (h0 : y ≠ 0) :
    w913216 (N + N') w (x / y) := by
  obtain ⟨a, b, ha, hb, w055743, hx⟩ := hx
  obtain ⟨a', b', ha', hb', w021028, hy⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hy]; exact mul_ne_zero w021028 h0
  refine ⟨a * b', b * a', w248387 ha hb', w248387 hb ha',
    by rw [map_mul]; exact mul_ne_zero w055743 ha0, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy, div_eq_mul_inv]
  linear_combination (aeval w b * aeval w b' * x) * mul_inv_cancel₀ h0

theorem w910698 {β : Type} (s : Finset β) (f : β → K) (h : ∀ j ∈ s, w913216 N w (f j)) :
    w913216 (s.card * (N + 1)) w (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w038755 : w913216 0 w (0 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have hs := w969538 (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact w326829 hs (le_of_eq (by ring))

private theorem w452212 (hx : w913216 N w x) (k : ℕ) : w913216 (k * N) w (x ^ k) := by
  induction k with
  | zero => simpa using (w237875 : w913216 0 w (1 : K))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w986659 ih hx

private theorem w601083 {β : Type} (s : Finset β) (f : β → K) (g : β → ℕ)
    (h : ∀ j ∈ s, w913216 (g j) w (f j)) : w913216 (∑ j ∈ s, g j) w (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w237875 : w913216 0 w (1 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact w986659 (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w493349 {σ : Type} {M : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 M P) (u : σ → K)
    (hu : ∀ j, w913216 N w (u j)) : w913216 (2 ^ M * (M * N + M + 1)) w (aeval u P) := by
  classical
  have w220495 : ∀ α ∈ P.support, w913216 (M * N + M) w (aeval u (monomial α (P.coeff α))) := by
    intro α hα
    rw [aeval_monomial]
    have hc : w913216 M w (algebraMap ℤ K (P.coeff α)) := by
      have hC : v992012 M (C (P.coeff α) : MvPolynomial ι ℤ) :=
        w191211 _ ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs)
          (fun a _ => Nat.zero_le _) hα).trans hP.2)
      simpa [aeval_C] using w968304 (w := w) hC
    have w728137 : w913216 ((∑ j ∈ α.support, α j) * N) w (α.prod fun j e => u j ^ e) := by
      rw [Finset.sum_mul]
      exact w601083 _ _ _ fun j _ => w452212 (hu j) (α j)
    have w795580 : (∑ j ∈ α.support, α j) ≤ M := (le_totalDegree hα).trans hP.1
    have hle := Nat.mul_le_mul_right N w795580
    exact w326829 (w986659 hc w728137) (by omega)
  rw [P.as_sum, map_sum]
  exact w326829 (w910698 _ _ w220495) (Nat.mul_le_mul_right _ (w797177 hP))

end w387988.w430892.w668010
