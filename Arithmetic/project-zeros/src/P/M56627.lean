module

public import P.M22682
public import P.M47972
public import P.M51577
public import P.M23879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Pair

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem w521121 {ι : Type} (s : Finset ι) (B : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i ∈ s, B i o) ≤ ∑ i ∈ s, v780494 (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    exact le_of_eq (w063112.w030168 fun _ h => h)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (v724198.w268309 (B := B a) (C := fun o => ∃ i ∈ s, B i o) ?_).trans (add_le_add le_rfl ih)
    intro o h1 h2 h3
    obtain ⟨i, hi, hb⟩ := h3
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1 hb
    · exact h2 ⟨i, hi, hb⟩

theorem w763269 {m : ℕ} [NeZero m] (X : w131897 → ∀ α, ZMod (Q' α)) (A : w131897 → ∀ α, ZMod (Q α))
    (w493827 : w369767 (v908891 X A)) (E : w131897 → Φ × Fin (r + 1) → ZMod m) (hE : w369767 E) {t : ℝ}
    (w669738 : ∀ α, v780494 (fun o => E o α ≠ w398963 m (w136914 fun o' => X o' α) o) ≤ t) :
    ∃ E₁ : w131897 → Φ × Fin (r + 1) → ZMod m, w369767 (v908891 E₁ A) ∧
      (∀ α, v780494 (fun o => E₁ o α ≠ E o α) ≤ 2 * Fintype.card (Φ × Fin (r + 1)) * t) ∧
      ∀ α, v780494 (fun o => E₁ o α ≠ w398963 m (w136914 fun o' => X o' α) o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
  classical
  obtain ⟨-, hA, w333243⟩ := w250976.1 w493827
  set V : w131897 → Φ × Fin (r + 1) → ZMod m := fun o α => w398963 m (w136914 fun o' => X o' α) o with w885043
  have hV : w704569 V X := fun ω ω' h => by
    funext α
    simp only [w885043, w398963, w136914, h]
  obtain ⟨E₁, w371426, hind, hpr⟩ := w181844.w477446 w333243 hV hE
  have w563222 : Indep E₁ A := v724198.w838602 hind (w063112.w918754 E₁ X)
  have hunion : v780494 (fun o => E o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
    calc v780494 (fun o => E o ≠ V o) ≤ v780494 (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ V o α) :=
          v724198.w344807 fun o h => by
            by_contra hc
            push Not at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), v780494 (fun o => E o α ≠ V o α) := w521121 _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), t := Finset.sum_le_sum fun α _ => w669738 α
      _ = Fintype.card (Φ × Fin (r + 1)) * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : v780494 (fun o => E₁ o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := hpr.trans hunion
  refine ⟨E₁, w250976.2 ⟨w371426, hA, w563222⟩, fun α => ?_, fun α => ?_⟩
  · refine (v724198.w268309 (B := fun o => E₁ o ≠ V o) (C := fun o => E o ≠ V o) ?_).trans ?_
    · intro o hb hc ha
      push Not at hb hc
      exact ha (by rw [hb, hc])
    · linarith
  · refine le_trans (v724198.w344807 (B := fun o => E₁ o ≠ V o) fun o h h' => h ?_) h1
    rw [h']

private theorem w507908 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (w846005 r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [w846005]
  · intro i j hij
    simp [w846005, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]

private theorem w589996 {R : Type*} [CommRing R] {r : ℕ} (s : R) :
    Function.Injective (w786356 (r := r) s) := by
  intro x y h
  have hu : IsUnit (w846005 r s).det := by rw [w507908]; exact isUnit_one
  have h' := congrArg (fun z => ((w846005 r s)⁻¹).mulVec z) h
  simp only [w786356, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h'
  exact h'

omit [Fintype Φ] [DecidableEq Φ] in
private theorem w776676 {m : ℕ} (v : v617641) :
    Function.Injective (w211206 (Φ := Φ) (r := r) (m := m) v) := by
  intro x y h
  funext p
  cases v with
  | none =>
    have h1 := congrFun h (p.1, Fin.rev p.2)
    simpa [w211206] using h1
  | some u =>
    have hφ : (fun l => x (p.1, l)) = fun l => y (p.1, l) := by
      apply w589996 (u : ZMod m)
      funext i
      exact congrFun h (p.1, i)
    exact congrFun hφ p.2

private def w945849 (m : ℕ) [NeZero m] (v : v617641) :
    (Φ × Fin (r + 1) → ZMod m) ≃ (Φ × Fin (r + 1) → ZMod m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (w776676 v))

theorem w536483 {m : ℕ} [NeZero m] (v : v617641) {Γ : Type} [Fintype Γ]
    {E₁ : w131897 → Φ × Fin (r + 1) → ZMod m} {Z : w131897 → Γ} (h : w369767 (v908891 E₁ Z)) :
    w369767 (v908891 (fun o => w211206 v (E₁ o)) Z) :=
  w063112.w523873 h ((w945849 (Φ := Φ) (r := r) m v).prodCongr (Equiv.refl Γ))

private def w609213 (m : ℕ) :
    ((Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α))) ≃ (∀ α : Φ × Fin (r + 1), ZMod m × ZMod (Q α)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem w529049 {m : ℕ} [NeZero m] {F : w131897 → Φ × Fin (r + 1) → ZMod m} {A : w131897 → ∀ α, ZMod (Q α)}
    (h : w369767 (v908891 F A)) :
    w380137 (fun α => v908891 (fun o => F o α) (fun o => A o α)) ∧
      ∀ α, w369767 (v908891 (fun o => F o α) (fun o => A o α)) := by
  have hu := w063112.w523873 h (w609213 (Q := Q) m)
  have h2 := (w834876 (E := fun α o => (F o α, A o α))).1 hu
  exact ⟨h2.2, h2.1⟩

omit [Fintype Φ] [DecidableEq Φ] in
private theorem w625350 {m : ℕ} (v : v617641) {e e' : Φ × Fin (r + 1) → ZMod m} (α : Φ × Fin (r + 1))
    (h : ∀ l, e (α.1, l) = e' (α.1, l)) : w211206 v e α = w211206 v e' α := by
  cases v with
  | none => exact h _
  | some u =>
    show w786356 (u : ZMod m) (fun l => e (α.1, l)) α.2 = w786356 (u : ZMod m) (fun l => e' (α.1, l)) α.2
    congr 1
    funext l
    exact h l

private theorem w927056 {m : ℕ} (u : ℤ) (x : Fin (r + 1) → ℤ) (i : Fin (r + 1)) :
    ((w786356 u x i : ℤ) : ZMod m) = w786356 (u : ZMod m) (fun l => (x l : ZMod m)) i := by
  simp only [w786356, Matrix.mulVec, dotProduct, w846005]
  push_cast
  rfl

omit [Fintype Φ] [DecidableEq Φ] in
private theorem w478147 {m : ℕ} (v : v617641) (x : Φ × Fin (r + 1) → ℤ) (α : Φ × Fin (r + 1)) :
    w211206 v (fun β => (x β : ZMod m)) α = ((w927692 v x α : ℤ) : ZMod m) := by
  cases v with
  | none => rfl
  | some u => exact (w927056 u (fun l => x (α.1, l)) α.2).symm

private theorem w027039 (l i : ℕ) : l.choose i * 2 ^ (l - i) ≤ 3 ^ l := by
  rcases le_or_gt i l with h | h
  · have e := add_pow (2 : ℕ) 1 l
    rw [show (2 : ℕ) + 1 = 3 by norm_num] at e
    rw [e]
    have hk : l - i ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Nat.zero_le _) hk)
    rw [one_pow, mul_one, Nat.choose_symm h, mul_comm, Nat.cast_id]
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    exact Nat.zero_le _

omit [Fintype Φ] [DecidableEq Φ] in
private theorem w502573 (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2) {q₀ : ℝ}
    (x : Φ × Fin (r + 1) → ℤ) (hx0 : ∀ β, 0 ≤ x β) (hx : ∀ β, (x β : ℝ) ≤ q₀) (α : Φ × Fin (r + 1)) :
    |(w927692 v x α : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := by
  have hq₀ : 0 ≤ q₀ := le_trans (by exact_mod_cast hx0 α) (hx α)
  have h3 : (1 : ℝ) ≤ (r + 1) * 3 ^ r := by
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  cases v with
  | none =>
    show |((x (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ _
    rw [abs_of_nonneg (by exact_mod_cast hx0 _)]
    nlinarith [hx (α.1, Fin.rev α.2)]
  | some u =>
    have hu := w573381 u rfl
    show |((w786356 u (fun l => x (α.1, l)) α.2 : ℤ) : ℝ)| ≤ _
    simp only [w786356, Matrix.mulVec, dotProduct, w846005]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have w220495 : ∀ l : Fin (r + 1),
        |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)| ≤ 3 ^ r * q₀ := by
      intro l
      have hul : |(u : ℝ)| ≤ 2 := by exact_mod_cast hu
      have hc : (((l : ℕ).choose α.2 : ℕ) : ℝ) * 2 ^ ((l : ℕ) - α.2) ≤ 3 ^ r := by
        have h1 : (((l : ℕ).choose α.2 * 2 ^ ((l : ℕ) - α.2) : ℕ) : ℝ) ≤ ((3 ^ (l : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast w027039 _ _
        push_cast at h1
        exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((l : ℕ).choose α.2 : ℕ) : ℝ)), abs_pow,
        abs_of_nonneg (by exact_mod_cast hx0 _ : (0 : ℝ) ≤ (x (α.1, l) : ℝ))]
      have hp : |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 2 ^ ((l : ℕ) - α.2) := pow_le_pow_left₀ (abs_nonneg _) hul _
      have hcp : (((l : ℕ).choose α.2 : ℕ) : ℝ) * |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 3 ^ r :=
        le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hc
      exact mul_le_mul hcp (hx _) (by exact_mod_cast hx0 _) (by positivity)
    calc ∑ l : Fin (r + 1), |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)|
        ≤ ∑ _l : Fin (r + 1), 3 ^ r * q₀ := Finset.sum_le_sum fun l _ => w220495 l
      _ = (r + 1) * 3 ^ r * q₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem w958324 {m : ℕ} [NeZero m] (v : v617641) (w573381 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (X : w131897 → ∀ α, ZMod (Q' α)) (A : w131897 → ∀ α, ZMod (Q α)) (w493827 : w369767 (v908891 X A))
    (E₁ : w131897 → Φ × Fin (r + 1) → ZMod m) {s q₀ : ℝ} (hq₀ : ∀ β, (Q' β : ℝ) ≤ q₀)
    (hs : ∀ β, v780494 (fun o => E₁ o β ≠ w398963 m (w136914 fun o' => X o' β) o) ≤ s) (α : Φ × Fin (r + 1)) :
    v780494 (fun o => w211206 v (E₁ o) α + w398963 m (w136914 fun o' => A o' α) o ≠
             w398963 m (w136914 fun o' => w177996 (A o') (w927692 v (lift (X o'))) α) o) ≤
      (r + 1) * s + (r + 1) * 3 ^ r * q₀ / Q α := by
  classical
  obtain ⟨-, hA, w333243⟩ := w250976.1 w493827
  have w238798 : w369767 fun o => A o α := ((w834876 (E := fun β o => A o β)).1 hA).1 α
  set d : w131897 → ℤ := fun o => w927692 v (lift (X o)) α with hd
  have hI : Indep (fun o => A o α) d :=
    Indep.mono w333243.symm (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [hd, h])
  have hb : ∀ o, |(d o : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := fun o =>
    w502573 v w573381 (lift (X o)) (fun β => Int.natCast_nonneg _) (fun β => by
      have h1 : ((X o β).val : ℝ) < Q' β := by exact_mod_cast ZMod.val_lt (X o β)
      simp only [lift, Int.cast_natCast]
      linarith [hq₀ β]) α
  have hw := w357961.w080701.w401992 w238798 hI hb
  have hrows : v780494 (fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ w398963 m (w136914 fun o' => X o' (α.1, l)) o) ≤ (r + 1) * s := by
    refine (w521121 _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => hs (α.1, l)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  refine (v724198.w268309 (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ w398963 m (w136914 fun o' => X o' (α.1, l)) o)
    (C := fun o => w136914 (v156606 (fun o => A o α) d) o ≠ w136914 (fun o => A o α) o + d o) ?_).trans
    (add_le_add hrows ?_)
  · intro o hB hC w713276
    apply w713276
    push Not at hB hC
    have e1 : w211206 v (E₁ o) α = ((d o : ℤ) : ZMod m) := by
      rw [w625350 v α (e' := fun β => (lift (X o) β : ZMod m)) fun l => hB l (Finset.mem_univ _)]
      exact w478147 v _ α
    rw [e1]
    change (d o : ZMod m) + ((w136914 (fun o => A o α) o : ℤ) : ZMod m) = ((w136914 (v156606 (fun o => A o α) d) o : ℤ) : ZMod m)
    rw [hC]
    push_cast
    ring
  · simpa [mul_div_assoc] using hw

end w920300.Pair
