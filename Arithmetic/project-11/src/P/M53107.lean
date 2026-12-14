import P.M41134

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ}

private theorem w745120 {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, w548559.w265716 Φ γ m (c i)) : w548559.w265716 Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact w548559.w265716.v122109
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).v712382 (by push_cast; ring)

private theorem w129440 {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ}
    (M : Matrix n n (WittVector p S))
    (h : ∀ i j, w548559.w265716 Φ γ m (M i j)) : w548559.w265716 Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine w548559.w265716.v078602 fun σ _ => ?_
  have hp := w745120 (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.v480196

private theorem w922261 (k : ℕ) : w548559.w265716 Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((w548559.w265716.v122109 (p := p) (Φ := Φ) (m := m)).v480196.pow k).v712382 (by simp)
end Weight

section w413283
variable {N : ℕ}

private theorem w313237 (j : Fin N) : Function.Injective (w539149 j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [w539149] at h'
  ext
  split_ifs at h' <;> omega

private theorem w223760 {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), w539149 j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [w539149]
    split_ifs <;> omega
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [w539149]
    split_ifs <;> omega

private theorem w319509 {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) :
    w539149 j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [w539149, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end w413283

private theorem w615850 {R : Type*} [CommRing R] {n : ℕ}
    (Y : Fin n → Fin (n + 1) → R) (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) =
      0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ
      i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

section w775258
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

private theorem w008981 (l : ι) :
    w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (w317477 p (fun _ : ι => m + 1) K l) :=
  (w278581 (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).v712382
    (by simp)

omit [Fact p.Prime] in
private theorem w994173 : Monotone (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  w548559.w957124 _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem w390454 (l : ι) :
    (w317477 p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : v973332 fun _ : ι => m + 1) := by
  simp [w317477]
  rfl

private theorem w787478 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
      (w279867 p K m y j) :=
  ((w922261 (j : ℕ)).mul (w129440 _ fun _ _ => w008981 p K m _)).v712382 (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem w091176 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (w279867 p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i =>
        (w317477 p (fun _ : ι => m + 1) K (y b (w539149 j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, w279867, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem w068685 [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    w199037 p (fun _ : ι => m + 1) K (w700534 K y j) = (w279867 p K m y j).coeff 0 ^ p ^ m := by
  rw [w091176, ← iterateFrobenius_def (p := p)]
  simp only [w700534, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [w199037, iterateFrobenius_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem w563684 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N)
    (b : Fin (N - 1)) :
    ∑ i, (w317477 p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (w279867 p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (w615850 (fun b i => (w317477 p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [w091176]
  simp only [w319509]

omit [Fintype ι] [DecidableEq ι] in
private theorem w878943 {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (w279867 p K m y j).coeff 0 ≠ 0 := by
  rw [w091176]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → v973332 fun _ : ι => m + 1 :=
    fun x => ⟨(y x.1 (w539149 j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (w539149 j i) = y b' (w539149 j i') :=
      congrArg (fun v : v973332 fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, w539149 j i) : Fin (N - 1) × Fin N) = (b', w539149 j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, w313237 j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i =>
      (w317477 p (fun _ : ι => m + 1) K (y b (w539149 j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
      rename_X, w390454] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K
    ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem w390174 {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N}
    (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (v129527 K fun _ : ι => m + 1),
      (∀ b, w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * w317477 p (fun _ : ι => m + 1) K (y b i) =
        if i = j then w279867 p K m y j₁ else 0) ∧
      (∑ b, c b * w317477 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        -(w279867 p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := w223760 hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (v129527 K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => w317477 p (fun _ : ι => m + 1) K (y b (w539149 j₁ i))
  have w159613 : w279867 p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have w908846 : ∀ i, i ≠ j₁ →
      ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * w317477 p (fun _ : ι => m + 1) K (y b i) =
        if i = j then w279867 p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := w223760 hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, w159613, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [if_neg (Ne.symm e), if_neg fun h' => e (w313237 j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, w908846, ?_⟩
  · refine ((w922261 (j₁ : ℕ)).mul ?_).v712382 (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (w129440 (γ := 1) _ fun r s => ?_).v712382 (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact w548559.w265716.v122109.mono (w994173 p K m) zero_le_one
      · exact w548559.w265716.v665726
    · exact w008981 p K m _
  · have w459039 : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (w317477 p (fun _ : ι => m + 1) K (y b i)).coeff 0 =
          if i = j then (w279867 p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (w908846 i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_mul]
      exact h
    have hz :
        (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * w317477 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
          (w317477 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (w317477 p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (w279867 p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, w563684 p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [w459039 i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz,
      w459039 j hj, if_pos rfl] at key
    have e : (w279867 p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * w317477 p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (w279867 p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (w878943 p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end w775258

theorem w918578 : w460365 := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨w008981 p K m, w787478 p K m y, w068685 p K m y,
    fun _ _ hj => w390174 p K m y hy hj⟩

end w403962.w560503
