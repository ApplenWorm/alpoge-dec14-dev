module
public import P.M74252

@[expose] public section

namespace w439130.w611278

variable {g M : ℕ}

private lemma w749222 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) (j : Fin g) :
    w616436 n j j = ∑ s, w870620 n s j ^ 2 := by
  simp [w616436, Matrix.sum_apply, sq]

private lemma w694008 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ}
    (n : w636089 m → Fin g → ℤ) (s : w636089 m) (j : Fin g) :
    w870620 n s j ^ 2 ≤ ∑ i, w616436 n i i := by
  have diag_nonneg : ∀ i, 0 ≤ w616436 n i i := fun i => by
    rw [w749222]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  calc w870620 n s j ^ 2 ≤ ∑ t, w870620 n t j ^ 2 :=
        Finset.single_le_sum (f := fun t => w870620 n t j ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ s)
    _ = w616436 n j j := (w749222 n j).symm
    _ ≤ ∑ i, w616436 n i i :=
        Finset.single_le_sum (f := fun i => w616436 n i i)
          (fun i _ => diag_nonneg i) (Finset.mem_univ j)

private lemma w229963 {x T : ℚ} (h : x ^ 2 ≤ T) : |x| ≤ max 1 T := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact hx.trans (le_max_left _ _)
  · have : |x| ≤ x ^ 2 := by
      rw [← sq_abs, sq]
      nlinarith [abs_nonneg x]
    exact (this.trans h).trans (le_max_right _ _)

private lemma w983261 {m : (w935068 g M ⊕ w935068 g M) →₀ ℕ} (hM : 0 < M)
    (n : w636089 m → Fin g → ℤ) (s : w636089 m) (j : Fin g) :
    |(n s j : ℚ)| ≤ |w870620 n s j| + 1 := by
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  set a : ℚ := (((w617845 s).1 j : ℕ) : ℚ) with ha
  have ha0 : 0 ≤ a / M := div_nonneg (by positivity) hM'.le
  have w350689 : a / M < 1 := by
    rw [div_lt_one hM', ha]
    exact_mod_cast ((w617845 s).1 j).isLt
  have hu : w870620 n s j = (n s j : ℚ) + a / M := rfl
  rw [abs_le]
  constructor
  · have := neg_abs_le (w870620 n s j)
    linarith
  · have := le_abs_self (w870620 n s j)
    linarith

theorem w452150 : w933141 g M := by
  intro hM m A
  set T : ℚ := ∑ i, A i i
  set B : ℤ := ⌈max 1 T⌉ + 1
  refine (Set.Finite.pi (t := fun _ : w636089 m => Set.pi Set.univ
    fun _ : Fin g => Set.Icc (-B) B) fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset ?_
  intro n hn
  replace hn : w616436 n = A := hn
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro s j
  have hsq : w870620 n s j ^ 2 ≤ T := by
    have := w694008 n s j
    rwa [hn] at this
  have h1 := w229963 hsq
  have h2 := w983261 hM n s j
  have h3 : |(n s j : ℚ)| ≤ (B : ℚ) := by
    have := Int.le_ceil (max 1 T)
    push_cast [B]
    linarith
  have h4 : |n s j| ≤ B := by exact_mod_cast h3
  exact abs_le.mp h4

end w439130.w611278
