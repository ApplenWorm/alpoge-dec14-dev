module
public import P.M35896

@[expose] public section

noncomputable section
namespace w439130.w979832.w483981

private lemma w275806 {d : ℕ} (x : Fin d → ℤ) : 0 ≤ w248526 x := by
  unfold w248526 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma w594978 {d : ℕ} (p q : Fin d → ℤ) :
    w248526 (p + q) + w248526 (p - q) = 2 * w248526 p + 2 * w248526 q := by
  simp only [w248526, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm q p]
  ring

private lemma w132741 {n : ℕ} {p q : Fin 4 → ℤ} (hp : p ∈ w141157 4 n)
    (hq : q ∈ w141157 4 n) :
    w248526 (p + q) ≤ ((4 * n : ℕ) : ℤ) ∧ w248526 (p - q) ≤ ((4 * n : ℕ) : ℤ) := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have h := w594978 p q
  have h1 := w275806 (p + q)
  have h2 := w275806 (p - q)
  push_cast
  constructor <;> linarith

private lemma w098199 (z : Fin 4 → ℤ) (S : Set (Fin 4 → ℤ)) (hS : ∀ y ∈ S, y ⬝ᵥ (z - y) = 0) :
    S.Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-w248526 z) (w248526 z)).finite_toSet.subset ?_
  intro y hy
  have h0 := hS y hy
  have hzy := w275806 (z - y)
  have hle : w248526 y ≤ w248526 z := by
    simp only [w248526, sub_dotProduct, dotProduct_sub, dotProduct_comm z y] at hzy h0 ⊢
    linarith
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_Icc, Set.mem_Icc]
  intro i
  have hi : y i * y i ≤ w248526 y := by
    unfold w248526 dotProduct
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  constructor <;> nlinarith

private lemma w943541 {α : Type*} {C : ℝ → ℝ} (hP : w330378 C) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} {e z : Fin 4 → ℤ} (hB : 1 ≤ B) (he : w013086 e = 1) (heB : w248526 e ≤ B) (w552476 : w248526 z ≤ B)
    {A : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (w428092 : ∀ u ∈ A, f u ≠ 0 ∧ z - f u ≠ 0 ∧ e ⬝ᵥ f u = 0 ∧ e ⬝ᵥ (z - f u) = 0 ∧ f u ⬝ᵥ (z - f u) = 0 ∧
      w248526 (w008284 (f u)) ≤ w248526 e ∧ w248526 (w008284 (z - f u)) ≤ w248526 e) :
    (A.ncard : ℝ) ≤ C ε * (B : ℝ) ^ ε := by
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn f w428092 hf ?_)) (hP ε hε B e z hB he heB w552476)
  exact w098199 z _ fun y hy => hy.2.2.2.2.1

private lemma w014070 {C : ℝ → ℝ} (hP : w330378 C) (hL : w815862) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → ℤ} (hp : p ∈ w141157 4 n) :
    0 ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
  have hp' : w248526 p = n := (Finset.mem_filter.mp hp).2
  have w713276 : p ≠ 0 := by
    rintro rfl
    simp [w248526] at hp'
    omega
  have h1 := (hL 4 p p).2.2.1 w713276
  have h2 := (hL 4 p p).2.2.2.2.2.2
  refine le_trans (Nat.cast_nonneg _) (hP ε hε (4 * n) (w008284 p) 0 (by omega) h1.2 ?_ ?_)
  · push_cast; linarith
  · simp [w248526]

private lemma w756368 {α : Type*} {A : Set α} (h : ∀ u ∈ A, False) : A.ncard = 0 := by
  rw [Set.eq_empty_of_forall_notMem h]
  exact Set.ncard_empty α

private lemma w569732 (hL : w815862) {x y : Fin 4 → ℤ} (hx : x ≠ 0) (h : x ⬝ᵥ y = 0) :
    w008284 x ⬝ᵥ y = 0 :=
  ((hL 4 x y).2.2.2.2.2.1.mp h).resolve_right hx

private lemma w899149 {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p + q - (p + r) = p - s := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  linarith

private lemma w000814 {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p - q = s - r := by
  funext i
  have := congrFun h i
  simp only [Pi.sub_apply] at this ⊢
  simp only [Pi.add_apply] at this
  linarith

private lemma w951587 (p r s : Fin 4 → ℤ) : r + s - (p + r) = -(p - s) := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem w312967 (hS : v516805) (hO : v099147) (hL : w815862) (hQ : w148597) : w634213 := by
  intro C hP ε hε n a hn
  have hK : C ε * 4 ^ ε * (n : ℝ) ^ ε = C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    ring
  have hB : 1 ≤ 4 * n := by omega
  rw [hK]
  refine le_trans (le_of_eq (hQ 4 n (fun p q r s => p + r = q + s ∧ w262071 (p - q) (p + r) (p - s))
    (fun _ _ _ _ => True) a).2.2) ?_
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    by_cases hpq : p - q = 0
    · rw [w756368 fun u hu => hu.2.2.2.1 hpq, Nat.cast_zero]
      exact w014070 hP hL hε hn hp
    have he := (hL 4 (p - q) 0).2.2.1 hpq
    have heB := le_trans (hL 4 (p - q) 0).2.2.2.2.2.2 (w132741 hp hq).2
    refine w943541 hP hε hB he.2 heB (w132741 hp hq).1 (fun w398963 => p + w398963.1) ?_ ?_
    · rintro ⟨r, s⟩ h1 ⟨r', s'⟩ h2 heq
      have hr : r = r' := add_left_cancel heq
      subst hr
      have hs : s = s' := add_left_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hs]
    · rintro ⟨r, s⟩ ⟨hr, hs, hsum, -, hy, hw, w239942, w667311⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      rw [w899149 hsum]
      refine ⟨hy, hw, w569732 hL hpq (by rw [dotProduct_comm]; exact o.1),
        w569732 hL hpq o.2.2, o.2.1, w239942, w667311⟩
  · intro r hr s hs
    by_cases hsr : s - r = 0
    · rw [w756368 fun u hu => hu.2.2.2.1 (by rw [w000814 hu.2.2.1]; exact hsr),
        Nat.cast_zero]
      exact w014070 hP hL hε hn hr
    have he := (hL 4 (s - r) 0).2.2.1 hsr
    have heB := le_trans (hL 4 (s - r) 0).2.2.2.2.2.2 (w132741 hs hr).2
    refine w943541 hP hε hB he.2 heB (w132741 hr hs).1 (fun w837989 => w837989.1 + r) ?_ ?_
    · rintro ⟨p, q⟩ h1 ⟨p', q'⟩ h2 heq
      have hp : p = p' := add_right_cancel heq
      subst hp
      have hq : q = q' := add_right_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hq]
    · rintro ⟨p, q⟩ ⟨hp, hq, hsum, -, hy, hw, w239942, w667311⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      have hd := w000814 hsum
      rw [hd] at o w239942 w667311
      rw [w951587, dotProduct_neg, dotProduct_neg, (hL 4 (p - s) 0).2.2.2.2.1]
      refine ⟨hy, neg_ne_zero.mpr hw, w569732 hL hsr (by rw [dotProduct_comm]; exact o.1),
        by rw [w569732 hL hsr o.2.2, neg_zero], by rw [o.2.1, neg_zero], w239942, w667311⟩

end w439130.w979832.w483981
