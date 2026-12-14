import Mathlib
import P.M83926

set_option autoImplicit false
noncomputable section
namespace w399838.w651187
open w581521

theorem w538594 {G : Type} [Group G] (H : Subgroup G) (hm : H.index ≠ 0) (S : Set G)
    (hS : ∀ g : G, g ∈ Submonoid.closure S) (g : G) :
    ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.length < H.index ∧ g⁻¹ * l.prod ∈ H := by
  classical
  haveI : H.FiniteIndex := ⟨hm⟩
  let T : ℕ → Set (G ⧸ H) := fun k =>
    {q | ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.length ≤ k ∧ q = ((l.prod : G) : G ⧸ H)}
  have mono : ∀ k k', k ≤ k' → T k ⊆ T k' := fun k k' h q ⟨l, a, b, c⟩ => ⟨l, a, b.trans h, c⟩
  have one : ((1 : G) : G ⧸ H) ∈ T 0 := ⟨[], by simp, le_rfl, by simp⟩
  have step : ∀ k, ∀ q ∈ T k, ∀ s ∈ S, s • q ∈ T (k + 1) := by
    rintro k q ⟨l, a, b, rfl⟩ s hs
    refine ⟨s :: l, ?_, by simpa using b, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [hs, a x hx]
    · rw [List.prod_cons, MulAction.Quotient.smul_coe, smul_eq_mul]
  have w006465 : ∀ k, T (k + 1) ⊆ T k → ∀ x : G, (x : G ⧸ H) ∈ T k := by
    intro k hk x
    have key : ∀ y ∈ Submonoid.closure S, ∀ q ∈ T k, y • q ∈ T k := by
      intro y hy
      induction hy using Submonoid.closure_induction with
      | mem s hs => exact fun q hq => hk (step k q hq s hs)
      | one => intro q hq; rwa [one_smul]
      | mul x y _ _ ihx ihy => intro q hq; rw [mul_smul]; exact ihx _ (ihy q hq)
    have h1 := key x (hS x) _ (mono 0 k (Nat.zero_le _) one)
    rwa [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one] at h1
  have w609506 : ∀ k, (∃ j ≤ k, T (j + 1) ⊆ T j) ∨ k + 1 ≤ (T k).ncard := by
    intro k
    induction k with
    | zero =>
      right
      exact Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos (Set.toFinite _)).2 ⟨_, one⟩).ne'
    | succ k ih =>
      rcases ih with ⟨j, hj, h⟩ | h
      · exact .inl ⟨j, hj.trans (Nat.le_succ k), h⟩
      by_cases hs : T (k + 1) ⊆ T k
      · exact .inl ⟨k, Nat.le_succ k, hs⟩
      · right
        have h2 : T k ⊂ T (k + 1) := ⟨mono _ _ (Nat.le_succ k), hs⟩
        have h3 := Set.ncard_lt_ncard h2 (Set.toFinite _)
        omega
  have w264725 : ∀ x : G, (x : G ⧸ H) ∈ T (H.index - 1) := by
    rcases w609506 (H.index - 1) with ⟨j, hj, h⟩ | h
    · exact fun x => mono _ _ hj (w006465 j h x)
    · have e : T (H.index - 1) = Set.univ := by
        apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _) _ (Set.toFinite _)
        rw [Set.ncard_univ]
        have : Nat.card (G ⧸ H) = H.index := rfl
        omega
      exact fun x => e ▸ Set.mem_univ _
  obtain ⟨l, a, b, c⟩ := w264725 g
  exact ⟨l, a, by omega, QuotientGroup.eq.1 c⟩

theorem w799994 {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} {x y : ℤ} (hA : ∀ i j, |A i j| ≤ x)
    (hB : ∀ i j, |B i j| ≤ y) (i j : Fin n) : |(A * B) i j| ≤ n * (x * y) := by
  rw [Matrix.mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, x * y := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = n * (x * y) := by simp

theorem w365851 {n b : ℕ} {K : Subgroup (w473129 n)} (l : List K) (h : ∀ x ∈ l, w421579 b (x : w473129 n)) (i j : Fin n) :
    |((l.prod : K) : w473129 n).1 i j| ≤ ((n : ℤ) * b + 1) ^ l.length ∧
      |((l.prod : K) : w473129 n)⁻¹.1 i j| ≤ ((n : ℤ) * b + 1) ^ l.length := by
  induction l generalizing i j with
  | nil =>
    simp only [List.prod_nil, List.length_nil, pow_zero, OneMemClass.coe_one, inv_one, Units.val_one, Matrix.one_apply]
    constructor <;> split_ifs <;> simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have w214124 : (0 : ℤ) ≤ ((n : ℤ) * b + 1) ^ l.length := by positivity
    have w277002 : (0 : ℤ) ≤ (n : ℤ) * b := by positivity
    rw [List.prod_cons, Subgroup.coe_mul, mul_inv_rev, Units.val_mul, Units.val_mul, List.length_cons, pow_succ]
    constructor
    · have h1 := w799994 (fun i j => (ha i j).1) (fun i j => (ih' i j).1) i j
      nlinarith
    · have h1 := w799994 (fun i j => (ih' i j).2) (fun i j => (ha i j).2) i j
      nlinarith

theorem w336830 : w865193 := by
  intro D b B Γ hg hL γ hγ
  obtain ⟨_, hpos, hle⟩ := hL
  let H : Subgroup (D.w499190 3) := Γ.subgroupOf (D.w499190 3)
  have hm : H.index ≠ 0 := hpos.ne'
  have w252779 : H.index ≤ B := hle
  have w005232 : ∀ g : D.w499190 3, g ∈ Submonoid.closure {g : D.w499190 3 | w421579 b (g : w473129 D.n)} := by
    rintro ⟨x, hx⟩
    have h1 : x ∈ (Subgroup.closure {γ | γ ∈ D.w499190 3 ∧ w421579 b γ}).toSubmonoid := hg.1 hx
    rw [Subgroup.closure_toSubmonoid] at h1
    suffices hs : ∀ y ∈ Submonoid.closure ({γ | γ ∈ D.w499190 3 ∧ w421579 b γ} ∪ {γ | γ ∈ D.w499190 3 ∧ w421579 b γ}⁻¹),
        ∃ hy : y ∈ D.w499190 3, (⟨y, hy⟩ : D.w499190 3) ∈ Submonoid.closure {g : D.w499190 3 | w421579 b (g : w473129 D.n)} by
      obtain ⟨_, h2⟩ := hs x h1
      exact h2
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y h =>
      have h' : y ∈ D.w499190 3 ∧ w421579 b y := by
        rcases h with h | ⟨a, c⟩
        · exact h
        · exact ⟨by simpa using (D.w499190 3).inv_mem a, fun i j => ⟨by simpa using (c i j).2, (c i j).1⟩⟩
      exact ⟨h'.1, Submonoid.subset_closure h'.2⟩
    | one => exact ⟨(D.w499190 3).one_mem, Submonoid.one_mem _⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨a, ha⟩ := ihx
      obtain ⟨c, hc⟩ := ihy
      exact ⟨(D.w499190 3).mul_mem a c, Submonoid.mul_mem _ ha hc⟩
  obtain ⟨l, hl, hlen, hmem⟩ := w538594 H hm _ w005232 (⟨γ, hγ⟩ : D.w499190 3)⁻¹
  rw [inv_inv] at hmem
  refine ⟨(((l.prod)⁻¹ : D.w499190 3) : w473129 D.n), ((l.prod)⁻¹ : D.w499190 3).2, ?_, ?_⟩
  · have hX : ((D.n : ℤ) * b + 1) ^ l.length ≤ (((D.n * b + 1) ^ B : ℕ) : ℤ) := by
      push_cast
      exact pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg (D.n * b) : (0 : ℤ) ≤ _)]) (by omega)
    intro i j
    have h2 := w365851 l hl i j
    rw [Subgroup.coe_inv, inv_inv]
    exact ⟨h2.2.trans hX, h2.1.trans hX⟩
  · have h3 := Subgroup.mem_subgroupOf.1 hmem
    simpa [Subgroup.coe_mul, Subgroup.coe_inv] using h3

end w399838.w651187
