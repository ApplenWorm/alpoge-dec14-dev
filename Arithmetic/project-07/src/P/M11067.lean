module
public import P.M35896

@[expose] public section

noncomputable section
namespace w439130.w979832.w483981

namespace w404974

def w218110 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    w248526 (w008284 y) ≤ w248526 e ∧ w248526 (w008284 (z - y)) ≤ w248526 e}

theorem w722063 (a : ℤ) : a ≤ a * a := by
  rcases le_or_gt a 0 with h | h <;> nlinarith

theorem w491064 (y z : Fin 4 → ℤ) (h : y ⬝ᵥ (z - y) = 0) (i : Fin 4) :
    -w248526 z ≤ y i ∧ y i ≤ w248526 z := by
  simp only [w248526, dotProduct, Fin.sum_univ_four, Pi.sub_apply] at h ⊢
  have h₀ := w722063 (y i)
  have h₁ := w722063 (-y i)
  have hi : y i * y i ≤ y 0 * y 0 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2),
      mul_self_nonneg (y 3)]
  constructor <;> nlinarith [mul_self_nonneg (z 0 - y 0), mul_self_nonneg (z 1 - y 1),
    mul_self_nonneg (z 2 - y 2), mul_self_nonneg (z 3 - y 3)]

theorem w088830 (e z : Fin 4 → ℤ) : (w218110 e z).Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-w248526 z) (w248526 z)).finite_toSet.subset ?_
  intro y hy
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  exact w491064 y z hy.2.2.2.2.1

theorem w450571 {α : Type*} {C : ℝ → ℝ} (hP : w330378 C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {e z : Fin 4 → ℤ} (he : w013086 e = 1) (hle : w248526 e ≤ 4 * n) (hz : w248526 z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A) (hA : ∀ x ∈ A, f x ∈ w218110 e z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h₁ : A.ncard ≤ (w218110 e z).ncard := Set.ncard_le_ncard_of_injOn f hA hf (w088830 e z)
  have h₂ : ((w218110 e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact hle) (by push_cast; exact hz)
  have h₃ : ((4 * n : ℕ) : ℝ) ^ ε = 4 ^ ε * (n : ℝ) ^ ε := by
    push_cast
    exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
  calc (A.ncard : ℝ) ≤ (w218110 e z).ncard := by exact_mod_cast h₁
    _ ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := h₂
    _ = C ε * 4 ^ ε * (n : ℝ) ^ ε := by rw [h₃]; ring

theorem w676986 {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ w141157 4 n) : w248526 x = n :=
  (Finset.mem_filter.1 hx).2

theorem w132741 {n : ℕ} {p q : Fin 4 → ℤ} (hp : w248526 p = n) (hq : w248526 q = n) :
    w248526 (p + q) ≤ 4 * n ∧ w248526 (p - q) ≤ 4 * n := by
  simp only [w248526, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply] at hp hq ⊢
  constructor <;> nlinarith [mul_self_nonneg (p 0 - q 0), mul_self_nonneg (p 1 - q 1),
    mul_self_nonneg (p 2 - q 2), mul_self_nonneg (p 3 - q 3), mul_self_nonneg (p 0 + q 0),
    mul_self_nonneg (p 1 + q 1), mul_self_nonneg (p 2 + q 2), mul_self_nonneg (p 3 + q 3)]

theorem w988744 (hL : w815862) {x : Fin 4 → ℤ} (hx : x ≠ 0) :
    w013086 (w008284 x) = 1 ∧ w248526 (w008284 x) ≤ w248526 x :=
  ⟨((hL 4 x x).2.2.1 hx).2, (hL 4 x x).2.2.2.2.2.2⟩

theorem w252979 (hL : w815862) {C : ℝ → ℝ} (hP : w330378 C) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have hx : (![1, 0, 0, 0] : Fin 4 → ℤ) ≠ 0 := fun h => by simpa using congrFun h 0
  obtain ⟨he, hle⟩ := w988744 hL hx
  have hx1 : w248526 (![1, 0, 0, 0] : Fin 4 → ℤ) = 1 := by simp [w248526, dotProduct, Fin.sum_univ_four]
  have h := w450571 hP hε hn (z := 0) he (by omega) (by simp [w248526]) (∅ : Set (Fin 4 → ℤ)) id
    (Set.injOn_empty _) (by simp)
  simpa using h

theorem w918838 {α : Type*} (hL : w815862) {C : ℝ → ℝ} (hP : w330378 C) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) {x z : Fin 4 → ℤ} (hx : w248526 x ≤ 4 * n) (hz : w248526 z ≤ 4 * n)
    (A : Set α) (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (hA : ∀ a ∈ A, x ≠ 0 ∧ f a ∈ w218110 (w008284 x) z) :
    (A.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  by_cases hx0 : x = 0
  · have w671926 : A = ∅ := Set.eq_empty_of_forall_notMem fun a ha => (hA a ha).1 hx0
    rw [w671926, Set.ncard_empty, Nat.cast_zero]
    exact w252979 hL hP hε hn
  · obtain ⟨he, hle⟩ := w988744 hL hx0
    exact w450571 hP hε hn he (hle.trans hx) hz A f hf fun a ha => (hA a ha).2

theorem w491966 (hL : w815862) {x y w z : Fin 4 → ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0)
    (hz : z - y = w) (h₁ : x ⬝ᵥ y = 0) (h₂ : x ⬝ᵥ w = 0) (h₃ : y ⬝ᵥ w = 0)
    (w331628 : w248526 (w008284 y) ≤ w248526 (w008284 x))
    (w815067 : w248526 (w008284 w) ≤ w248526 (w008284 x)) :
    x ≠ 0 ∧ y ∈ w218110 (w008284 x) z := by
  rw [w218110, Set.mem_ofPred_eq, hz]
  exact ⟨hx, hy, hw, ((hL 4 x y).2.2.2.2.2.1.1 h₁).resolve_right hx,
    ((hL 4 x w).2.2.2.2.2.1.1 h₂).resolve_right hx, h₃, w331628, w815067⟩

end w404974

open w404974 in
theorem w071635 (hS : v516805) (hO : v099147) (hL : w815862) : w404974 := by
  intro C hP ε hε n a hn
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    obtain ⟨hsum, hdiff⟩ := w132741 (w676986 hp) (w676986 hq)
    refine w918838 hL hP hε hn (x := p + q) (z := p - q) hsum hdiff _ (fun w398963 => p - w398963.1) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_right_injective hxy
      exact Prod.ext h₁ (by linear_combination hy - hx - h₁)
    · rintro ⟨r, s⟩ ⟨hr, hs, he, hu, w573381, hw, hlv, w815067⟩
      obtain ⟨o₁, o₂, w165681⟩ := hO 4 n p q r s (w676986 hp) (w676986 hq) (w676986 hr)
        (w676986 hs) he
      exact w491966 hL hu w573381 hw (by linear_combination -he) o₁ o₂ w165681 hlv w815067
  · intro r hr s hs
    obtain ⟨hsum, hdiff⟩ := w132741 (w676986 hs) (w676986 hr)
    refine w918838 hL hP hε hn (x := s + r) (z := s - r) hsum hdiff _ (fun w837989 => w837989.1 - r) ?_ ?_
    · rintro x ⟨-, -, hx, -⟩ y ⟨-, -, hy, -⟩ hxy
      have h₁ : x.1 = y.1 := sub_left_injective hxy
      exact Prod.ext h₁ (by linear_combination hx - hy - h₁)
    · rintro ⟨p, q⟩ ⟨hp, hq, he, hu, w573381, hw, hlv, w815067⟩
      obtain ⟨o₁, o₂, w165681⟩ := hO 4 n p q r s (w676986 hp) (w676986 hq) (w676986 hr)
        (w676986 hs) he
      have w681963 : p + q = s + r := by linear_combination he
      refine w491966 hL (w := -(p - s)) (w681963 ▸ hu) w573381 (neg_ne_zero.2 hw) (by ring) (w681963 ▸ o₁)
        (by rw [← w681963, dotProduct_neg, o₂, neg_zero]) (by rw [dotProduct_neg, w165681, neg_zero]) (w681963 ▸ hlv) ?_
      rw [(hL 4 (p - s) 0).2.2.2.2.1, ← w681963]
      exact w815067

end w439130.w979832.w483981
