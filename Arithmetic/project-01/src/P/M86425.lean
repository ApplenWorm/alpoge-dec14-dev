import P.M91906

noncomputable section

namespace w439130.w772194.v795747.w967689

theorem w635371 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem w196658 {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    v137121 l y B = ∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * v015178 B p.2) := by
  simp only [v137121, Fintype.sum_prod_type]

theorem w566596 {r N Q : ℕ} (y : Fin N → ℂ) (B : Fin r → Fin Q → ℂ) :
    w142498 y * w142498 (v015178 B) = ∑ p : Fin N × (Fin r → Fin Q), ‖y p.1 * v015178 B p.2‖ ^ 2 := by
  simp only [w142498, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem w759529 {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    ‖v137121 l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ ^ 2) * (w142498 y * w142498 (v015178 B)) := by
  rw [w196658, w566596]
  calc ‖∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * v015178 B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ * ‖y p.1 * v015178 B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem w761555 (hG : w915377) {r Q : ℕ} {B : Fin r → v506607 Q}
    {α : Fin r → Fin Q} (h : v015178 B α ≠ 0) : LinearIndependent ℂ B := by
  obtain ⟨hfac, hli, -⟩ := (hG Q r).1 B
  refine hli.1 ?_
  have hpos : 0 < w142498 (v015178 B) :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h) 2)
      (Finset.single_le_sum (f := fun β => ‖v015178 B β‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ α))
  rw [← hfac] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

theorem w981506 (hG : w915377) {r N Q : ℕ}
    {c : Fin N → (Fin r → Fin Q) → ℂ} {y : v506607 N} {B : Fin r → v506607 Q}
    (h : v137121 c y B ≠ 0) : LinearIndependent ℂ B := by
  by_contra hind
  have hz : ∀ α, v015178 B α = 0 := fun α =>
    by_contra fun hα => hind (w761555 hG hα)
  exact h (by simp [v137121, hz])

theorem w629348 (hG : w915377) {n M Q : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℝ) :
    ∃ B' : ℝ, ∀ (y : v506607 (M + 1)) (w581994 : Fin (n + 1) → v506607 Q) (v : v506607 (n + 1)) (z : ℂ),
      v 0 = 1 → (∀ i, v137121 (c i) y w581994 = v i * z) →
      (∀ a α, ‖y a * v015178 w581994 α‖ ^ 2 ≤ B a α * w142498 fun i => v i * z) →
      w142498 y * v376252 w581994 ≤ B' * (‖v137121 (c 0) y w581994‖ ^ 2 * w142498 v) ∧
        ‖v137121 (c 0) y w581994‖ ^ 2 * w142498 v ≤ B' * (w142498 y * v376252 w581994) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y w581994 v z w961853 hc hB
  obtain ⟨hfac, -, -⟩ := (hG Q (n + 1)).1 w581994
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : v137121 (c 0) y w581994 = z := by rw [hc 0, w961853, one_mul]
  have w483633 : w142498 (fun i => v i * z) = ‖z‖ ^ 2 * w142498 v := by
    simp only [w142498, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : w142498 y * w142498 (v015178 w581994) = ((n + 1).factorial : ℝ) * (w142498 y * v376252 w581994) := by
    rw [← hfac]; ring
  have hy := w635371 y
  have w156420 : 0 ≤ v376252 w581994 := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [w635371 (v015178 w581994)]
  have hX : 0 ≤ ‖z‖ ^ 2 * w142498 v := mul_nonneg (by positivity) (w635371 v)
  rw [hz]
  constructor
  · have h1 : w142498 y * w142498 (v015178 w581994) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|) * (‖z‖ ^ 2 * w142498 v) := by
      rw [w566596, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hB p.1 p.2).trans ?_
      rw [w483633]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
    calc w142498 y * v376252 w581994 ≤ ((n + 1).factorial : ℝ) * (w142498 y * v376252 w581994) :=
          le_mul_of_one_le_left (mul_nonneg hy w156420) hK
      _ = w142498 y * w142498 (v015178 w581994) := hS.symm
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · have hsum : w142498 (fun i => v i * z) = ∑ i, ‖v137121 (c i) y w581994‖ ^ 2 := by simp only [w142498, hc]
    have h2 : ‖z‖ ^ 2 * w142498 v ≤
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
          (w142498 y * w142498 (v015178 w581994)) := by
      rw [← w483633, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => w759529 (c i) y w581994
    calc ‖z‖ ^ 2 * w142498 v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
            ((n + 1).factorial : ℝ)) * (w142498 y * v376252 w581994) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy w156420)

theorem w797268 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (y : v506607 N) {ι : Type} (B : ι → v506607 N) (hB : ∀ a, ∃ c, v279246 σ y c = B a) {V : v506607 N}
    (hV : V ∈ Submodule.span ℂ (Set.range B)) : ∃ c, v279246 σ y c = V := by
  induction hV using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hB a
  | zero => exact ⟨0, funext fun l => by simp [v279246]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hx'
    exact ⟨c + c', funext fun l => by simp [v279246, add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, funext fun l => by simp [v279246, Finset.mul_sum, mul_assoc]⟩

end w439130.w772194.v795747.w967689
