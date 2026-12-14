import P.M56032

noncomputable section

namespace w439130.w772194.w967689

open w439130.w772194

theorem w212357 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem w196658 {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    v137121 l y B = ∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * v015178 B p.2) := by
  simp only [v137121, Fintype.sum_prod_type]

theorem w566596 {k N : ℕ} (y : Fin N → ℂ) (B : Fin k → Fin N → ℂ) :
    w142498 y * w142498 (v015178 B) = ∑ p : Fin N × (Fin k → Fin N), ‖y p.1 * v015178 B p.2‖ ^ 2 := by
  simp only [w142498, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem w759529 {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    ‖v137121 l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ ^ 2) * (w142498 y * w142498 (v015178 B)) := by
  rw [w196658, w566596]
  calc ‖∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * v015178 B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ * ‖y p.1 * v015178 B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem w981506 (hG : w915377) {n M : ℕ}
    {c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ} {y : v506607 (M + 1)}
    {w581994 : Fin (n + 1) → v506607 (M + 1)}
    (h : v137121 c y w581994 ≠ 0) : LinearIndependent ℂ w581994 := by
  obtain ⟨hfac, hli, -⟩ := (hG (M + 1) (n + 1)).1 w581994
  by_contra hind
  have hg : v376252 w581994 ≤ 0 := not_lt.mp fun h' => hind (hli.mp h')
  have hm : w142498 (v015178 w581994) = 0 := by
    refine le_antisymm ?_ (w212357 _)
    rw [← hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hg
  have hz : ∀ α, v015178 w581994 α = 0 := by
    intro α
    unfold w142498 at hm
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hm α
      (Finset.mem_univ _)
    simpa using this
  exact h (by simp [v137121, hz])

theorem w629348 (hG : w915377) {n M : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℝ) :
    ∃ B' : ℝ, ∀ (y : v506607 (M + 1)) (w581994 : Fin (n + 1) → v506607 (M + 1)) (v : v506607 (n + 1))
      (z : ℂ),
      v 0 = 1 → (∀ i, v137121 (c i) y w581994 = v i * z) →
      (∀ a α, ‖y a * v015178 w581994 α‖ ^ 2 ≤ B a α * w142498 fun i => v i * z) →
      w142498 y * v376252 w581994 ≤ B' * (‖v137121 (c 0) y w581994‖ ^ 2 * w142498 v) ∧
        ‖v137121 (c 0) y w581994‖ ^ 2 * w142498 v ≤ B' * (w142498 y * v376252 w581994) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y w581994 v z w961853 hc hB
  obtain ⟨hfac, -, -⟩ := (hG (M + 1) (n + 1)).1 w581994
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : v137121 (c 0) y w581994 = z := by rw [hc 0, w961853, one_mul]
  have w483633 : w142498 (fun i => v i * z) = ‖z‖ ^ 2 * w142498 v := by
    simp only [w142498, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : w142498 y * w142498 (v015178 w581994) = ((n + 1).factorial : ℝ) * (w142498 y * v376252 w581994) := by
    rw [← hfac]; ring
  have hy := w212357 y
  have w156420 : 0 ≤ v376252 w581994 := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [w212357 (v015178 w581994)]
  have hX : 0 ≤ ‖z‖ ^ 2 * w142498 v := mul_nonneg (by positivity) (w212357 v)
  rw [hz]
  constructor
  · have h1 : w142498 y * w142498 (v015178 w581994) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|) * (‖z‖ ^ 2 * w142498 v) := by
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
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2)      *
          (w142498 y * w142498 (v015178 w581994)) := by
      rw [← w483633, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => w759529 (c i) y w581994
    calc ‖z‖ ^ 2 * w142498 v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖        ^ 2) *
            ((n + 1).factorial : ℝ)) * (w142498 y * v376252 w581994) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy w156420)

end w439130.w772194.w967689
