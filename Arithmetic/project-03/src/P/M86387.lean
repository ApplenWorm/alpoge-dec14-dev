module
public import P.M59263

@[expose] public section

noncomputable section
namespace w439130.w364882.Order
open MvPolynomial w439130.V.w618655
open scoped Nat

variable {K : Type} [Field K] [CharZero K]

theorem w231033 {ι : Type} (w : ι → K) {x : K} (hx : x ∈ w978860 w) :
    ∃ M : ℕ, 0 < M ∧ (M : K) * x ∈ Subring.closure (Set.range w) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using Subring.subset_closure hx⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have h : (q.den : K) * algebraMap ℚ K q = (q.num : K) := by
      rw [eq_ratCast, Rat.cast_def]
      field_simp
    rw [h]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨M, hM, w006910⟩ := hx
    obtain ⟨M', hM', w967500⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x + y) = (M' : K) * ((M : K) * x) + (M : K) * ((M' : K) * y) := by
      push_cast; ring
    rw [h]
    exact add_mem (mul_mem (natCast_mem _ _) w006910) (mul_mem (natCast_mem _ _) w967500)
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM, w006910⟩ := hx
    obtain ⟨M', hM', w967500⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x * y) = ((M : K) * x) * ((M' : K) * y) := by push_cast; ring
    rw [h]
    exact mul_mem w006910 w967500

theorem w178808 {ι : Type} (w : ι → K) (N : ℕ) {x : K} (hx : x ∈ w116803 N w) : x ∈ w978860 w := by
  have h : w116803 N w ≤ (w978860 w).toSubring := by
    rw [w116803, Subring.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · have h := (w978860 w).algebraMap_mem ((N : ℚ)⁻¹)
      simpa using h
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact h hx

variable {G : ℕ → ℕ}

theorem w485986 (hK : v983226 G) (E : w198150) {g : ℕ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : ι → E.K) (v : κ × μ → E.K) (hw : E.w889322 g w) (w573381 : E.w889322 g v) (hκ : Fintype.card κ ≤ g) :
    ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ, (∀ i j, v992012 (G g) (b i j)) ∧
      (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
      ∀ a : κ → E.K, (∀ j, a j ∈ w978860 w) → (∀ s, ∑ j, a j * v (j, s) = 0) →
        ∃ c : Fin (G g) → E.K, (∀ i, c i ∈ w978860 w) ∧ ∀ j, a j = ∑ i, c i * aeval w (b i j) := by
  classical
  obtain ⟨b, hb, w050337, w264725⟩ := hK E g ι κ μ w v hw w573381 hκ
  refine ⟨b, hb, w050337, fun a ha hs => ?_⟩
  choose M w646646 hM using fun j => w231033 w (ha j)
  have hP0 : 0 < ∏ j, M j := Finset.prod_pos fun j _ => w646646 j
  have w595136 : (G g)! * ∏ j, M j ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero _) hP0.ne'
  have hmem : ∀ j, a j ∈ w116803 ((G g)! * ∏ j, M j) w := by
    intro j
    obtain ⟨q, hq⟩ : M j ∣ ∏ j, M j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have w691808 : (M j : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (w646646 j).ne'
    have hN : (((G g)! * ∏ j, M j : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr w595136
    have h : a j = (((G g)! * q : ℕ) : E.K) * ((((G g)! * ∏ j, M j : ℕ) : E.K))⁻¹ * ((M j : E.K) * a j) := by
      rw [hq] at hN ⊢
      push_cast at hN ⊢
      have h1 : ((G g)! : E.K) ≠ 0 := left_ne_zero_of_mul hN
      have w190203 : (q : E.K) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
      field_simp
    rw [h]
    refine mul_mem (mul_mem (natCast_mem _ _) (Subring.subset_closure (Set.mem_insert _ _)))
      (Subring.closure_mono (Set.subset_insert _ _) (hM j))
  obtain ⟨c, hc⟩ := w264725 _ w595136 (dvd_mul_right _ _) (fun j => ⟨a j, hmem j⟩) hs
  exact ⟨fun i => c i, fun i => w178808 w _ (c i).2, hc⟩

end w439130.w364882.Order
