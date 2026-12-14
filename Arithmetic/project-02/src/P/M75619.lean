import P.M17132

noncomputable section
namespace w439130.w618655.w625482
open w902588 w584360 w059468
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K]

theorem w534121 (z : Fin 2 → K) (D : ℕ) (y : ℕ × ℕ → ℂ) :
    MvPolynomial.aeval z (w455305 D y) =
      ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
  unfold w455305
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem w827828 (z : Fin 2 → K) (D N : ℕ) (c : Fin (D + 1) × Fin N → ℂ)
    (φ : Fin (D + 1) × Fin N → ℕ × ℕ) (hφ : Function.Injective φ)
    (w078812 : ∀ p, φ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1))
    (v : Fin (D + 1) × Fin N → K) (w573381 : ∀ p, z 0 ^ (φ p).1 * z 1 ^ (φ p).2 = v p) :
    ∃ y : ℕ × ℕ → ℂ, MvPolynomial.aeval z (w455305 D y) = ∑ p, c p • v p := by
  let y : ℕ × ℕ → ℂ := fun m => if h : ∃ p, φ p = m then c h.choose else 0
  have hy : ∀ p, y (φ p) = c p := by
    intro p
    have h : ∃ q, φ q = φ p := ⟨p, rfl⟩
    simp only [y, dif_pos h]
    rw [hφ h.choose_spec]
  refine ⟨y, ?_⟩
  rw [w534121]
  have e1 : ∑ p, c p • v p = ∑ m ∈ Finset.univ.image φ, y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact hφ h)]
    exact Finset.sum_congr rfl fun p _ => by rw [hy, w573381]
  rw [e1]
  symm
  apply Finset.sum_subset
  · intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact w078812 p
  · intro m _ hm
    have : ¬ ∃ p, φ p = m := by
      rintro ⟨p, rfl⟩; exact hm (Finset.mem_image_of_mem φ (Finset.mem_univ p))
    have hy0 : y m = 0 := dif_neg this
    rw [hy0, zero_smul]

variable [w030724 ℂ K] (L : w325526)
include L

theorem w774554 (hP : w300994) (z : Fin 2 → K) (n : ℕ) (hz : ∀ j, w668302 ℂ (z j) ≤ n)
    (D : ℕ) (y : ℕ × ℕ → ℂ) : w668302 ℂ (MvPolynomial.aeval z (w455305 D y)) ≤ 2 * D * n := by
  have hPl := hP ℂ K
  obtain ⟨w465394, w555326, w674128, h0⟩ := (hPl.le (z 0) (w668302 ℂ (z 0))).mp le_rfl
  obtain ⟨w926895, w087074, w521698, h1⟩ := (hPl.le (z 1) (w668302 ℂ (z 1))).mp le_rfl
  let E : v211053 ℂ K := (D : ℤ) • w465394 + (D : ℤ) • w926895
  have w203611 : ∀ P, E P = (D : ℤ) * w465394 P + (D : ℤ) * w926895 P := by intro P; simp [E]
  refine (hPl.le _ (2 * D * n)).mpr ⟨E, ?_, ?_, ?_⟩
  · rw [Finsupp.le_def]; intro P
    have a0 : 0 ≤ w465394 P := by simpa using Finsupp.le_def.mp w555326 P
    have a1 : 0 ≤ w926895 P := by simpa using Finsupp.le_def.mp w087074 P
    simp only [Finsupp.coe_zero, Pi.zero_apply]; rw [w203611]; positivity
  · rw [w872734]
    have w277002 : w465394.v957260 ≤ n := by have := hz 0; omega
    have w747348 : w926895.v957260 ≤ n := by have := hz 1; omega
    push_cast; nlinarith
  · rw [w534121]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, w304552⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_range] at hm1 w304552
    rw [L.w335429 ℂ K]; intro P
    have w586492 := w830022 L ((L.w335429 ℂ K w465394 _).mp h0 P) m.1
    have g1 := w830022 L ((L.w335429 ℂ K w926895 _).mp h1 P) m.2
    apply w826404 L (w058150 L w586492 g1)
    have a0 : 0 ≤ w465394 P := by simpa using Finsupp.le_def.mp w555326 P
    have a1 : 0 ≤ w926895 P := by simpa using Finsupp.le_def.mp w087074 P
    have c0 : (m.1 : ℤ) ≤ D := by omega
    have c1 : (m.2 : ℤ) ≤ D := by omega
    rw [w203611]; nlinarith

end w439130.w618655.w625482
