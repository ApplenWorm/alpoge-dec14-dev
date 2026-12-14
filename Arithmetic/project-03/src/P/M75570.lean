module
public import P.M31310
public import P.M23106

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

namespace w466598

variable (P : w466598 g M)

private theorem w815715 {σ : Type*} {I : Ideal (MvPolynomial σ ℤ)} {a : ℕ} (b : ℕ)
    {x : MvPolynomial σ ℤ} (hx : C (a : ℤ) * x ∈ I) : C ((a * b : ℕ) : ℤ) * x ∈ I := by
  have h : C ((a * b : ℕ) : ℤ) * x = C (b : ℤ) * (C (a : ℤ) * x) := by
    rw [Nat.cast_mul, C_mul]
    ring
  rw [h]
  exact I.mul_mem_left _ hx

private theorem w174145 {α : Type*} (F : α → w666587 g M) {c : ℕ} (hc : 0 < c)
    (W : α → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (F f).1)
    {y : w666587 g M} (hy : y ∈ (Ideal.span (Set.range F)).radical) {q : MvPolynomial P.v185394 ℤ}
    (hq : aeval P.w763552 q = algebraMap (w034115 g) (w951984 g) y.1) :
    ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * q ∈ (P.v714870 ⊔ Ideal.span (Set.range W)).radical := by
  obtain ⟨m, hm⟩ := hy
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hm
  choose n G hn hG using fun i => P.w298428 (a i).2
  set L : ℕ := ∏ i ∈ a.support, n i with w842274
  have hL : 0 < L := Finset.prod_pos fun i _ => hn i
  set H : α → MvPolynomial P.v185394 ℤ := fun i => C ((L / n i : ℕ) : ℤ) * G i with w736681
  have hH : ∀ i ∈ a.support, aeval P.w763552 (H i) =
      L * algebraMap (w034115 g) (w951984 g) (a i).1 := by
    intro i hi
    have hdvd : n i ∣ L := Finset.dvd_prod_of_mem n hi
    simp only [w736681, map_mul, map_natCast, hG]
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  let φ : w666587 g M →+* w951984 g :=
    (algebraMap (w034115 g) (w951984 g)).comp (w666587 g M).val.toRingHom
  have hφ : ∀ z : w666587 g M, φ z = algebraMap (w034115 g) (w951984 g) z.1 := fun _ => rfl
  have hsum : φ (y ^ m) = ∑ i ∈ a.support, φ (a i) * φ (F i) := by
    rw [← ha, Finsupp.sum, map_sum]
    simp only [map_mul]
  set Q : MvPolynomial P.v185394 ℤ :=
    C ((c * L : ℕ) : ℤ) * q ^ m - ∑ i ∈ a.support, H i * W i with w880091
  have hQ : Q ∈ P.v714870 := by
    change Q ∈ RingHom.ker _
    rw [RingHom.mem_ker]
    have e1 : aeval P.w763552 (∑ i ∈ a.support, H i * W i) =
        ∑ i ∈ a.support, (c * L : w951984 g) * (φ (a i) * φ (F i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_mul, hH i hi, hW i, ← hφ, ← hφ]
      ring
    rw [w880091, map_sub, e1, ← Finset.mul_sum, ← hsum, map_mul, map_pow, hq, ← hφ, map_pow]
    simp only [map_mul, map_natCast, Nat.cast_mul]
    ring
  refine ⟨c * L, Nat.mul_pos hc hL, m + 1, ?_⟩
  have hmem : C ((c * L : ℕ) : ℤ) * q ^ m ∈ P.v714870 ⊔ Ideal.span (Set.range W) := by
    have h : C ((c * L : ℕ) : ℤ) * q ^ m = Q + ∑ i ∈ a.support, H i * W i := by
      rw [w880091, sub_add_cancel]
    rw [h]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hQ) (Ideal.sum_mem _ fun i _ => ?_)
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
  have h : (C ((c * L : ℕ) : ℤ) * q) ^ (m + 1) =
      (C ((c * L : ℕ) : ℤ) ^ m * q) * (C ((c * L : ℕ) : ℤ) * q ^ m) := by
    ring
  rw [h]
  exact Ideal.mul_mem_left _ _ hmem

theorem w711683 (w062432 : w688208 g M) {c : ℕ} (hc : 0 < c)
    (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    (D : (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ)
    (hD : ∀ E, aeval P.w763552 (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E))
    {r : ℕ} (ch : Fin r → MvPolynomial P.v185394 ℤ)
    (hch : ∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ,
      (∀ σ, n σ ≠ 0 → w908040 σ) ∧
        aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n)) :
    ∃ N : ℕ, 0 < N ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.v714870 ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.v714870 ⊔ Ideal.span (Set.range D)).radical := by
  classical
  choose n hn hnq using hch
  let y : Fin r → w666587 g M := fun k => ∑ σ, (n k σ : w666587 g M) * w890875 M σ
  have hy : ∀ k, aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (y k).1 := by
    intro k
    rw [hnq k, w692956]
    congr 1
    simp [y]
  have hmem : ∀ k (S : Set (w666587 g M)),
      (∀ σ, w908040 σ → w890875 M σ ∈ (Ideal.span S).radical) →
        y k ∈ (Ideal.span S).radical := by
    intro k S hS
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases h0 : n k σ = 0
    · simp [h0]
    · exact Ideal.mul_mem_left _ _ (hS σ (hn k σ h0))
  have w284395 : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.v714870 ⊔ Ideal.span (Set.range W)).radical :=
    fun k => P.w174145 (fun f => ⟨w725268 M f, w616626 M f⟩) hc W hW
      (hmem k _ fun σ hσ => (w062432.1 σ hσ).1) (hy k)
  have w732115 : ∀ k, ∃ N : ℕ, 0 < N ∧ C (N : ℤ) * ch k ∈ (P.v714870 ⊔ Ideal.span (Set.range D)).radical :=
    fun k => P.w174145 (fun E => ⟨w829896 M E, w740119 M E⟩) hc D hD
      (hmem k _ fun σ hσ => (w062432.1 σ hσ).2) (hy k)
  choose w219913 w493987 w910361 using w284395
  choose w278384 w393929 w719035 using w732115
  refine ⟨∏ k, w219913 k * w278384 k, Finset.prod_pos fun k _ => Nat.mul_pos (w493987 k) (w393929 k), fun k => ?_⟩
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun k => w219913 k * w278384 k) (Finset.mem_univ k)
  constructor
  · have h := w815715 (w278384 k * e) (w910361 k)
    rwa [← mul_assoc, ← he] at h
  · have h := w815715 (w219913 k * e) (w719035 k)
    rwa [← mul_assoc, mul_comm (w278384 k), ← he] at h

end w466598

end w439130.w611278
