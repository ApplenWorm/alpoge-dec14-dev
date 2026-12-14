import P.M35447
import P.M32220

namespace w439130.w902588.w647378.w753944

open w439130.w902588

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w033587 (hL : w325526) (P : w877358 k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m n : ℕ} (hmn : m.Coprime n) (hxm : P.v121985 x = -m) (w286368 : P.v121985 y = -n) (e : ℕ × ℕ → k)
    (he : ∑ p ∈ v746011 m n, algebraMap k F (e p) * x ^ p.1 * y ^ p.2 = 0) :
    ∀ p ∈ v746011 m n, e p = 0 := by
  classical
  have hM := hL.w633397
  have hA := hL.w252861
  have hC := hL.w041664
  have hinj : ∀ p ∈ v746011 m n, ∀ q ∈ v746011 m n,
      m * p.1 + n * p.2 = m * q.1 + n * q.2 → p = q := by
    intro p hp q hq h
    simp only [v746011, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
    have w734129 : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
    have h' : (m : ℤ) * p.1 + n * p.2 = m * q.1 + n * q.2 := by exact_mod_cast h
    have hd : (m : ℤ) ∣ (n : ℤ) * ((q.2 : ℤ) - p.2) := ⟨(p.1 : ℤ) - q.1, by linear_combination -h'⟩
    have hd' : (m : ℤ) ∣ (q.2 : ℤ) - p.2 := w734129.dvd_of_dvd_mul_left hd
    obtain ⟨t, ht⟩ := hd'
    have hp2 : p.2 < m := hp.1.2
    have w423175 : q.2 < m := hq.1.2
    have w846707 : t = 0 := by
      by_contra w846707
      rcases lt_or_gt_of_ne w846707 with hlt | hgt
      · have : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
        omega
      · have : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
        omega
    subst w846707
    have h2 : q.2 = p.2 := by omega
    have hm : 0 < m := by omega
    have h1 : p.1 = q.1 := by
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact Prod.ext h1 h2.symm
  have w472461 : ∀ p ∈ v746011 m n, e p ≠ 0 →
      P.v121985 (algebraMap k F (e p) * x ^ p.1 * y ^ p.2) = -((m * p.1 + n * p.2 : ℕ) : ℤ) := by
    intro p _ hp
    rw [mul_assoc, P.w107207 hM hC hp, hM k F P _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      P.v182947 hM hx, P.v182947 hM hy, hxm, w286368]
    push_cast
    ring
  intro p hp
  by_contra w713276
  have w901280 : ((v746011 m n).filter (fun q => e q ≠ 0)).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, w713276⟩⟩
  obtain ⟨p0, w199828, hmax⟩ :=
    ((v746011 m n).filter (fun q => e q ≠ 0)).exists_max_image (fun q => m * q.1 + n * q.2) w901280
  obtain ⟨hp0, w183632⟩ := Finset.mem_filter.mp w199828
  have w220781 : P.v494659 (-((m * p0.1 + n * p0.2 : ℕ) : ℤ) + 1)
      (∑ q ∈ (v746011 m n).erase p0, algebraMap k F (e q) * x ^ q.1 * y ^ q.2) := by
    apply P.w479887 hA
    intro q hq
    obtain ⟨w175021, hq⟩ := Finset.mem_erase.mp hq
    by_cases w190203 : e q = 0
    · left
      simp [w190203]
    · right
      rw [w472461 q hq w190203]
      have hle := hmax q (Finset.mem_filter.mpr ⟨hq, w190203⟩)
      have hne' : m * q.1 + n * q.2 ≠ m * p0.1 + n * p0.2 := fun h => w175021 (hinj q hq p0 hp0 h)
      have hlt : m * q.1 + n * q.2 < m * p0.1 + n * p0.2 := lt_of_le_of_ne hle hne'
      push_cast at hlt ⊢
      omega
  rw [← Finset.add_sum_erase (v746011 m n) _ hp0] at he
  have w137697 := eq_neg_of_add_eq_zero_left he
  have w112245 := P.w621548 hM w220781
  rw [← w137697] at w112245
  have w029106 : algebraMap k F (e p0) * x ^ p0.1 * y ^ p0.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr w183632) (pow_ne_zero _ hx)) (pow_ne_zero _ hy)
  rcases w112245 with h | h
  · exact w029106 h
  · rw [w472461 p0 hp0 w183632] at h
    omega

omit [w030724 k F] in
theorem w260064 {d : Derivation ℤ k k} {a : Derivation ℤ F F} (hl : w076961 d a) {m n : ℕ}
    {c : ℕ × ℕ → k} {x y : F} (heq : MvPolynomial.aeval ![x, y] (w284285 m n c) = 0)
    (hax : a x = 0) (hay : a y = 0) :
    ∑ p ∈ v746011 m n, algebraMap k F (d (c p)) * x ^ p.1 * y ^ p.2 = 0 := by
  have w462571 : ∀ z : F, a z = 0 → ∀ r : ℕ, a (z ^ r) = 0 := by
    intro z hz r
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  have h0 : a (MvPolynomial.aeval ![x, y] (w284285 m n c)) = 0 := by rw [heq, map_zero]
  simp only [w284285, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  rw [w462571 y hay, zero_add] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, w462571 x hax, w462571 y hay, hl]
  simp only [smul_eq_mul]
  ring

end w439130.w902588.w647378.w753944
