module
public import P.M09964

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {R S : Type} [CommRing R] [CommRing S] {d d' : ℕ} {q q' : R[X][Y]}

theorem w286085 : w856334 d q ↔ ∀ j, q.coeff j = 0 ∨ (q.coeff j).natDegree + j ≤ d := by
  refine ⟨fun h j => or_iff_not_imp_left.2 fun hq => h _ _ (leadingCoeff_ne_zero.2 hq),
    fun h i j hij => ?_⟩
  rcases h j with h0 | h1
  · simp [h0] at hij
  · exact (Nat.add_le_add_right (le_natDegree_of_ne_zero hij) j).trans h1

theorem w856334.mono (h : w856334 d q) (hd : d ≤ d') : w856334 d' q := by
  exact fun i j hij => (h i j hij).trans hd

theorem w856334.v951357 (h : w856334 d q) : q.natDegree ≤ d := by
  rcases w286085.1 h q.natDegree with h0 | h1
  · simp [leadingCoeff_eq_zero.1 h0]
  · omega

theorem w856334.w568967 (h : w856334 d q) (j : ℕ) : (q.coeff j).natDegree ≤ d - j := by
  rcases w286085.1 h j with h0 | h1
  · simp [h0]
  · omega

private theorem w856334.w035567 (h : w856334 d q) {i j : ℕ} (hij : ¬i + j ≤ d) :
    (q.coeff j).coeff i = 0 :=
  not_imp_comm.1 (h i j) hij

theorem w856334.add (h : w856334 d q) (h' : w856334 d q') : w856334 d (q + q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_add, coeff_add, h.w035567 hlt, h'.w035567 hlt, add_zero] at hij
  exact hij rfl

theorem w856334.v121055 (h : w856334 d q) (h' : w856334 d q') : w856334 d (q - q') := by
  intro i j hij
  by_contra hlt
  rw [coeff_sub, coeff_sub, h.w035567 hlt, h'.w035567 hlt, sub_zero] at hij
  exact hij rfl

theorem w856334.mul (h : w856334 d q) (h' : w856334 d' q') : w856334 (d + d') (q * q') := by
  intro i j hij
  rw [coeff_mul, finsetSum_coeff] at hij
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul] at hx0
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
  have h1 := h _ _ (left_ne_zero_of_mul hy0)
  have h2 := h' _ _ (right_ne_zero_of_mul hy0)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
  omega

theorem w856334.pow (h : w856334 d q) (m : ℕ) : w856334 (m * d) (q ^ m) := by
  induction m with
  | zero =>
    intro i j hij
    rw [pow_zero, coeff_one] at hij
    split_ifs at hij with hj
    · rw [coeff_one] at hij
      split_ifs at hij with hi
      · omega
      · exact absurd rfl hij
    · exact absurd (coeff_zero i) hij
  | succ m ih => rw [pow_succ, add_one_mul]; exact ih.mul h

theorem w856334.v078602 {ι : Type} (s : Finset ι) {f : ι → R[X][Y]} (h : ∀ i ∈ s, w856334 d (f i)) :
    w856334 d (∑ i ∈ s, f i) := by
  exact Finset.sum_induction _ (w856334 d) (fun _ _ => w856334.add) (fun i j hij => by simp at hij) h

theorem w030161 {p : R[X]} (hp : p.natDegree ≤ d) : w856334 d (C p) := by
  intro i j hij
  rw [coeff_C] at hij
  split_ifs at hij with hj
  · have := le_natDegree_of_ne_zero hij
    omega
  · simp at hij

theorem w914944 : w856334 1 (Y : R[X][Y]) := by
  intro i j hij
  rw [coeff_X] at hij
  split_ifs at hij with hj
  · rw [coeff_one] at hij
    split_ifs at hij with hi
    · omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem w856334.v367928 (h : w856334 d q) : w856334 (d - 1) (derivative q) := by
  intro i j hij
  rw [coeff_derivative, ← Nat.cast_succ, coeff_mul_natCast] at hij
  have := h i (j + 1) (left_ne_zero_of_mul hij)
  omega

theorem w856334.map (h : w856334 d q) (f : R →+* S) : w856334 d (q.map (mapRingHom f)) := by
  intro i j hij
  rw [coeff_map, coe_mapRingHom, coeff_map] at hij
  exact h i j fun h0 => hij (by rw [h0, map_zero])

theorem w856334.v074346 {f : R →+* S} (hf : Function.Injective f)
    (h : w856334 d (q.map (mapRingHom f))) : w856334 d q := by
  intro i j hij
  refine h i j ?_
  rw [coeff_map, coe_mapRingHom, coeff_map]
  exact fun h0 => hij (hf (by rw [h0, map_zero]))

private theorem w856334.w373353 [Algebra R S] (h : w856334 d q) (u v : S) :
    aevalAeval u v q = ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
      algebraMap R S ((q.coeff j).coeff i) * u ^ i * v ^ j := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h.v951357)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := h.w568967 j
  rw [Finset.mem_range] at hj
  rw [aeval_eq_sum_range' (n := d + 1 - j) (by omega), Finset.sum_mul]
  simp only [Algebra.smul_def]

theorem w856334.w365804 [Algebra R S] (h : w856334 d q) (u v : S) :
    aevalAeval u v q = w853463 d q 1 u v := by
  rw [h.w373353, w853463]
  simp only [one_pow, mul_one]

theorem w167107 [Algebra R S] (d : ℕ) (q : R[X][Y]) (t w u v : S) :
    w853463 d q (t * w) (t * u) (t * v) = t ^ d * w853463 d q w u v := by
  simp only [w853463, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  obtain ⟨k, rfl⟩ : ∃ k, d = i + j + k := ⟨d - i - j, by omega⟩
  rw [show i + j + k - i - j = k by omega]
  ring

theorem w856334.w442375 {E : Type} [Field E] [Algebra R E] (h : w856334 d q) {w : E}
    (hw : w ≠ 0) (u v : E) : w853463 d q w u v = w ^ d * aevalAeval (u / w) (v / w) q := by
  rw [h.w365804, ← w167107, mul_one, mul_div_cancel₀ _ hw, mul_div_cancel₀ _ hw]

section w738162

variable [Algebra R S] {io : Type} {e : io → S} {m m' : ℕ}

theorem w182067 {s : S} :
    s ∈ w104117 R e m ↔ ∃ Φ : MvPolynomial io R, Φ.IsHomogeneous m ∧ MvPolynomial.aeval e Φ = s := by
  simp [w104117, Submodule.mem_map]

theorem w489454 : w104117 R e 1 = Submodule.span R (Set.range e) := by
  rw [w104117, MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

theorem w810149 {s t : S} (hs : s ∈ w104117 R e m) (ht : t ∈ w104117 R e m') :
    s * t ∈ w104117 R e (m + m') := by
  obtain ⟨Φ, hΦ, rfl⟩ := w182067.1 hs
  obtain ⟨Ψ, hΨ, rfl⟩ := w182067.1 ht
  exact w182067.2 ⟨Φ * Ψ, hΦ.mul hΨ, map_mul _ _ _⟩

theorem w016493 {s : S} (hs : s ∈ w104117 R e m) (j : ℕ) :
    s ^ j ∈ w104117 R e (j * m) := by
  obtain ⟨Φ, hΦ, rfl⟩ := w182067.1 hs
  exact w182067.2 ⟨Φ ^ j, by rw [mul_comm]; exact hΦ.pow j, map_pow _ _ _⟩

theorem w628809 {w u v : S} (hw : w ∈ w104117 R e 1) (hu : u ∈ w104117 R e 1)
    (w573381 : v ∈ w104117 R e 1) (d : ℕ) (q : R[X][Y]) : w853463 d q w u v ∈ w104117 R e d := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  convert w810149 (w016493 hu i)
    (w810149 (w016493 w573381 j) (w016493 hw (d - i - j))) using 2
  omega

end w738162

end w439130.w250134
