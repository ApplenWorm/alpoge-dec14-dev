import P.M98518

noncomputable section

namespace w439130.D

namespace w614120

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (w120220 : Derivation K B B)

theorem w668365 (a b : B) : w120220 (a * b) = a * w120220 b + b * w120220 a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem w927851 (g u : B) : v424999 w120220 g u 1 = w120220 u := rfl

theorem w508719 (g u : B) (j : ℕ) :
    v424999 w120220 g u (j + 2) =
      g * w120220 (v424999 w120220 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (w120220 g * v424999 w120220 g u (j + 1)) := rfl

theorem w553031 (g u : B) (j : ℕ) :
    v424999 w120220 g u (j + 1 + 1) =
      g * w120220 (v424999 w120220 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (w120220 g * v424999 w120220 g u (j + 1)) := rfl

theorem w065114 {c : B} (hc : w120220 c = 0) (g u : B) (j : ℕ) :
    v424999 w120220 g (c * u) j = c * v424999 w120220 g u j := by
  have key : ∀ j, v424999 w120220 g (c * u) j = c * v424999 w120220 g u j ∧
      v424999 w120220 g (c * u) (j + 1) = c * v424999 w120220 g u (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, w927851, w927851, w668365, hc, mul_zero, add_zero]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [w553031, w553031, ih.2, w668365, hc]
      ring
  exact (key j).1

theorem w402008 (g u v : B) (j : ℕ) : v424999 w120220 g (u + v) j = v424999 w120220 g u j + v424999 w120220 g v j := by
  have key : ∀ j, v424999 w120220 g (u + v) j = v424999 w120220 g u j + v424999 w120220 g v j ∧
      v424999 w120220 g (u + v) (j + 1) = v424999 w120220 g u (j + 1) + v424999 w120220 g v (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, w927851, w927851, w927851, map_add]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [w553031 w120220 g (u + v), w553031 w120220 g u, w553031 w120220 g v, ih.2, map_add]
      ring
  exact (key j).1

theorem w133488 (p : ℕ) (g w579066 : B) {c : B} (hc : w120220 c = 0) (u : B) :
    proj p w120220 g w579066 (c * u) = c * proj p w120220 g w579066 u := by
  simp only [proj, w065114 w120220 hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem w145369 (p : ℕ) (g w579066 u v : B) :
    proj p w120220 g w579066 (u + v) = proj p w120220 g w579066 u + proj p w120220 g w579066 v := by
  simp only [proj, w402008, mul_add, Finset.sum_add_distrib]
  ring

theorem w724971 (p : ℕ) (g w579066 u : B) :
    proj p w120220 g w579066 u - g ^ (2 * p) * u ∈ Ideal.span {w579066} := by
  rw [proj, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj1).mul_right _).mul_right _).mul_right _

theorem w520386 {w579066 x : B} (n : ℕ) (hx : x ∈ Ideal.span {w579066 ^ n}) :
    w120220 x ∈ Ideal.span {w579066 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [w668365, Derivation.leibniz_pow]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · rw [smul_eq_mul, nsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨(n : B) * w120220 w579066, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow w579066 (Nat.sub_le n 1))

theorem w471189 (g w579066 E : B) (hw0 : w120220 w579066 = g) :
    v424999 w120220 g (w579066 * E) 1 = w579066 * v424999 w120220 g E 1 + g * E := by
  rw [w927851, w927851, w668365, hw0]
  ring

theorem w068147 (g w579066 E : B) (hw0 : w120220 w579066 = g) (i : ℕ) :
    v424999 w120220 g (w579066 * E) (i + 2) =
      w579066 * v424999 w120220 g E (i + 2) + ((i + 2 : ℕ) : B) * (g * g) * v424999 w120220 g E (i + 1) := by
  induction i with
  | zero =>
    rw [w508719 w120220 g (w579066 * E) 0, w508719 w120220 g E 0]
    simp only [zero_add, w471189 w120220 g w579066 E hw0, w927851, map_add, w668365, hw0]
    push_cast
    ring
  | succ i ih =>
    have hY := w508719 w120220 g E i
    rw [w508719 w120220 g (w579066 * E) (i + 1), w508719 w120220 g E (i + 1), show i + 1 + 1 = i + 2 from rfl, ih]
    simp only [map_add, w668365, hw0, Derivation.map_natCast]
    push_cast at hY ⊢
    linear_combination (-((i : B) + 2) * (g * g)) * hY

theorem w298335 (p : ℕ) (g w579066 w247127 E : B) (hw1 : w120220 w247127 = -(w579066 ^ (p - 1) * g)) (j : ℕ) :
    v424999 w120220 g (w247127 * E) j - w247127 * v424999 w120220 g E j ∈ Ideal.span {w579066 ^ (p - j)} := by
  have key : ∀ j, (v424999 w120220 g (w247127 * E) j - w247127 * v424999 w120220 g E j ∈ Ideal.span {w579066 ^ (p - j)}) ∧
      (v424999 w120220 g (w247127 * E) (j + 1) - w247127 * v424999 w120220 g E (j + 1) ∈ Ideal.span {w579066 ^ (p - (j + 1))}) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · show w247127 * E - w247127 * E ∈ _
        rw [sub_self]
        exact Ideal.zero_mem _
      · rw [zero_add, w927851, w927851, w668365, hw1, add_sub_cancel_left]
        exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hD := w520386 w120220 _ ih.2
      rw [Nat.sub_sub] at hD
      have heq : v424999 w120220 g (w247127 * E) (j + 1 + 1) - w247127 * v424999 w120220 g E (j + 1 + 1) =
          g * w120220 (v424999 w120220 g (w247127 * E) (j + 1) - w247127 * v424999 w120220 g E (j + 1)) +
            g * (v424999 w120220 g E (j + 1) * w120220 w247127) -
            ((2 * j + 1 : ℕ) : B) * w120220 g * (v424999 w120220 g (w247127 * E) (j + 1) - w247127 * v424999 w120220 g E (j + 1)) := by
        rw [w553031 w120220 g (w247127 * E) j, w553031 w120220 g E j, map_sub, w668365 w120220 w247127]
        ring
      rw [heq]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)))
        (Ideal.mul_mem_left _ _
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow w579066 (by omega)) ih.2))
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow w579066 (by omega))))
  exact (key j).1

theorem w962762 (p : ℕ) [CharP K p] (g w579066 v E : B) (hw0 : w120220 w579066 = g)
    (w573381 : v = -w579066) (n : ℕ) (hn : n + 2 ≤ p) :
    g ^ (2 * p) * (w579066 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        v ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * v424999 w120220 g (w579066 * E) j =
      v ^ (n + 1) * w579066 * algebraMap K B (((n + 1).factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * (n + 1)) *
        v424999 w120220 g E (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, w471189 w120220 g w579066 E hw0]
    have hA : algebraMap K B (((Nat.factorial 1 : ℕ) : K)⁻¹) = 1 := by simp
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    linear_combination (w579066 * E) * hg + (v * g ^ (2 * p + 1 - 2 * 1) * g * E) * hA +
      (g ^ (2 * p + 1 - 2 * 1) * g * E) * w573381
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      ih (by omega), show n + 1 + 1 = n + 2 from rfl, w068147 w120220 g w579066 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul]
      congr 1
      rw [hfac, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg1 : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) := by
      rw [← sq, ← pow_add]
      congr 1
      omega
    linear_combination (v ^ (n + 2) * g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) * v424999 w120220 g E (n + 1)) * ha -
      (v ^ (n + 1) * v * algebraMap K B (((n + 1).factorial : K)⁻¹) * v424999 w120220 g E (n + 1)) * hg1 +
      (v ^ (n + 1) * algebraMap K B (((n + 1).factorial : K)⁻¹) * v424999 w120220 g E (n + 1) *
        g ^ (2 * p + 1 - 2 * (n + 1))) * w573381

theorem w300879 (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g w579066 E : B) (hw0 : w120220 w579066 = g) :
    proj p w120220 g w579066 (w579066 * E) ∈ Ideal.span {w579066 ^ p} := by
  have h2 := hp.out.two_le
  have key := w962762 w120220 p g w579066 (-w579066) E hw0 rfl (p - 2) (by omega)
  rw [show p - 2 + 2 = p by omega] at key
  rw [proj, key, neg_pow]
  refine Ideal.mem_span_singleton.mpr ⟨(-1) ^ (p - 2 + 1) * algebraMap K B (((p - 2 + 1).factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * (p - 2 + 1)) * v424999 w120220 g E (p - 2 + 1), ?_⟩
  have hw : w579066 ^ p = w579066 ^ (p - 2 + 1) * w579066 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hw]
  ring

theorem w408687 (p : ℕ) (g w579066 w247127 E : B) (hw1 : w120220 w247127 = -(w579066 ^ (p - 1) * g)) :
    proj p w120220 g w579066 (w247127 * E) ∈ Ideal.span {w579066 ^ p, w247127} := by
  have h1 : w247127 ∈ Ideal.span ({w579066 ^ p, w247127} : Set B) := Ideal.subset_span (by simp)
  have h0 : w579066 ^ p ∈ Ideal.span ({w579066 ^ p, w247127} : Set B) := Ideal.subset_span (by simp)
  rw [proj]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj => ?_)
  · rw [mul_comm w247127 E, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  · have w070888 : j ≤ p := (Finset.mem_Ico.mp hj).2.le
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (w298335 w120220 p g w579066 w247127 E hw1 j)
    have hX : v424999 w120220 g (w247127 * E) j = v424999 w120220 g E j * w247127 + z * w579066 ^ (p - j) := by
      rw [hz]
      ring
    have w462571 : w579066 ^ p = w579066 ^ j * w579066 ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' w070888]
    rw [hX, neg_pow]
    have hsplit : (-1) ^ j * w579066 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
        (v424999 w120220 g E j * w247127 + z * w579066 ^ (p - j)) =
        ((-1) ^ j * w579066 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * v424999 w120220 g E j) * w247127 +
        ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * z) * w579066 ^ p := by
      rw [w462571]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h0)

end w614120

theorem w514587 : w614120 := by
  unfold w614120
  intro p _ K _ _ B _ _ _ w120220 g w579066 w247127 _ hw0 hw1
  refine ⟨fun c u hc => w614120.w133488 w120220 p g w579066 hc u, fun u v => w614120.w145369 w120220 p g w579066 u v,
    fun u => w614120.w724971 w120220 p g w579066 u, fun E => ⟨?_, w614120.w408687 w120220 p g w579066 w247127 E hw1⟩⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (w614120.w300879 w120220 p g w579066 E hw0)

end w439130.D
