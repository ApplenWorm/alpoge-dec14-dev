import P.M39600

noncomputable section

namespace w403962.w897473

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (w120220 : Derivation K B B)

private theorem w668365 (a b : B) : w120220 (a * b) = a * w120220 b + b * w120220 a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem w305498 (g u : B) (j : ℕ) :
    w267699 w120220 g u (j + 2) = g * w120220 (w267699 w120220 g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (w120220 g * w267699 w120220 g u (j + 1)) := rfl

private theorem w175391 {c : B} (hc : w120220 c = 0) (g u : B) :
    ∀ j, w267699 w120220 g (c * u) j = c * w267699 w120220 g u j
  | 0 => rfl
  | 1 => by simp [w267699, hc]
  | j + 2 => by
    rw [w305498, w305498, w175391 hc g u (j + 1),
      w668365, hc]
    ring

private theorem w664670 (g u v : B) :
    ∀ j, w267699 w120220 g (u + v) j = w267699 w120220 g u j + w267699 w120220 g v j
  | 0 => rfl
  | 1 => map_add w120220 u v
  | j + 2 => by
    rw [w305498, w305498, w305498,
      w664670 g u v (j + 1), map_add]
    ring

theorem w499391 (p : ℕ) (g w579066 : B) {c : B} (hc : w120220 c = 0) (u : B) :
    w514587 p w120220 g w579066 (c * u) = c * w514587 p w120220 g w579066 u := by
  simp only [w514587, w175391 w120220 hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem w499844 (p : ℕ) (g w579066 u v : B) :
    w514587 p w120220 g w579066 (u + v) = w514587 p w120220 g w579066 u + w514587 p w120220 g w579066 v := by
  simp only [w514587, w664670, mul_add, Finset.sum_add_distrib]
  ring

theorem w962530 (p : ℕ) (g w579066 u : B) :
    w514587 p w120220 g w579066 u - g ^ (2 * p) * u ∈ Ideal.span {w579066} := by
  rw [w514587, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj).mul_right _).mul_right _).mul_right _

private theorem w520386 {w579066 x : B} (n : ℕ) (hx : x ∈ Ideal.span {w579066 ^ n}) :
    w120220 x ∈ Ideal.span {w579066 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [w668365, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.mem_span_singleton.mpr ⟨(n : B) * w120220 w579066, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow w579066 (Nat.sub_le n 1))

private theorem w760262 (g w579066 E : B) (hw0 : w120220 w579066 = g) :
    w267699 w120220 g (w579066 * E) 1 = w579066 * w267699 w120220 g E 1 + g * E := by
  simp only [w267699, w668365, hw0]
  ring

private theorem w196000 (g w579066 E : B) (hw0 : w120220 w579066 = g) :
    ∀ j, w267699 w120220 g (w579066 * E) (j + 2) =
      w579066 * w267699 w120220 g E (j + 2) + ((j + 2 : ℕ) : B) * g ^ 2 * w267699 w120220 g E (j + 1)
  | 0 => by
    rw [w305498, w305498, w760262 w120220 g w579066 E hw0]
    simp only [w267699, map_add, w668365, hw0, sq]
    push_cast
    ring
  | j + 1 => by
    have hY := w305498 w120220 g E j
    rw [w305498, w305498 w120220 g E (j + 1),
      w196000 g w579066 E hw0 j]
    simp only [map_add, w668365, hw0, Derivation.map_natCast, sq]
    push_cast at hY ⊢
    linear_combination (-((j : B) + 2) * (g * g)) * hY

private theorem w753868 (p : ℕ) (g w579066 w247127 E : B)
    (hw1 : w120220 w247127 = -(w579066 ^ (p - 1) * g)) :
    ∀ j, w267699 w120220 g (w247127 * E) j - w247127 * w267699 w120220 g E j ∈
      Ideal.span {w579066 ^ (p - j)}
  | 0 => by simp [w267699]
  | 1 => by
    rw [w267699, w267699, w668365, hw1, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
  | j + 2 => by
    have ih := w753868 p g w579066 w247127 E hw1 (j + 1)
    have hD := w520386 w120220 _ ih
    rw [Nat.sub_sub] at hD
    have hle : Ideal.span {w579066 ^ (p - (j + 1))} ≤ Ideal.span {w579066 ^ (p - (j + 2))} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow w579066 (by omega))
    have hw : w120220 w247127 ∈ Ideal.span {w579066 ^ (p - (j + 2))} := by
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow w579066 (by omega))))
    have heq : w267699 w120220 g (w247127 * E) (j + 2) - w247127 * w267699 w120220 g E (j + 2) =
        g * w120220 (w267699 w120220 g (w247127 * E) (j + 1) - w247127 * w267699 w120220 g E (j + 1)) +
          g * w267699 w120220 g E (j + 1) * w120220 w247127 - ((2 * j + 1 : ℕ) : B) * w120220 g *
          (w267699 w120220 g (w247127 * E) (j + 1) - w247127 * w267699 w120220 g E (j + 1)) := by
      rw [w305498, w305498, map_sub, w668365 w120220 w247127]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
      (Ideal.mul_mem_left _ _ hw)) (Ideal.mul_mem_left _ _ (hle ih))

private theorem w275736 (p : ℕ) [CharP K p] (g w579066 E : B) (hw0 : w120220 w579066 = g) :
    ∀ n, n + 2 ≤ p → g ^ (2 * p) * (w579066 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        (-w579066) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
          w267699 w120220 g (w579066 * E) j =
      (-w579066) ^ (n + 1) * w579066 * algebraMap K B (((n + 1).factorial : K)⁻¹) *
        g ^ (2 * p + 1 - 2 * (n + 1)) * w267699 w120220 g E (n + 1)
  | 0, hn => by
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    rw [show Finset.Ico 1 (0 + 2) = {1} from rfl, Finset.sum_singleton,
      w760262 w120220 g w579066 E hw0, hg]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one]
    ring
  | n + 1, hn => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      w275736 p g w579066 E hw0 n (by omega), w196000 w120220 g w579066 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul, Nat.factorial_succ (n + 1),
        Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * g ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hg, ← ha]
    ring

theorem w182243 (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g w579066 E : B)
    (hw0 : w120220 w579066 = g) :
    w514587 p w120220 g w579066 (w579066 * E) ∈ Ideal.span {w579066 ^ p} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [w514587, w275736 w120220 (q + 2) g w579066 E hw0 q le_rfl, neg_pow]
  exact Ideal.mem_span_singleton.mpr ⟨(-1) ^ (q + 1) * algebraMap K B (((q + 1).factorial : K)⁻¹) *
    g ^ (2 * (q + 2) + 1 - 2 * (q + 1)) * w267699 w120220 g E (q + 1), by ring⟩

theorem w613378 (p : ℕ) (g w579066 w247127 E : B) (hw1 : w120220 w247127 = -(w579066 ^ (p - 1) * g)) :
    w514587 p w120220 g w579066 (w247127 * E) ∈ Ideal.span {w579066 ^ p, w247127} := by
  have h1 : w247127 ∈ Ideal.span ({w579066 ^ p, w247127} : Set B) := Ideal.subset_span (by simp)
  have h0 : w579066 ^ p ∈ Ideal.span ({w579066 ^ p, w247127} : Set B) := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.sum_mem _ fun j hj => ?_)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (w753868 w120220 p g w579066 w247127 E hw1 j)
  rw [eq_add_of_sub_eq' hz.symm, mul_add]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1)) ?_
  have w462571 : w579066 ^ p = w579066 ^ j * w579066 ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).2.le]
  convert Ideal.mul_mem_left _ ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * j) * z) h0 using 1
  rw [w462571, neg_pow]
  ring

end w403962.w897473
