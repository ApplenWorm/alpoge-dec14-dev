module

public import P.M83973
public import P.M08618
public import P.M05366
public import P.M83717

@[expose] public section

noncomputable section

namespace w920300.w403676.w605819

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w082563 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : ℕ) :
    Real.log (F.w937871 a c n) = ((2 * n + 1 - n / k : ℕ) : ℝ) * Real.log a +
      ∑ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
        Real.log |((F.node (F.v111767 c n) - F.node (F.v111767 c m) : ℤ) : ℝ)| -
      ((2 * F.w669257 : ℕ) : ℝ) * ∑ v, Real.log |((F.u a (F.v111767 c n) v : ℤ) : ℝ)| := by
  have hne1 : ∀ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
      |((F.node (F.v111767 c n) - F.node (F.v111767 c m) : ℤ) : ℝ)| ≠ 0 := fun m hm => by
    have h := (Finset.mem_filter.1 hm).2
    have : F.node (F.v111767 c n) ≠ F.node (F.v111767 c m) := fun e => h (F.inj e).symm
    exact abs_ne_zero.2 (Int.cast_ne_zero.2 (sub_ne_zero.2 this))
  have hne2 : ∀ v, |((F.u a (F.v111767 c n) v : ℤ) : ℝ)| ≠ 0 := fun v =>
    abs_ne_zero.2 (Int.cast_ne_zero.2 (hu _ v))
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold w831772.w937871
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1))
      (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (hne2 v)),
    Real.log_mul (pow_ne_zero _ ha0) (Finset.prod_ne_zero_iff.2 hne1), Real.log_pow,
    Real.log_prod hne1, Real.log_prod (fun v _ => zpow_ne_zero _ (hne2 v))]
  simp only [Real.log_zpow, Finset.mul_sum]
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

theorem w850820 (d : v622112 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.w669257))) :
    ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) * Real.log a +
        F.E.w687699 (k * (2 * F.w669257) - n) * ∑ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ F.v111767 c n),
          Real.log |((F.node (F.v111767 c n) - F.node (F.v111767 c m) : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.v111767 c n) v : ℤ) : ℝ)| * F.w927159 v n ≤
      F.E.w687699 (k * (2 * F.w669257) - n) * Real.log (F.w937871 a c n) +
        A.v918804 (w781849 (F.v749107 a (F.v111767 c n)) (k * (2 * F.w669257) - n)) (F.E.w915440 (k * (2 * F.w669257) - n)) := by
  have he1 : 1 ≤ k * (2 * F.w669257) - (n : ℕ) := by have := n.2; omega
  have w441559 : k * (2 * F.w669257) - (n : ℕ) ≤ 2 * F.E.w492462 :=
    calc k * (2 * F.w669257) - (n : ℕ) ≤ k * (2 * F.w669257) := Nat.sub_le _ _
      _ = 2 * F.E.w492462 := by rw [w712040]; ring
  obtain ⟨cc, hc1, -, hc3⟩ := w110535 d F.E (w625573 F a (F.v111767 c n))
    (w481885 F ha hu (F.v111767 c n)) he1 w441559
  have hρ : (F.E.w629235 (k * (2 * F.w669257) - n)).v857391 = F.E.w687699 (k * (2 * F.w669257) - n) :=
    F.E.tov999155.w541162 _
  have hlu : ∀ v, 0 ≤ Real.log |((F.u a (F.v111767 c n) v : ℤ) : ℝ)| := fun v =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (hu _ v))
  have w144612 : ∀ v, ((2 * F.w669257 : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) - F.w927159 v n ≤ cc v := fun v => by
    have h := hc1 v
    rw [F.w282092 v, hρ] at h
    simp only [w831772.w927159]
    rw [hρ]
    push_cast
    linarith
  have hsum : ∑ v, Real.log |((F.u a (F.v111767 c n) v : ℤ) : ℝ)| *
      (((2 * F.w669257 : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) - F.w927159 v n) ≤
      A.v918804 (w781849 (F.v749107 a (F.v111767 c n)) (k * (2 * F.w669257) - n)) (F.E.w915440 (k * (2 * F.w669257) - n)) := by
    refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (w144612 v) (hlu v)) ?_
    simpa only [w555468] using hc3
  have hsplit : ∑ v, Real.log |((F.u a (F.v111767 c n) v : ℤ) : ℝ)| *
      (((2 * F.w669257 : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) - F.w927159 v n) =
      ((2 * F.w669257 : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) * ∑ v, Real.log |((F.u a (F.v111767 c n) v : ℤ) : ℝ)| -
        ∑ v, Real.log |((F.u a (F.v111767 c n) v : ℤ) : ℝ)| * F.w927159 v n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [w082563 F ha hu c n]
  rw [hsplit] at hsum
  linarith

def w578438 (a n : ℕ) (w : Fin k) : ℝ :=
  ((2 * n + 1 - n / k : ℕ) : ℝ) * F.E.w687699 (k * (2 * F.w669257) - n) * Real.log a +
    ((n : ℝ) / k - 1) * F.E.w687699 (k * (2 * F.w669257) - n) * F.w156585 w -
    ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
      1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.w927159 v n

theorem w811535 (d : v622112 A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.w669257))) :
    w578438 F a n (F.v111767 c n) ≤
      F.E.w687699 (k * (2 * F.w669257) - n) * Real.log (F.w937871 a c n) +
        A.v918804 (w781849 (F.v749107 a (F.v111767 c n)) (k * (2 * F.w669257) - n)) (F.E.w915440 (k * (2 * F.w669257) - n)) := by
  have w908846 := w850820 F d ha hu c n
  set w := F.v111767 c n with hw
  have w401770 : 0 ≤ F.E.w687699 (k * (2 * F.w669257) - n) := w043521 F (w481885 F ha hu w) _
  have hi : ((n : ℝ) / k - 1) * F.w156585 w ≤ ∑ m ∈ (Finset.range n).filter (fun m => F.v111767 c m ≠ w),
      Real.log |((F.node w - F.node (F.v111767 c m) : ℤ) : ℝ)| := by
    rw [w193262, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.erase w)
      (g := fun m => F.v111767 c m) (fun m hm => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hm).2, Finset.mem_univ _⟩)]
    refine Finset.sum_le_sum fun y hy => ?_
    have hyw : y ≠ w := Finset.ne_of_mem_erase hy
    have w713276 : F.node w ≠ F.node y := fun h => hyw (F.inj h).symm
    have hl : 0 ≤ Real.log |((F.node w - F.node y : ℤ) : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 w713276))
    rw [Finset.sum_congr rfl (g := fun _ => Real.log |((F.node w - F.node y : ℤ) : ℝ)|)
      (fun m hm => by rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Finset.range n).filter (fun m => F.v111767 c m ≠ w)).filter (fun m => F.v111767 c m = y)).card =
        ((Finset.range n).filter (fun m => F.v111767 c m = y)).card := by
      congr 1
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun e => hyw (h3.symm.trans e)⟩, h3⟩
    rw [hcard]
    exact mul_le_mul_of_nonneg_right (F.w374220 c n y) hl
  have hii : ∑ v, Real.log |((F.u a w v : ℤ) : ℝ)| * F.w927159 v n ≤
      ∑ v ∈ Finset.univ.erase w, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
        1 / |((F.node w - F.node v : ℤ) : ℝ)|) * F.w927159 v n := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : F.u a w w = 1 := by simp [w831772.u]
    rw [h1]
    simp only [Int.cast_one, abs_one, Real.log_one, zero_mul, zero_add]
    exact Finset.sum_le_sum fun v w573381 =>
      mul_le_mul_of_nonneg_right (F.w128152 ha (Finset.ne_of_mem_erase w573381).symm) (F.w263417 v n)
  have hi' := mul_le_mul_of_nonneg_left hi w401770
  unfold w578438
  linarith

end w920300.w403676.w605819
