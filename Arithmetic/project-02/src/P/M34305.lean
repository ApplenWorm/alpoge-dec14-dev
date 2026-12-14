import P.M99901

noncomputable section
namespace w439130.v240138.w926867
open w563048.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L] {m : ℕ}

omit [IsAlgClosed K] [CharZero K] [w523590 K L] in
theorem w033602 (c : w289150 K L m) (d : Derivation K L L) (H : K[X][Y]) :
    ∃ α ∈ c.ring ⊤, d (c.val H) = α * d c.φ + c.val (derivative H) * d c.z := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨α, hα, e⟩ := hp
    obtain ⟨β, hβ, e'⟩ := hq
    refine ⟨α + β, add_mem hα hβ, ?_⟩
    simp only [w289150.val, map_add] at e e' ⊢
    rw [e, e']
    ring
  | monomial n a =>
    have w573381 : ∀ (k : ℕ) (b : K[X]), c.val (monomial k b) = aeval c.φ b * c.z ^ k := fun k b => by
      simp [v994837]
    refine ⟨aeval c.φ (derivative a) * c.z ^ n, mul_mem (w880652 (by simp) fun _ => trivial)
      (pow_mem (w551681 (by simp)) _), ?_⟩
    rw [derivative_monomial, w573381, w573381, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

omit [IsAlgClosed K] [CharZero K] [w523590 K L] in
theorem w979136 (c : w289150 K L m) (d : Derivation K L L) (hφ : d c.φ ≠ 0) (hG : c.val c.G = 0)
    (w736210 : c.val (derivative c.G) ≠ 0) (w137131 : (c.val (derivative c.G))⁻¹ ∈ c.ring ⊤) :
    ∀ y ∈ c.ring ⊤, d y / d c.φ ∈ c.ring ⊤ := by
  have hz : d c.z / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := w033602 c d c.G
    rw [hG, map_zero] at e
    have : d c.z / d c.φ = -(α * (c.val (derivative c.G))⁻¹) := by
      field_simp
      linear_combination -e
    rw [this]
    exact neg_mem (mul_mem hα w137131)
  have w573381 : d (c.val c.h) / d c.φ ∈ c.ring ⊤ := by
    obtain ⟨α, hα, e⟩ := w033602 c d c.h
    rw [e, add_div, mul_div_cancel_right₀ _ hφ, mul_div_assoc]
    exact add_mem hα (mul_mem (w510790 c fun _ _ => trivial) hz)
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, -, rfl⟩ | rfl | rfl | rfl
    · rw [Derivation.map_algebraMap, zero_div]
      exact zero_mem _
    · rw [div_self hφ]
      exact one_mem _
    · exact hz
    · rw [Derivation.leibniz_inv, smul_eq_mul, mul_div_assoc]
      exact mul_mem (neg_mem (pow_mem (w551681 (by simp)) _)) w573381
  | zero => rw [map_zero, zero_div]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero, zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, neg_div]; exact neg_mem hx
  | mul x y w382937 my hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc]
    exact add_mem (mul_mem w382937 hy) (mul_mem my hx)

theorem w648498 (h : w044286) {f : L} (hf : Transcendental K f) (P : v921748 K L) (hP : P.1 f ≤ 1) :
    ∃ w ∈ w163803 (⊤ : Subring K) f, P.v121985 w = 1 := by
  classical
  have w085608 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨R, hR⟩ := w141057 (k := K) (t := f⁻¹) (fun e => hf (IsAlgebraic.inv_iff.1 e)) 0
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 w085608))] at hR
  have w713276 : ∀ Q : v921748 K L, Q.1 f ≤ 1 → Q ≠ R := fun Q hQ e => hR.not_ge (e ▸ hQ)
  let D : ℤ → w385141 K L := fun n => Finsupp.single R (2 * (w236986 K L : ℤ) + 2) + Finsupp.single P (-n)
  have w795580 : ∀ n, (D n).degree = 2 * (w236986 K L : ℤ) + 2 - n := fun n => by
    simp only [D, map_add, Finsupp.degree_single]
    ring
  have hP' : ∀ n, D n P = -n := fun n => by simp [D, (w713276 P hP).symm]
  have hQ' : ∀ n Q, Q ≠ P → D n Q = D 1 Q := fun n Q hQ => by simp [D, Finsupp.single_apply, hQ.symm]
  have w307765 : ∀ Q, Q ≠ R → D 1 Q ≤ 0 := fun Q hQ => by
    simp only [D, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hQ.symm]
    split_ifs <;> simp
  have h1 := (h.w515110 K L).1 (D 1) (by rw [w795580]; omega)
  have h2 := (h.w515110 K L).1 (D 2) (by rw [w795580]; omega)
  rw [w795580] at h1 h2
  have hle : w169090 (D 2) ≤ w169090 (D 1) := w916034 fun Q => by
    by_cases e : Q = P
    · rw [e, hP', hP']; norm_num
    · rw [hQ' 2 Q e]
  have hlt : w169090 (D 2) < w169090 (D 1) := lt_of_le_of_ne hle fun e => by
    have : v750528 (D 2) = v750528 (D 1) := by rw [v750528, v750528, e]
    omega
  obtain ⟨w, hw, hw'⟩ := SetLike.exists_of_lt hlt
  have w579066 : w ≠ 0 := fun e => hw' (e ▸ zero_mem _)
  rw [w904456 w579066] at hw hw'
  refine ⟨w, ((h.closure K L ⊤ (fun _ => trivial) f hf).2.2.2.1 w).2 fun Q hQ => ?_, ?_⟩
  · have := hw Q
    have := w307765 Q (w713276 Q hQ)
    exact (Q.w866371 w).1 (by omega)
  · have a := hw P
    rw [hP'] at a
    by_contra c
    refine hw' fun Q => ?_
    by_cases e : Q = P
    · rw [e, hP']; omega
    · rw [hQ' 2 Q e]; exact hw Q

end w439130.v240138.w926867
