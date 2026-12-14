import P.M31453

noncomputable section
namespace w439130.v240138.w491837
open w563048.V Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem w412649 (Q : v921748 K L) {f : L} (hf : 1 < Q.1 f) {p : K[X]} (hp : p ≠ 0) :
    Q.1 (aeval f p) = Q.1 f ^ p.natDegree := by
  have hc : ∀ a : K, a ≠ 0 → Q.1 (algebraMap K L a) = 1 := fun a ha => Q.2.2 a ha
  rw [aeval_eq_sum_range, Finset.sum_range_succ]
  have hlead : Q.1 (p.coeff p.natDegree • f ^ p.natDegree) = Q.1 f ^ p.natDegree := by
    rw [Algebra.smul_def, map_mul, map_pow, hc _ (by simpa using hp), one_mul]
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hlead]
  rw [hlead]
  by_cases h0 : p.natDegree = 0
  · simp [h0]
  refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))) fun i hi => ?_
  have hi' : i < p.natDegree := Finset.mem_range.1 hi
  rw [Algebra.smul_def, map_mul, map_pow]
  by_cases hci : p.coeff i = 0
  · simp only [hci, map_zero, zero_mul]; exact pow_pos (lt_trans zero_lt_one hf) _
  · rw [hc _ hci, one_mul]; exact pow_lt_pow_right₀ hf hi'

theorem w211969 {E E' : IntermediateField K L} (h : E = E') (y : L) :
    (Algebra.trace E L y : L) = (Algebra.trace E' L y : L) := by subst h; rfl

theorem w053564 (f : L) : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
  (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
  (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))

theorem v258131 {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) (P : X) : D P ≤ D.degree := by
  classical
  by_cases hP : P ∈ D.support
  · rw [Finsupp.degree]; exact Finset.single_le_sum (fun i _ => h i) hP
  · rw [Finsupp.notMem_support_iff.1 hP]; exact w563048.V.w094055.w073840 h

variable [IsAlgClosed K] [w523590 K L]

theorem w631495 {f : L} (hf : f ≠ 0) (Q : v921748 K L) : WithZero.exp ((w269440 K f)⁻ Q) = max 1 (Q.1 f) :=
  w788797 hf Q

theorem w784334 {f : L} (hf : f ≠ 0) {x : L} (hx : ∀ Q : v921748 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) :
    ∃ n : ℕ, x ∈ w169090 (n • (w269440 K f)⁻) := by
  by_cases x0 : x = 0
  · exact ⟨0, x0 ▸ Submodule.zero_mem _⟩
  refine ⟨((w269440 K x)⁻).degree.toNat, w459524.2 fun P => ?_⟩
  have w143865 : 0 ≤ (w269440 K f)⁻ := (w788797 hf).v479103
  have hx0 : 0 ≤ (w269440 K x)⁻ := (w788797 x0).v479103
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hP0 : 0 ≤ (w269440 K f)⁻ P := w143865 P
  rcases hP0.lt_or_eq with hP | hP
  · calc P.1 x ≤ max 1 (P.1 x) := le_max_right _ _
      _ = WithZero.exp ((w269440 K x)⁻ P) := (w631495 x0 P).symm
      _ ≤ WithZero.exp (((w269440 K x)⁻).degree.toNat * (w269440 K f)⁻ P) := by
        refine WithZero.exp_le_exp.2 ((v258131 hx0 P).trans ?_)
        have h1 := w563048.V.w094055.w073840 hx0
        have h2 : (1 : ℤ) ≤ (w269440 K f)⁻ P := hP
        have h3 := Int.self_le_toNat ((w269440 K x)⁻).degree
        have h4 : (((w269440 K x)⁻).degree.toNat : ℤ) * 1 ≤ ((w269440 K x)⁻).degree.toNat * (w269440 K f)⁻ P :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
  · rw [← hP, mul_zero]
    refine hx P ?_
    have := w631495 hf P
    rw [← hP, WithZero.exp_zero] at this
    exact (le_max_right _ _).trans this.ge

theorem w770613 {f : L} (hf : Transcendental K f)
    (w005232 : ∀ x, x ∈ w163803 (⊤ : Subring K) f⁻¹ ↔ ∀ Q : v921748 K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (w592256 : ∀ x ∈ w163803 (⊤ : Subring K) f⁻¹, ∃ q : K[X], w388255 f⁻¹ x q)
    {m : ℕ} {x : L} (hx : x ∈ w169090 (m • (w269440 K f)⁻)) {p : K[X]} (hp : w388255 f x p) : p.natDegree ≤ m := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have p0 : p ≠ 0 := by rintro rfl; simp at hlt
  have w085608 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨Q, hQ⟩ := (w563048.V.w094055.w628217.mk hf).v308409.w141057 0
  rw [map_zero, sub_zero] at hQ
  have hQf : 1 < Q.1 f := by rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 w085608)] at hQ
  set y := (f ^ m)⁻¹ * x with hy
  have hyc : y ∈ w163803 (⊤ : Subring K) f⁻¹ := by
    refine (w005232 y).2 fun Q' hQ' => ?_
    have h1 : 1 ≤ Q'.1 f := by
      rw [map_inv₀] at hQ'
      exact (inv_le_one₀ ((Valuation.pos_iff _).2 w085608)).1 hQ'
    have h2 : Q'.1 x ≤ Q'.1 f ^ m := by
      have := (w459524.1 hx) Q'
      rwa [Finsupp.smul_apply, WithZero.exp_nsmul, w631495 w085608, max_eq_right h1] at this
    rw [hy, map_mul, map_inv₀, map_pow]
    exact inv_mul_le_one_of_le₀ h2 zero_le'
  obtain ⟨q, hq⟩ := w592256 y hyc
  have e1 : (Algebra.trace K⟮f⟯ L y : L) = (f ^ m)⁻¹ * aeval f p := by
    have : y = ((AdjoinSimple.gen K f) ^ m)⁻¹ • x := by
      rw [hy, Algebra.smul_def]; simp
    rw [this, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp]
    simp
  rw [w388255, w211969 (w053564 f), e1] at hq
  have w573381 := congrArg Q.1 hq
  rw [map_mul, map_inv₀, map_pow, w412649 Q hQf p0] at w573381
  have hle : Q.1 (aeval f⁻¹ q) ≤ 1 := w563048.V.w094055.w383136 Q hQ.le q
  rw [← w573381] at hle
  have : Q.1 f ^ m < Q.1 f ^ p.natDegree := pow_lt_pow_right₀ hQf hlt
  rw [inv_mul_le_one₀ (pow_pos (lt_trans zero_lt_one hQf) _)] at hle
  exact absurd this (not_lt.2 hle)

end w439130.v240138.w491837
