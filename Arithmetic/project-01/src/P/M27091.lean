import P.M51755
import P.M75857

namespace w595962

open w242173.K w242173.K.w561525 Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def w263432 (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) : V (Fin g) →ₗ[ℝ] V (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

theorem w508178 (a : V (Fin g)) :
    Sum.elim (w263432 Φ a).1 (w263432 Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

theorem w410090 (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ l', w263432 Φ (w502884 l) = w502884 l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)), ?_⟩
  ext i
  · exact (congrFun (w508178 Φ _) (.inl i)).trans (by simp [w502884, mulVec, dotProduct])
  · exact (congrFun (w508178 Φ _) (.inr i)).trans (by simp [w502884, mulVec, dotProduct])

theorem w316831 {A : Matrix (Fin h) (Fin g) ℂ} (e : A * w382696 Ω = w382696 W * Φ.map ((↑) : ℤ → ℂ))
    (a : V (Fin g)) : w443008 W (w263432 Φ a) = A *ᵥ w443008 Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
      w443008 X a = w382696 X *ᵥ w040329 (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, w508178, ← mulVec_mulVec]
  congr 1
  ext i
  simp [w040329, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem w895763 (a b : V (Fin g)) :
    sym a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [sym, neg_mulVec, sub_eq_neg_add]

theorem w886941 {r : ℕ} {Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : V (Fin g)) :
    ∑ i, sym (w263432 (Φ i) a) (w263432 (Φ i) b) = k ^ 2 * sym a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) := e'
  rw [w895763, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w895763, w508178, w508178, m, m, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem w725534.w137852 (s : w725534 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0) (w976298 : w421579 Ω) (hW : w421579 W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : w529675 (Fin g) (2 * k) → ℂ) (s : _ → Fin r → w529675 (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * w071700 M Ω b = ∑ d, u d * ∏ i, w071700 (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (w971493 hW even_two two_ne_zero 0)
  rw [w791820 hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • w263432 (Φ i)
  have form (a b) : ∑ i, 1 * sym (T i a) (T i b) = 1 * sym a b := by
    simp only [T, LinearMap.smul_apply, w370283, w542873, ← Finset.mul_sum, w886941 hΦ]
    field_simp
  have w499379 := w750543.v227210 w976298 (fun _ => hW) (fun _ => hW.w499379.v159054 hW (v749107 β)) T (fun i => ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by rw [LinearMap.smul_apply, w371225, w316831 _ (hA i), smul_mulVec]; rfl) form
  choose c hc using w451127 (m := 2 * k) w976298 (even_two_mul k) w499379 fun l => funext fun x => by
    obtain ⟨w, hw⟩ := w827110 β
    have shift (i) : v159054 1 (v749107 β) (w385834 W) (T i (x + ((2 * k : ℕ) : ℝ) • w502884 l)) =
        ex (-(1 * sym (T i (((2 * k : ℕ) : ℝ) • w502884 l)) (T i x) : ℝ)) * v159054 1 (v749107 β) (w385834 W) (T i x) := by
      obtain ⟨l', e⟩ := w410090 (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • w502884 l) = w502884 ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, w586524]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, w296844 hW, ← w158689, ← w958366, ← w958366, ← w370283,
        show (2 : ℝ) • v749107 β = w502884 w from hw, w319795, one_mul]
      congr 1
      refine w001669 (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [v159054, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib, ← w087220, ← mul_assoc, ← w958366,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel, w287139, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (w502575 (m := 2 * k) (F := fun a => ∏ i, v159054 1 (v749107 β) (w385834 W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero, smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : w529675 (Fin g) (2 * k)) (i) : ∃ (u : ℂ) (s : w529675 (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      v159054 1 (v749107 β) (w385834 W) (T i (v749107 b - v749107 e + w502884 (up d))) = u * w071700 (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ := w410090 (Φ i) ((2 * k : ℤ) • up b + (-M : ℤ) • up e + (2 * M * k : ℤ) • up d)
    convert w489998 hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by ring⟩ l β
    rw [v422919, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, w240570, w240570, w586524, w586524, w586524,
      w971033, w971033]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : IsRat (v749107 b - v749107 e) := by simpa [sub_eq_add_neg] using w080968 (w221882 b) (w949402 (w221882 e) (-1))
  refine ⟨_, s, fun d => (w621923 (w221882 e) rat (-1)).mul
    ((w621923 (w221882 e) (w103710 (up d)) (-2)).mul ((w784501 ((up d).1 ⬝ᵥ (up d).2 : ℤ)).mul
      ((w621923 (w103710 (up d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ => hu d i)))), ?_⟩
  have q := congrFun (hc e) (v749107 b - v749107 e)
  simp only [P, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v159054.eq_1 1 (w502884 _), v159054.eq_1 1 (v749107 e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (ex _), ← w958366, neg_mul, neg_add_cancel, w287139, one_mul, w071700]

end w595962
