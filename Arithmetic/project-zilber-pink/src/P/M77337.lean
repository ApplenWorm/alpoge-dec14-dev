import P.M86064
import P.M34871
import P.M79759
import P.M15074

set_option autoImplicit false
noncomputable section
namespace w399838.w476069
open Matrix w581521 w581521.L w581521.w476069 w060607 MvPolynomial
open w692049 (w555103)
variable {n l R : ℕ} {H : w555103 n l} (σ : Std H) (s : Sc R H.L)
include σ
theorem w366028 : (σ.w370112 (Λ := ⊤)).toFinset.card ≤ n ^ n := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin n => Finset.univ.image H.wt) (fun ω b => ω (H.wt b))
    (fun ω u => by simpa using fun b => (σ.w026641 (σ.w370112.mem_toFinset.1 u)).1 _ ⟨b, rfl⟩) fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b).trans ?_
  simpa using Nat.pow_le_pow_left ((Finset.card_image_le (f := H.wt)).trans_eq (Finset.card_fin n)) n
include s
theorem w605760 {y : w295602 n ℂ} {t ρ} (h : v208099 H y t) (r : ∀ i, ‖y i‖ = ρ) (a) : ‖v409239 (H.wt a) t‖ ≤ R ^ 3 * ρ := by
  have γ := (w556393.w786757.w507285 σ).1.tow161820
  obtain ⟨g, g1, p, -, p2, w042049⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.w086024 g1
  have h1 := w257354 p2
  rw [w550753, w042049] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L ℂ y))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.w484050 g1).1 y) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (w405489 h1 i a a (by simp [w912200])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  obtain ⟨k, e⟩ := eigenvalue_mem_ball (A := ad H.L ℂ y) (μ := v409239 (H.wt a) t) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (by
    rw [charpoly_toLin', Polynomial.IsRoot, Polynomial.eval_eq_sum_range]; exact h2))
  have w575353 : 0 ≤ ρ := r a ▸ norm_nonneg _
  have nR : (n : ℝ) ≤ R := Nat.cast_le.2 s.1
  have w942729 : ∀ (f : Fin n → ℝ) (B : ℝ), 0 ≤ B → (∀ i, f i ≤ B) → ∑ i, f i ≤ R * B := fun f B b c =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => c i).trans (by simpa using mul_le_mul_of_nonneg_right nR b)
  refine (norm_le_of_mem_closedBall e).trans ((Finset.add_sum_erase _ (‖ad H.L ℂ y k ·‖) (Finset.mem_univ k)).le.trans
    ((w942729 _ (R * (ρ * R)) (by positivity) fun j => ?_).trans_eq (by ring)))
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans (w942729 _ _ (by positivity) fun i => ?_)
  rw [Matrix.smul_apply, norm_smul, r, map_apply, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.2 i k j) w575353
theorem w731260 (b : w524132 R) {Ψ : MvPolynomial (Option (Fin l)) (MvPolynomial (Fin n) ℤ)} (ex : ∀ y : w295602 n ℂ, ∃ t, v208099 H y t)
    (key : ∀ (y : w295602 n ℂ) t, v208099 H y t → MvPolynomial.map (eval₂Hom (Int.castRingHom ℂ) y) Ψ = w284578 (σ.w370112 (Λ := ⊤)).toFinset t) :
    ∀ Q ∈ Ψ.coeffs, Q.totalDegree ≤ w353565 R 3 ∧ ∀ m, |Q.coeff m| ≤ w353565 R 3 := fun Q u => by
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
  have h := w794091 b
  have c := ((w366028 σ).trans (w560715 b s).2.2.2.2.1).trans (w045266 h)
  have w := fun ω (u : ω ∈ (σ.w370112 (Λ := ⊤)).toFinset) k => (σ.w026641 (σ.w370112.mem_toFinset.1 u)).1 _ (σ.base.1 k)
  generalize (σ.w370112 (Λ := ⊤)).toFinset = S at *
  have w588463 : (99 : ℝ) ≤ R := by exact_mod_cast h
  have lR : (l : ℝ) ≤ R := Nat.cast_le.2 ((v289906 σ).trans s.1)
  obtain ⟨p, q⟩ := w609506 (Q := MvPolynomial.map (Int.castRingHom ℂ) (Ψ.coeff m)) (C := (R ^ 5) ^ S.card) (d := S.card) fun ρ r y e => by
    obtain ⟨t, f⟩ := ex y
    rw [eval_map, ← coe_eval₂Hom, ← coeff_map, key y t f, ← mul_pow]
    by_cases z : m ∈ (w284578 S t).support
    swap
    · rw [notMem_support_iff.1 z, norm_zero]; positivity
    refine le_trans (by simp) (w541076 zero_le_one (fun x a => ?_) z)
    rw [w284578, map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ω u => ?_
    rw [map_sub, map_sum, eval_X]
    refine (norm_sub_le _ _).trans ((add_le_add (a _).le ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (R ^ 3 * ρ) fun k _ => ?_))).trans ?_)
    · obtain ⟨i, v⟩ := w ω u k
      simpa [a, ← v] using w605760 σ s f e i
    have : (1 : ℝ) ≤ R ^ 3 * ρ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) r
    rw [Finset.card_fin, nsmul_eq_mul, show (R : ℝ) ^ 5 * ρ = R * R * (R ^ 3 * ρ) by ring]
    nlinarith [mul_le_mul_of_nonneg_right (show (l : ℝ) + 1 ≤ R * R by nlinarith) (zero_le_one.trans this)]
  rw [totalDegree, support_map_of_injective _ Int.cast_injective] at p
  rw [support_map_of_injective _ Int.cast_injective] at q
  refine ⟨p.trans (c.trans (w761155 (by omega) R)), fun k => (em (k ∈ (Ψ.coeff m).support)).elim (fun z => ?_) fun z => by simp [notMem_support_iff.1 z]⟩
  have := q k z
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at this
  exact le_trans (b := (((R ^ 5) ^ S.card : ℕ) : ℤ)) (by exact_mod_cast this) (Nat.cast_le.2 ((v049081 (((v049081 (a := R) (b := 5) le_self_add (by omega)).trans (w181628 1)).trans
    le_self_add) (c.trans le_self_add)).trans (w337659 2).le))
theorem w809580 (h : 99 ≤ R) : ∃ S : Finset (w427199 n ℚ), (∀ δ ∈ S, ∀ i j, w123946 (w353565 R 6) (δ i j)) ∧
    ∀ g, Lie.v298013 H.L g → ∃ δ ∈ S, ∃ k ∈ G H ⊤ ⊤, g = k * w933418.v083616 δ := by
  classical
  choose D δ a1 a2 a3 using den σ s s h
  have r : 2 ≤ w353565 R 2 := le_trans (by omega) (w180749 2 R)
  have k : ∀ {z}, w654880 R (R ^ 5) z → w123946 (w353565 R 2) (z : ℚ) := fun a =>
    w511838 (by rw [Int.abs_eq_natAbs]; exact Nat.cast_le.2 (le_trans a (w045266 h (k := 5)))) (one_le_two.trans r)
  refine ⟨Finset.univ.image fun r => of fun i j => (D r : ℚ)⁻¹ * δ r i j, fun _ u i j => ?_, fun g u => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 u
    exact w356371 4 2 ▸ w722621 (K.w891315.w128281 (k (a1 t))) (k (a2 t i j)) r
  obtain ⟨γ, γ', μ⟩ := w723330 σ s h le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', e⟩ := u.1.exists_right_inv
  obtain ⟨w, d, t, t', q, m⟩ := γ.w610807 γ' μ (L.w954675.v308409 u.2 e) (mul_eq_one_comm.1 e)
  choose r hr using d.1
  obtain ⟨c1, c2⟩ := a3 r ℂ t' (w808363 σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (w496265 σ d.2.2 q) γ' fun a => by
    rw [hr, w.symm_apply_apply])
  obtain ⟨x, x1, w838305⟩ := v011509.w086024 γ.tow161820 m
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ r), x, x1, ?_⟩
  rw [show w933418.v083616 (of fun i j => (D r : ℚ)⁻¹ * δ r i j) = t' from Matrix.ext fun i j => by
    simp [w933418.v083616, show (δ r i j : ℂ) = D r * t' i j from congrFun₂ c2 i j, c1], ← mul_one (x * t'), ← mul_eq_one_comm.1 e, ← mul_assoc,
    mul_assoc x, mul_eq_one_comm.1 w838305, one_mul]

end w399838.w476069
