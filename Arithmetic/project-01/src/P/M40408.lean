import P.M49325
import P.M60285
import P.M06372

namespace w595962

open w242173.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open w242173.K.w561525 in
private theorem w284197 {N : ℕ} (h : w421579 Ω) (h' : w421579 Ω') (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : w071700 M Ω = κ • w071700 M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    v779970 N Ω (v422919 M l) = κ • v779970 N Ω' (v422919 M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : w242173.K.v821038 M W 0 = w071700 M W :=
    funext fun b => by simp [w242173.K.v821038, v159054, sym, w287139, w071700]
  have key := (h.v343910 h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, v749107 b = (M : ℝ)⁻¹ • w502884 u := ⟨(j : ℤ) • up b, by
    rw [w971033, w586524, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : v422919 M l + v749107 b = (M : ℝ)⁻¹ • w502884 (l + u) := by rw [v422919, hu, ← smul_add, ← w240570]
  rw [Pi.smul_apply, w791820 h, w791820 h', v159054, v159054, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem w163248 {N n : ℕ} (h : w421579 Ω) (hN : Even N) (M₀ : M ≠ 0) (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (w529675 (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (v779970 N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (v779970 N Ω (v422919 M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := w111656 g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem w111958 (h : w421579 Ω) {n : ℕ} {Q : MvPolynomial (w529675 (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (v779970 2 Ω a) Q = 0) (w : Fin g → ℂ) : eval (w619250 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := w717270 h a
  simpa [hc, w310208 hQ, c₀] using k ((2 : ℝ) • a)

theorem w990149 {L : Type} [Field L] [NumberField L] (z : w644027 g M L) (M₀ : M ≠ 0) (hM : w586307 g ∣ M)
    (h : w421579 Ω') {κ : ℂ} (k : w071700 M z.Ω = κ • w071700 M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ v610481 Ω' ↔ v ∈ v610481 z.Ω) ∧
      ∀ w, ∃ a : ℂ, w619250 2 z.Ω w = a • w619250 2 Ω' (T w) := by
  have w976298 := z.w499241
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * w748248 g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have w118672 := w284197 w976298 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have w568087 : κ ≠ 0 := fun q => w971493 w976298 even_two two_ne_zero _ (by rw [w118672 0, q, zero_smul])
  have w755921 (l) : ∃ a, (2 : ℝ) • a = v422919 M l ∧ ∃ c : ℂ, w619250 2 z.Ω (w443008 z.Ω a) = c • w619250 2 Ω' (w443008 Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := w717270 w976298 ((2 : ℝ)⁻¹ • v422919 M l)
    obtain ⟨c', -, hc'⟩ := w717270 h ((2 : ℝ)⁻¹ • v422919 M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by simp [q, v422919, w561525.w488219]⟩
    rw [mul_smul, mul_smul, ← hc', ← w118672, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ := w375055 w602587 w692273 w111656 g 2 M L z even_two
    (w157150 g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : w529675 (Fin g) 2) : MvPolynomial (w529675 (Fin g) 2) ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := w163248 (n := d - 1) w976298 even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := w755921 l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := w755921 0
  have w305471 := (w177399 w976298).w732709 (w177399 h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, w111958 w976298 (hom b) (hρ b hb).1, w111958 h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := v834990.w596874 w111656 h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o => o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (v422919 M l)
          rw [w118672, w310208 (hom b), mul_eq_zero_iff_left (pow_ne_zero _ w568087)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := w717270 w976298 a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, w310208 (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (w177399 w976298).w226178 (w177399 h)
    ((w177399 w976298).w933115 (w177399 h) w305471) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : w443008 W 0 = 0 := by
        funext i
        simp [w443008, w040329, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem w637239 {L : Type} [Field L] [NumberField L] (z : w644027 g M L) (M₀ : M ≠ 0) (hM : w586307 g ∣ M)
    (h : w421579 Ω') {κ : ℂ} (k : w071700 M z.Ω = κ • w071700 M Ω') : w489685 (v610481 z.Ω) (v610481 Ω') :=
  (w990149 z M₀ hM h k).imp fun _ hT => hT.1

end w595962
