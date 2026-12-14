module
public import P.M46543
public import P.M25666

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma w904964 {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma w384233 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, w904964, one_smul,
    Matrix.one_mulVec, Matrix.mulVec_zero] at this

private lemma w900039 {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P : W'.Point} (hP : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact absurd rfl hP
  | some h => simp [WeierstrassCurve.Affine.Point.xRep_some]

private lemma w955670 {K : Type} [Field K] {W' : WeierstrassCurve.Affine K}
    {P Q : W'.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  refine WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (funext fun i => ?_)
  fin_cases i
  · exact h
  · exact (w900039 hP).trans (w900039 hQ).symm

variable {F : Type} [Field F] [NumberField F]

private lemma w132826 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ w698702 v x ↔ v.valuation F x ≤ 1 := by
  unfold w698702
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma w116752 {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0)
    {v : HeightOneSpectrum (𝓞 F)} (w573381 : 0 < -w698702 v (w420111 W)) : W.c₄ ≠ 0 ∧ W.c₆ ≠ 0 := by
  constructor
  · intro h
    simp [w420111, h, w698702] at w573381
  · intro h
    have hj : w420111 W = ((1728 : ℕ) : F) := by
      have hrel := W.c_relation
      rw [h] at hrel
      rw [w420111, div_eq_iff hΔ]
      push_cast
      linear_combination -hrel
    have h0 := (w132826 (v := v) ((1728 : ℕ) : F)).2
      (by have h1 := v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F); exact_mod_cast h1)
    rw [hj] at w573381
    omega

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem w250037 (w445303 : w032589)
    (w149453 : w198060) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (P : w478571 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (w626395 : w698702 v (6 * p : F) = 0) (w573381 : 0 < -w698702 v (w420111 W)) {Ω : Type} [Field Ω]
    [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ))
    (κ : w012249 p →+* L) (l : ℝ) :
    ∃ Λ : ℝ, ∀ (x : Ω) (g h : SL(2, ℤ)), ν x = ((l : ℝ) : WithTop ℝ) →
      w087859 P.e ν κ x g Λ → w087859 P.e ν κ x h Λ →
      ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
        h.1.map ((↑) : ℤ → ZMod p) = ε • g.1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin 2 → ZMod p) → (Fin 2 → ZMod p) → L, ∀ a b, d a b =
      (w258430 0 p : L) * w267276 P.e 0 a -
        (w258430 0 p : L) * w267276 P.e 0 b := ⟨_, fun _ _ => rfl⟩
  refine ⟨p * l + 1 + ∑ w085426 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), |(w698702 w (d w085426.1 w085426.2) : ℝ)|,
    fun x g h hx w894435 w005041 => ?_⟩
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set H := h.1.map ((↑) : ℤ → ZMod p) with hH
  have w690464 : IsUnit G.det := by rw [hG, w904964]; exact isUnit_one
  have w075897 : ∀ a, G.mulVec (G⁻¹.mulVec (H.mulVec a)) = H.mulVec a := fun a => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ w690464, Matrix.one_mulVec]
  have w055743 : ∀ a, a ≠ 0 → G⁻¹.mulVec (H.mulVec a) ≠ 0 := fun a ha h0 =>
    w384233 h ha (by rw [← w075897 a, h0, Matrix.mulVec_zero])
  have w107972 : ∀ a, a ≠ 0 →
      w267276 P.e 0 a = w267276 P.e 0 (G⁻¹.mulVec (H.mulVec a)) := by
    intro a ha
    have w627908 : H.mulVec a ≠ 0 := w384233 h ha
    obtain ⟨β, w408032, hβ⟩ := w445303 0 p (H.mulVec a) w627908
    obtain ⟨D₁, w731726⟩ := w005041 0 a (fun n => ⟨β n, w408032 n⟩) ha hβ
    obtain ⟨D₂, w027689⟩ := w894435 0 (G⁻¹.mulVec (H.mulVec a)) (fun n => ⟨β n, w408032 n⟩) (w055743 a ha)
      (by rw [w075897 a]; exact hβ)
    have hle := le_trans (le_min (w731726 (max D₁ D₂) (le_max_left _ _))
      (w027689 (max D₁ D₂) (le_max_right _ _))) (ν.map_sub _ _)
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← map_sub, ← hd] at hle
    by_contra w713276
    have w579870 : d a (G⁻¹.mulVec (H.mulVec a)) ≠ 0 := by
      intro h0
      apply w713276
      have hm : (w258430 0 p : L) ≠ 0 :=
        Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) hp0))
      rw [hd] at h0
      exact mul_left_cancel₀ hm (sub_eq_zero.1 h0)
    rw [ν.map_mul, ν.map_pow, hν _ w579870, hx, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      WithTop.coe_le_coe, nsmul_eq_mul] at hle
    have hs := Finset.single_le_sum
      (f := fun w085426 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => |(w698702 w (d w085426.1 w085426.2) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, G⁻¹.mulVec (H.mulVec a)))
    have habs := le_abs_self (w698702 w (d a (G⁻¹.mulVec (H.mulVec a))) : ℝ)
    simp only at hs
    linarith
  obtain ⟨hc₄, w857313⟩ := w116752 hΔ w573381
  have w997474 : ∀ a, a ≠ 0 →
      G⁻¹.mulVec (H.mulVec a) = a ∨ G⁻¹.mulVec (H.mulVec a) = -a := by
    intro a ha
    have heq := w107972 a ha
    simp only [w267276] at heq
    have w701094 : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
    have hcc : algebraMap F L W.c₄ * algebraMap F L W.c₆ ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 hc₄) ((map_ne_zero _).2 w857313)
    have hx0 := add_right_cancel (mul_left_cancel₀ hcc ((div_left_inj' w701094).1 heq))
    have w713276 : ∀ c, c ≠ 0 → P.e c ≠ 0 := fun c hc h0 =>
      hc (P.w792893 (h0.trans (map_zero P.e).symm))
    rcases w955670 (w713276 a ha) (w713276 _ (w055743 a ha)) hx0 with h1 | h1
    · exact Or.inl (P.w792893 h1).symm
    · rw [← map_neg] at h1
      have h2 := P.w792893 h1
      exact Or.inr (neg_eq_iff_eq_neg.2 h2).symm
  have w167635 : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      H.mulVec a = U.mulVec (G.mulVec a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    rcases w997474 a ha with hb | hb
    · exact ⟨1, by simp, (w075897 a).symm.trans (by rw [hb, Matrix.one_mulVec])⟩
    · exact ⟨-1, by simp, (w075897 a).symm.trans
        (by rw [hb, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.one_mulVec])⟩
  obtain ⟨U, hU, w107961⟩ := w149453 p _ H G (by omega) (Finset.card_le_two.trans (by norm_num)) w167635
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [w107961, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton.1 hU] at w107961
    exact ⟨-1, Or.inr rfl, by rw [w107961, neg_one_mul, neg_one_smul]⟩

end w387988
