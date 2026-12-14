import P.M61093
import P.M06486

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

private theorem w749066 {K : Type} [Field K] (P : w387038 K) (s : K) :
    (w295700 P).eval s = MvPolynomial.eval ![1, s] P := by
  have key : (Polynomial.evalRingHom s).comp w295700 = MvPolynomial.eval ![1, s] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [w295700]
    · intro i
      fin_cases i <;> simp [w295700]
  exact RingHom.congr_fun key P

private theorem w363425 {K : Type} [Field K] (g : Fin 2 → w387038 K) (v : Fin 2 → K) (P : w387038 K) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
        MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem w188668 {D : ℕ} {Δ Φ : w387038 F} (hΔ : Δ.IsHomogeneous D) (w647932 : Δ ≠ 0)
    (hz : ∀ x z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Δ) = 0 →
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Φ) ≠ 0)
    {h : w387038 F} (h1 : h ∣ Δ) (h2 : h ∣ Φ) : h.totalDegree = 0 := by
  by_contra w795580
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2)
      (algebraMap F (AlgebraicClosure F))) :=
    MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  set Δ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Δ with w870431
  set Φ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Φ with w763155
  set h' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h with hh'
  have w814731 : Δ' ≠ 0 := fun h0 => w647932 (hinj (by rw [← w870431, h0, map_zero]))
  have w288995 : Δ'.IsHomogeneous D := hΔ.map _
  have w107109 : w295700 Δ' ≠ 0 := fun h0 =>
    w814731 (w169036 w288995 (MvPolynomial.isHomogeneous_zero _ _ D) (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, (w295700 Δ').eval c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact w107109 (Polynomial.funext fun r => by simp [hc r])
  rw [w749066] at hc
  set g : Fin 2 → w387038 (AlgebraicClosure F) :=
    ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1] with hg
  have w266882 : ∀ P : w387038 (AlgebraicClosure F),
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 0]
        (MvPolynomial.aeval g P) = P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    congr 2
    funext i
    fin_cases i <;> simp [hg]
  have hgh : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have w934598 : (MvPolynomial.aeval g Δ').IsHomogeneous (1 * D) := w288995.aeval g hgh
  have w254759 : MvPolynomial.eval ![0, 1] (MvPolynomial.aeval g Δ') ≠ 0 := by
    have w107972 : (fun i => MvPolynomial.eval ![0, 1] (g i)) = ![1, c] := by
      funext i
      fin_cases i <;> simp [hg]
    rw [w363425, w107972]
    exact hc
  have hdvd : MvPolynomial.aeval g h' ∣ MvPolynomial.aeval g Δ' :=
    map_dvd _ (map_dvd (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) h1)
  have hpos : (MvPolynomial.aeval g h').totalDegree ≠ 0 := by
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have w428092 : h' = MvPolynomial.C ((MvPolynomial.aeval g h').coeff 0) := by
      rw [← w266882 h', h0]
      simp
    have hC : h = MvPolynomial.C (h.coeff 0) := hinj (by
      rw [← hh', w428092, MvPolynomial.map_C]
      congr 1
      simpa [hh', MvPolynomial.coeff_map] using
          (congrArg (fun p : w387038 (AlgebraicClosure F) => p.coeff 0) w428092).symm)
    exact w795580 (by rw [hC, MvPolynomial.totalDegree_C])
  have hle := w826164 w934598 w254759 hdvd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (w295700 (MvPolynomial.aeval g h')) (fun hd => by
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega)
  have w167635 : (fun i => MvPolynomial.eval ![1, t] (g i)) = ![t, 1 + c * t] := by
    funext i
    fin_cases i <;> simp [hg]
  have w579418 : MvPolynomial.eval ![t, 1 + c * t] h' = 0 := by
    rw [← w167635, ← w363425, ← w749066]
    exact ht
  have hnz : t ≠ 0 ∨ 1 + c * t ≠ 0 := by
    by_cases w846707 : t = 0
    · right
      simp [w846707]
    · exact Or.inl w846707
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine hz t (1 + c * t) hnz ?_ ?_
  · rw [w870431, hq, map_mul, map_mul, ← hh', w579418, zero_mul]
  · rw [w763155, hr, map_mul, map_mul, ← hh', w579418, zero_mul]

end w403962.w180618.w683542
