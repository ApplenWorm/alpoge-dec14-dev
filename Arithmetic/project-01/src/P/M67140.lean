import P.M93021

namespace w595962

open w242173.K w242173.K.w561525 Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : w051455 g q m C Γ} {Y' : w051455 g q m' C' Γ}

private theorem w284267 {Ω : Matrix (Fin g) (Fin g) ℂ} (w976298 : w421579 Ω) (β : w529675 (Fin g) 2) (l) :
    v159054 1 (16 • w502884 l) (v159054 1 (v749107 β) (w385834 Ω)) = v159054 1 (v749107 β) (w385834 Ω) := by
  funext x
  obtain ⟨w, hw⟩ := w827110 β
  have e : 16 • w502884 l = w502884 ((16 : ℤ) • l) := by
    rw [w586524, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [v159054, e, w296844 w976298, ← w158689, ← w958366, ← w958366, ← mul_assoc, ← w958366, ← w370283,
    show (2 : ℝ) • v749107 β = w502884 w from hw, w319795]
  refine (congrArg (· * _) ((w001669 (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans w287139)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem w051455.w920197.w400535 {U W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.w920197 Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (w976298 : w421579 Ω) (linear : ∀ a, w443008 Ω (W a) = T *ᵥ w443008 Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = w502884 l) {j : ℕ}
    (form : ∀ a b, sym (U a) (U b) + sym (W a) (W b) = 4 ^ j * sym a b) :
    ∃ G, Y.w581457 Y' (4 ^ j) (Y.v076777 Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (w971493 w976298 even_two two_ne_zero 0)
  rw [w791820 w976298] at hβ
  replace hβ : v159054 1 (v749107 β) (w385834 Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have w628307 (a b) : sym (r • U a) (r • U b) + sym (r • W a) (r • W b) = sym a b := by
    simp only [w370283, w542873, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : V (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * v159054 1 (v749107 β) (w385834 Ω) (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.w175774.w559776 j (F := fun x => Y'.ψ i (r • U x) * v159054 1 (v749107 β) (w385834 Ω) (r • W x)) ?_ fun l hl => ?_
    · have w499379 := w750543.v227210 (k := 1) Y.cover.w499241 (W := ![Y'.cover.Ω, Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, v159054 1 (v749107 β) (w385834 Ω)]) (Fin.forall_fin_two.2 ⟨Y'.cover.w499241, w976298⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.w175774.isTheta i).1, w976298.w499379.v159054 w976298 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [w371225, linear', smul_mulVec],
          fun a => by simp [w371225, linear, smul_mulVec]⟩)
        fun a b => by simpa using w628307 a b
      simpa using w499379
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.w175774.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (w284267 w976298 β l') (r • W x)
      rw [← p, ← p', v159054, v159054.eq_1 1 (16 • U l), v159054.eq_1 1 (16 • w502884 l'), ← w628307, map_add, map_add, smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, w958366]
      ring
  choose Q hQ value using key
  have value' (a i) : eval (Y.w817967 a) (Q i) = v159054 1 (v749107 β) (w385834 Ω) (W (16 • a)) * Y'.w817967 (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U, mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.w882237 (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := w075864.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := w075864.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (v159054 1 (v749107 β) (w385834 Ω) (W (16 • b)) * c'), fun i => ?_⟩
    rw [show Y.w817967 a = fun i => c * Y.w817967 b i from funext hc, w119904 (hQ i),
      value', hc']
    ring

end w595962
