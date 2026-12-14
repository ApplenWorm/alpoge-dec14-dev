module
public import P.M19380
public import P.M26299
public import P.M20771
public import P.M63948
public import P.M06849
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w331952
open MvPolynomial w439130.V.w618655 NumberField Height Module Matrix

theorem w104209 {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (z : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

theorem w867151 {K E ι : Type*} [Field K] [Field E] [Algebra K E] (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

theorem w352148 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (E₀ : Fin g → w935068 g M)
    (h : w652013 M τ E₀ ≠ 0) (t : ℂ) (ht : t ≠ 0) : ∃ Λ : Matrix (Fin g) (Fin g) ℂ, ∀ e,
      (fun j => w970752 {j} M τ 0 e) =
        (fun j => t * w652013 M τ (Function.update E₀ j e)) ᵥ* Λ := by
  classical
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => w970752 {j} M τ 0 (E₀ i) with hA
  have w557112 : A.det ≠ 0 := h
  refine ⟨(t * A.det)⁻¹ • A, fun e => ?_⟩
  set u : Fin g → ℂ := fun j => w970752 {j} M τ 0 e with hu
  have w908846 : ∀ j, w652013 M τ (Function.update E₀ j e) = (A.updateRow j u).det := by
    intro j
    unfold w652013
    congr 1
    ext a b
    by_cases hab : a = j
    · subst hab; simp [A, u]
    · simp [A, u, Function.update_of_ne hab, Matrix.updateRow_ne hab]
  have hc : (fun j => t * w652013 M τ (Function.update E₀ j e)) = t • Aᵀ.cramer u := by
    funext j
    rw [w908846, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
      Matrix.det_transpose]
  rw [hc, Matrix.vecMul_smul, Matrix.smul_vecMul, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer,
    Matrix.det_transpose, smul_smul, smul_smul]
  have : (t * A.det)⁻¹ * (t * A.det) = 1 := inv_mul_cancel₀ (mul_ne_zero ht w557112)
  rw [mul_assoc, this, one_smul]

theorem w559147 {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} {H : E → Fin g → F} {D : ℕ}
    {A A' : ℝ} (h : v939668 H D A') (hA : A ≤ A') : v939668 H D A :=
  fun Ψ hΨ hD => hA.trans (h Ψ hΨ hD)

theorem w888144 {𝒞 : Cone} {N N' : ℕ} (h : 𝒞.w016848 N) (hN : N ≤ N') : 𝒞.w016848 N' := by
  obtain ⟨w083519, q, w477261, hcard, w480907, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, w572590⟩ := h
  have hN' : ((N : ℤ)) ≤ N' := by exact_mod_cast hN
  exact ⟨w083519, q, w477261, hcard.trans hN, fun G hG => ⟨(w480907 G hG).1.trans hN, fun a => ((w480907 G hG).2 a).trans hN'⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hN, fun k => ⟨((hq y).2.2.2 k).1.trans hN,
      fun a => (((hq y).2.2.2 k).2 a).trans hN'⟩⟩, hθ.trans hN, hη.trans hN, hΦ.trans hN, hA.trans hN,
    fun y => (hwt y).trans hN, hk.trans hN, fun f => ⟨(hW f).1.trans hN, fun a => ((hW f).2 a).trans hN'⟩,
    fun α => ⟨(hΔ α).1.trans hN, fun a => ((hΔ α).2 a).trans hN'⟩,
    fun α i => ⟨(w572590 α i).1.trans hN, fun a => ((w572590 α i).2 a).trans hN'⟩⟩

theorem w726331 {G G' : ℕ → ℕ} (hG : Lift G G') (s n d : ℕ) (hd : 1 ≤ d) :
    G (s + n) ≤ G' (s + n + d) ∧ (s + 1) ^ s * d ≤ G' (s + n + d) ∧
      w593693 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) * d ≤ G' (s + n + d) := by
  set b := s + n + d
  have h := hG.1
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => h.up hx hij
  have hb : ∀ i, b ≤ G^[i] b := fun i => h.w016201 i b
  have h1 : ∀ i, 1 ≤ G^[i] b := fun i => (by omega : 1 ≤ b).trans (hb i)
  have h2 : ∀ i, 2 ≤ G^[i + 1] b := fun i => (by omega : 2 ≤ b + (i + 1)).trans (h.w877084 (i + 1) b)
  have hs : ∀ i, s ≤ G^[i] b := fun i => (by omega : s ≤ b).trans (hb i)
  have hs1 : ∀ i, s + 1 ≤ G^[i] b := fun i => (by omega : s + 1 ≤ b).trans (hb i)
  have hd' : ∀ i, d ≤ G^[i] b := fun i => (by omega : d ≤ b).trans (hb i)
  have w344415 : s + 2 ≤ G^[1] b := (by omega : s + 2 ≤ b + 1).trans (h.w877084 1 b)
  refine ⟨?_, ?_, ?_⟩
  · exact hG.le (i := 1) (by simpa using h.1 (by omega : s + n ≤ b)) (by norm_num)
  · exact hG.le (i := 2) (h.v904578 (h.v049081 (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num)
  · set X := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d
    have hsq : (s + 2) ^ 2 ≤ G^[2] b := h.v049081 w344415 (h2 0)
    have hX : X ≤ G^[5] b := h.v707039 (h.w089393 (h.v707039 (hs 2) hsq))
      (U (h.v904578 (h.v049081 (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num))
    have hX1 : X + 1 ≤ G^[6] b := h.v707039 hX (h1 5)
    have w982313 : (X + 1) ^ X ≤ G^[7] b := h.v049081 hX1 (U hX (by norm_num))
    have hX2 : X ^ 2 ≤ G^[6] b := h.v049081 hX (U (h2 3) (by norm_num))
    have hgen : w402117 X ≤ G^[9] b :=
      h.v707039 (h1 8) (h.v904578 (U hX2 (by norm_num)) w982313 |>.trans (h.w324033 (by norm_num) le_rfl))
    have w555566 : X ^ 3 ≤ G^[6] b := h.v049081 hX (U (h.v707039 (h1 2) (h2 1)) (by norm_num))
    have hprim : w318287 X ≤ G^[11] b :=
      h.v707039 (h1 10) (h.v904578 (U w555566 (by norm_num)) (U hgen (by norm_num)))
    have w813600 : X ^ 2 + 1 ≤ G^[7] b := h.v707039 hX2 (h1 6)
    have w477127 : X * (X ^ 2 + 1) ≤ G^[8] b := h.v904578 (U hX (by norm_num)) w813600
    have w660186 : 1 + w318287 X + X * (X ^ 2 + 1) ≤ G^[13] b :=
      h.v707039 (h.v707039 (h1 11) hprim) (U w477127 (by norm_num))
    have w057751 : 2 * X ^ 2 ≤ G^[7] b := h.v904578 (U (h2 0) (by norm_num)) hX2
    have hcd : w593693 X ≤ G^[14] b := h.v904578 (U w057751 (by norm_num)) w660186
    exact hG.le (i := 15) (h.v904578 hcd (hd' 14)) (by norm_num)

theorem w108204 {g s : ℕ} (h : g ≤ s) : w277345 g ≤ (s + 2) ^ 2 := by
  unfold w277345
  have h1 : g * (g + 1) / 2 ≤ g * (g + 1) := Nat.div_le_self _ _
  have h2 : g * (g + 1) ≤ s * (s + 1) := Nat.mul_le_mul h (by omega)
  nlinarith

theorem w387885 {σ τ A : Type*} [CommRing A] (x : τ → A) (F : σ → MvPolynomial τ ℤ)
    (P : MvPolynomial σ ℤ) : aeval x (aeval F P) = aeval (fun o => aeval x (F o)) P :=
  MvPolynomial.aeval_bind₁ x F P

theorem w491495 {M : ℕ} (hM : 0 < M) : w794249 M ^ (8 * M ^ 2) = 1 := by
  unfold w794249
  rw [← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (8 * M ^ 2)) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

end w439130.w611278.w960669.w331952
