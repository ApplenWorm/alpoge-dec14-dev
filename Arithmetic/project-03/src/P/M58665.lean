module
public import P.M16056

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section Merge

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma w645148 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w318764 i j).trans hH, fun j => (w081617 j).trans hH, he⟩

private lemma w826856 (w259668 : w450958) {τ τ' L : Type} [CommRing L] {w : τ' → L} (e : τ → τ')
    {g g' : ℕ} {x : L} (h : w913216 g (w ∘ e) x) (hg : g ≤ g') : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w055743, he⟩ := h
  have hr := fun (P : MvPolynomial τ ℤ) (hP : v992012 g P) =>
    (w259668 τ' τ' g g' (MvPolynomial.rename e P) 0).1 hg ((w259668 τ τ' g g' P 0).2.2.2.2.2.2.2.2.2.1 hP e)
  refine ⟨MvPolynomial.rename e a, MvPolynomial.rename e b, hr a ha, hr b hb, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]

private lemma w324144 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w079567 (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w324144 _

end Merge

section Values

variable {L F : Type} [Field L] [Field F] (z : v294081 L F)

private lemma w557432 {x : L} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp [v294081.val, h]

private lemma w030443 {x : L} (h : z.val x ≠ 0) : x ∈ z.A := by
  by_contra hx
  exact h (by simp [v294081.val, hx])

private lemma w276910 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (z.A.mul_mem hx hy), ← map_mul]
  rfl

private lemma w850329 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (z.A.sub_mem hx hy), ← map_sub]
  rfl

private lemma w805464 {x y : L} (hx : z.val x ≠ 0) (hy : z.val y ≠ 0) : z.val (x * y) ≠ 0 := by
  rw [w276910 z (w030443 z hx) (w030443 z hy)]
  exact mul_ne_zero hx hy

private lemma w061524 {x : L} (hx : z.val x ≠ 0) (n : ℕ) : z.val (x ^ n) ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero, w557432 z z.A.one_mem]
    exact fun h => one_ne_zero ((map_one z.φ).symm.trans h)
  | succ n ih => rw [pow_succ]; exact w805464 z ih hx

private lemma w326690 (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x : L} (hx : z.val x ≠ 0) :
    z.val x⁻¹ ≠ 0 := by
  have hm := w030443 z hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ((w557432 z z.A.zero_mem).trans (map_zero z.φ))
  have h := w276910 z hm (hinv x hm hx)
  rw [mul_inv_cancel₀ hx0, w557432 z z.A.one_mem] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero ((map_one z.φ).symm.trans h)

private lemma w307357 (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x y : L} (hx : z.val x ≠ 0)
    (hy : z.val y ≠ 0) : z.val (x / y) ≠ 0 := by
  rw [div_eq_mul_inv]
  exact w805464 z hx (w326690 z hinv hy)

private lemma w722807 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L) (h : ∀ b c, A b c ∈ z.A) :
    z.val A.det = (Matrix.of fun b c => z.val (A b c)).det := by
  let N : Matrix ι ι z.A := fun b c => ⟨_, h b c⟩
  have hN : z.A.subtype.mapMatrix N = A := by ext b c; rfl
  have hmem : A.det ∈ z.A := by rw [← hN, ← RingHom.map_det]; exact (N.det).2
  rw [w557432 z hmem]
  have : (⟨A.det, hmem⟩ : z.A) = N.det := by
    apply Subtype.ext
    change A.det = z.A.subtype N.det
    rw [RingHom.map_det, hN]
  rw [this, RingHom.map_det]
  congr 1
  ext b c
  simp only [Matrix.of_apply, w557432 z (h b c)]
  rfl

end Values

section w806029

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {M : Type} [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M)

private def w144437 : Matrix 𝓑.v185394 𝓑.v185394 P.L := Matrix.of fun b c => v821038 P (.inr (j c)) b

private def w136368 (a : 𝓑.v185394) (i : M) : P.L := ∑ b, (w144437 P j).adjugate a b * v821038 P (.inr i) b

private def w144367 (a : 𝓑.v185394) (i : M) : P.L :=
  ∑ b, (w144437 P j).adjugate a b * P.x (.inr i) (𝓑.D (𝓑.s b))

private def v996365 (δ : Derivation F P.L P.L) : Subring P.L where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := δ.map_zero
  neg_mem' {a} ha := by simp_all

private lemma w734094 (a : 𝓑.v185394) (i : M) :
    w495069 P j a i = (w144437 P j).det⁻¹ * w136368 P j a i := by
  simp only [w495069, w006719, w136368, w144437, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma w709614 {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.v185394) :
    P.pd (.inr i) ((w144437 P j).adjugate a b) = 0 ∧ P.pd (.inr i) (w144437 P j).det = 0 := by
  let S := v996365 P (P.pd (.inr i))
  have hmem : ∀ b c, w144437 P j b c ∈ S := fun b c => by
    change P.pd (.inr i) (P.x (.inr (j c)) (𝓑.s b)) = 0
    rw [P.w981607]
    have : (Sum.inr i : 𝓑.v185394 ⊕ M) ≠ .inr (j c) := fun h => hi ⟨c, (Sum.inr_injective h).symm⟩
    simp [this]
  let N : Matrix 𝓑.v185394 𝓑.v185394 S := fun b c => ⟨_, hmem b c⟩
  have hN : S.subtype.mapMatrix N = w144437 P j := by ext b c; rfl
  constructor
  · have h := congrFun (congrFun (RingHom.map_adjugate S.subtype N) a) b
    rw [hN] at h
    rw [← h]
    exact (N.adjugate a b).2
  · rw [← hN, ← RingHom.map_det]
    exact (N.det).2

private lemma w012856 {i : M} (hi : i ∉ Set.range j) (a : 𝓑.v185394) :
    P.pd (.inr i) (w136368 P j a i) = w144367 P j a i := by
  simp [w136368, w144367, map_sum, Derivation.leibniz, (w709614 P j hi a _).1, v821038, P.w981607]

private lemma w045920 {i o : M} (hi : i ∉ Set.range j) (w152338 : i ≠ o) (a : 𝓑.v185394) :
    P.pd (.inr i) (w136368 P j a o) = 0 := by
  have : (Sum.inr i : 𝓑.v185394 ⊕ M) ≠ .inr o := fun h => w152338 (Sum.inr_injective h)
  simp [w136368, map_sum, Derivation.leibniz, (w709614 P j hi a _).1, v821038, P.w981607, this]

private lemma w427319 {o : M} {a₀ a : 𝓑.v185394} {i : M} (hd : (w144437 P j).det ≠ 0)
    (h₁ : w136368 P j a o ≠ 0) (h₂ : w136368 P j a₀ i ≠ 0) (h₃ : w136368 P j a₀ o ≠ 0) :
    v455516 P j o a₀ a i = w136368 P j a i * w136368 P j a₀ o / (w136368 P j a o * w136368 P j a₀ i) := by
  simp only [v455516, w734094]
  field_simp

private lemma w854328 {o i : M} {a₀ a₁ : 𝓑.v185394} (hi : i ∉ Set.range j) (w152338 : i ≠ o)
    (hd : (w144437 P j).det ≠ 0) (h₁ : w136368 P j a₁ o ≠ 0) (h₂ : w136368 P j a₀ i ≠ 0)
    (h₃ : w136368 P j a₀ o ≠ 0) :
    v739766 P j o a₀ a₁ i = (w144437 P j).det * w136368 P j a₀ o *
      (w144367 P j a₁ i * w136368 P j a₀ i - w136368 P j a₁ i * w144367 P j a₀ i) /
        (w136368 P j a₁ o * w136368 P j a₀ i ^ 3) := by
  rw [v739766, w427319 P j hd h₁ h₂ h₃, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz,
    w012856 P j hi, w012856 P j hi, w045920 P j hi w152338, w045920 P j hi w152338, w734094]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma w816211 {o i i' : M} {a₀ a₁ : 𝓑.v185394} (hd : (w144437 P j).det ≠ 0)
    (h₁ : w136368 P j a₁ o ≠ 0) (h₂ : w136368 P j a₀ i ≠ 0) (h₂' : w136368 P j a₀ i' ≠ 0)
    (h₃ : w136368 P j a₀ o ≠ 0) :
    v455516 P j o a₀ a₁ i - v455516 P j o a₀ a₁ i' = w136368 P j a₀ o *
      (w136368 P j a₁ i * w136368 P j a₀ i' - w136368 P j a₁ i' * w136368 P j a₀ i) /
        (w136368 P j a₁ o * w136368 P j a₀ i * w136368 P j a₀ i') := by
  rw [w427319 P j hd h₁ h₂ h₃, w427319 P j hd h₁ h₂' h₃]
  field_simp

end w806029

section w991617

variable (w259668 : w450958) {σ : Type}
include w259668

private lemma w006661 {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : v992012 g p) : v992012 g' p :=
  (w259668 σ σ g g' p 0).1 h hp

private lemma w810422 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) := (w259668 σ σ g g 0 0).2.1

private lemma w889041 (i : σ) : v992012 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := (w259668 σ σ 0 0 0 0).2.2.1 i

private lemma w136660 : v992012 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (w259668 σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

private lemma w083196 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : v992012 g p) (hq : v992012 g q) :
    v992012 (g + 1) (p - q) := by
  rw [sub_eq_add_neg]
  exact (w259668 σ σ g g p (-q)).2.2.2.2.2.1 hp ((w259668 σ σ g g q 0).2.2.2.2.1 hq)

private lemma w267958 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : v992012 g p) (hq : v992012 g' q) :
    v992012 (g + g') (p * q) := (w259668 σ σ g g' p q).2.2.2.2.2.2.1 hp hq

private lemma w876668 {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) := ((w259668 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private lemma w468659 {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ} (A : Matrix ι ι (MvPolynomial σ ℤ))
    (h : ∀ b c, v992012 g (A b c)) : v992012 (Fintype.card ι * (g + Fintype.card ι)) A.det :=
  (w259668 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 A h

end w991617

section w238929

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {M : Type} [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M)

private def v220501 (p : M × (𝓑.v185394 ⊕ 𝓑.v185394)) : P.L :=
  P.x (.inr p.1) (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) p.2)

private def w748674 : Matrix 𝓑.v185394 𝓑.v185394 (MvPolynomial (M × (𝓑.v185394 ⊕ 𝓑.v185394)) ℤ) :=
  Matrix.of fun b c => MvPolynomial.X (j c, .inl b)

private def w522845 (a : 𝓑.v185394) (i : M) : MvPolynomial (M × (𝓑.v185394 ⊕ 𝓑.v185394)) ℤ :=
  ∑ b, (w748674 j).adjugate a b * MvPolynomial.X (i, .inl b)

private def w031968 (a : 𝓑.v185394) (i : M) : MvPolynomial (M × (𝓑.v185394 ⊕ 𝓑.v185394)) ℤ :=
  ∑ b, (w748674 j).adjugate a b * MvPolynomial.X (i, .inr b)

private lemma w435879 : (MvPolynomial.aeval (v220501 P)).mapMatrix (w748674 j) = w144437 P j := by
  ext b c
  simp [w748674, w144437, v220501, v821038]

private lemma w760376 : MvPolynomial.aeval (v220501 P) (w748674 j).det = (w144437 P j).det := by
  rw [AlgHom.map_det, w435879]

private lemma w572843 (a b : 𝓑.v185394) :
    MvPolynomial.aeval (v220501 P) ((w748674 j).adjugate a b) = (w144437 P j).adjugate a b := by
  rw [← w435879 P j, ← AlgHom.map_adjugate]
  rfl

private lemma w463812 (a : 𝓑.v185394) (i : M) :
    MvPolynomial.aeval (v220501 P) (w522845 j a i) = w136368 P j a i := by
  simp [w522845, w136368, w572843, v220501, v821038]

private lemma w820716 (a : 𝓑.v185394) (i : M) :
    MvPolynomial.aeval (v220501 P) (w031968 j a i) = w144367 P j a i := by
  simp [w031968, w144367, w572843, v220501]

omit [DecidableEq M] in
private lemma w620143 (w259668 : w450958) (a b : 𝓑.v185394) :
    v992012 (Fintype.card 𝓑.v185394 * (1 + Fintype.card 𝓑.v185394)) ((w748674 (M := M) j).adjugate a b) := by
  rw [Matrix.adjugate_apply]
  apply w468659 w259668
  intro r s
  by_cases hr : r = b
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hs : s = a
    · subst hs; simpa using w136660 w259668
    · simpa [Pi.single_apply, hs] using w810422 w259668 1
  · rw [Matrix.updateRow_ne hr]
    exact w889041 w259668 _

omit [DecidableEq M] in
private lemma w406611 (w259668 : w450958) (a : 𝓑.v185394) (i : M) :
    v992012 (Fintype.card 𝓑.v185394 * (1 + Fintype.card 𝓑.v185394) + 1 + Fintype.card 𝓑.v185394) (w522845 j a i) ∧
    v992012 (Fintype.card 𝓑.v185394 * (1 + Fintype.card 𝓑.v185394) + 1 + Fintype.card 𝓑.v185394)
      (w031968 j a i) := by
  constructor
  · simpa [w522845] using w876668 w259668 Finset.univ _ fun b _ => w267958 w259668 (w620143 j w259668 a b) (w889041 w259668 _)
  · simpa [w031968] using w876668 w259668 Finset.univ _ fun b _ => w267958 w259668 (w620143 j w259668 a b) (w889041 w259668 _)

end w238929

section w710782

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma w244435 {t y : K} {g m : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ g) : v208099 F t y g H (t ^ m) := by
  have w254759 : ∀ x : F, (x = 0 ∨ x = 1) → ht x ≤ H := by
    rintro x (rfl | rfl) <;> simp [w351061.ht, hH]
  refine ⟨Polynomial.C (Polynomial.X ^ m), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    fun j => ?_, by rw [map_one, one_mul, Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs <;> simp [hm]
  · apply w254759
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
    · simp
  · apply w254759
    rw [Polynomial.coeff_one]
    split_ifs <;> simp

private lemma w408944 (w482950 : w648276) {G : ℕ → ℕ} (hG : w767388 G) (w333706 : w592678 G) {𝓑 : v354052 F K}
    {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ H : ℝ} (hS : v686540 𝓑 P₀ y g H₀) (hH : H₀ ≤ H) (b : 𝓑.v185394) :
    v208099 F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.s b) ∧
      v208099 F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.D (𝓑.s b)) := by
  obtain ⟨hlt, -, -, hmono, w382736, -⟩ := w482950 G hG
  have w004413 : 0 ≤ H₀ := (w079567 P₀).trans hS.height_le
  have hm : (b.2 : ℕ) ≤ g := by have := b.2.2; have := hS.w119525 b.1; omega
  have hs : v208099 F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s b) :=
    ((w333706 F K P₀ 𝓑.t y 𝓑.D g H₀ hS.model 𝓑.w308399 hS.degree hS.height_le).2 _ _ (w244435 w004413 hm)
      (hS.basis b.1).2).1 _ (Or.inr (Or.inl rfl))
  have w048693 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have w795580 : w027929 P₀ (G g) := ⟨hS.degree.1.trans (hlt g).le, fun i => (hS.degree.2 i).trans (hlt g).le⟩
  have w774704 : v319926 P₀ ≤ G g * (1 + H₀) := hS.height_le.trans (by nlinarith)
  have hD : v208099 F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s b)) :=
    ((w333706 F K P₀ 𝓑.t y 𝓑.D (G g) _ hS.model 𝓑.w308399 w795580 w774704).2 _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))
  have h1 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
  have h2 : G (G g) ≤ G^[2] g := le_rfl
  have h3 : G (G g) * (1 + G g) ≤ G^[3] g :=
    (w382736 2 g _ _ h2 (by have := hlt (G g); change 1 + G g ≤ G (G g); omega)).2.1
  have h4 : G^[3] g ≤ G^[10] g := hmono 3 10 g g (by norm_num) le_rfl
  constructor
  · exact w645148 hs h1 (mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity))
  · refine w645148 hD (h2.trans ((hmono 2 10 g g (by norm_num) le_rfl))) ?_
    have h5 : ((G (G g) * (1 + G g) : ℕ) : ℝ) ≤ G^[10] g := by exact_mod_cast h3.trans h4
    push_cast at h5
    have hA : (0 : ℝ) ≤ G (G g) := by positivity
    have w911673 : (G (G g) : ℝ) * (1 + G g * (1 + H₀)) ≤ G (G g) * (1 + G g) * (1 + H) := by
      nlinarith [mul_nonneg hA (mul_nonneg (Nat.cast_nonneg (G g)) (sub_nonneg.2 hH)),
        mul_nonneg hA (w004413.trans hH)]
    exact w911673.trans (mul_le_mul_of_nonneg_right h5 (by linarith))

private theorem w841032 (w482950 : w648276) (w378007 : w963766) (w148780 : w398081)
    (w259668 : w450958) {G : ℕ → ℕ} (hG : w767388 G) (w333706 : w592678 G) (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K)
    (g : ℕ) (H₀ H : ℝ) (q : 𝓑.v185394 → v566686 F K) (M : Type) [Fintype M] [DecidableEq M]
    (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394) (hS : v686540 𝓑 P₀ y g H₀)
    (hind : LinearIndependent F 𝓑.s) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) :
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L), n + 𝒰.card ≤ G^[10] g ∧
      (∀ f, v208099 F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ w913216 (G^[10] g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      ∀ (x : M → v566686 F K) (z : v294081 P.L F), (∀ i, w712604 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        w112320 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (w495069 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (w495069 P j a₀ i) ≠ 0 ∧ z.val (v739766 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (v455516 P j o a₀ a₁ i) ≠ z.val (v455516 P j o a₀ a₁ i') := by
  classical
  obtain ⟨-, -, -, hmono, -, -⟩ := w482950 G hG
  have hK := hS.w482450
  let e := Fintype.equivFin (𝓑.v185394 ⊕ 𝓑.v185394)
  let Φ : Fin (Fintype.card (𝓑.v185394 ⊕ 𝓑.v185394)) → K := fun f => Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f)
  have w090100 : (w144437 P j).det ≠ 0 := by
    have h := w378007 F K 𝓑.D (𝓑.v185394 ⊕ M) 𝓑.v185394 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s hind
    rwa [← Matrix.det_transpose] at h
  have w549597 : ∀ a, ∀ i ∉ Set.range j, w136368 P j a i ≠ 0 := fun a i hi h => by
    have := (w148780 F K hK 𝓑 M P j).1 a i hi
    rw [w734094, h, mul_zero] at this
    exact this rfl
  have hout : ∀ {i}, i ∉ insert o (Set.range j) → i ∉ Set.range j ∧ i ≠ o := fun hi =>
    ⟨fun h => hi (Set.mem_insert_of_mem _ h), fun h => hi (h ▸ Set.mem_insert _ _)⟩
  have w784412 : ∀ i ∉ insert o (Set.range j), v739766 P j o a₀ a₁ i = (w144437 P j).det * w136368 P j a₀ o *
      (w144367 P j a₁ i * w136368 P j a₀ i - w136368 P j a₁ i * w144367 P j a₀ i) /
        (w136368 P j a₁ o * w136368 P j a₀ i ^ 3) := fun i hi =>
    w854328 P j (hout hi).1 (hout hi).2 w090100 (w549597 a₁ o ho) (w549597 a₀ i (hout hi).1) (w549597 a₀ o ho)
  have w307765 : ∀ i ∉ insert o (Set.range j),
      w144367 P j a₁ i * w136368 P j a₀ i - w136368 P j a₁ i * w144367 P j a₀ i ≠ 0 := fun i hi h => by
    have := ((w148780 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [w784412 i hi, h, mul_zero, zero_div] at this
    exact this rfl
  have w502249 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      v455516 P j o a₀ a₁ i - v455516 P j o a₀ a₁ i' = w136368 P j a₀ o *
        (w136368 P j a₁ i * w136368 P j a₀ i' - w136368 P j a₁ i' * w136368 P j a₀ i) /
          (w136368 P j a₁ o * w136368 P j a₀ i * w136368 P j a₀ i') := fun i hi i' hi' =>
    w816211 P j w090100 (w549597 a₁ o ho) (w549597 a₀ i (hout hi).1) (w549597 a₀ i' (hout hi').1) (w549597 a₀ o ho)
  have w221876 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
      w136368 P j a₁ i * w136368 P j a₀ i' - w136368 P j a₁ i' * w136368 P j a₀ i ≠ 0 := fun i hi i' hi' hii h => by
    have hsub := w502249 i hi i' hi'
    rw [h, mul_zero, zero_div, sub_eq_zero] at hsub
    have h1 := ((w148780 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i' hi').2 i hi hii
    have h2 := ((w148780 F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [v739766, hsub, h1, zero_div] at h2
    exact h2 rfl
  let w989620 : M → MvPolynomial (M × (𝓑.v185394 ⊕ 𝓑.v185394)) ℤ := fun i =>
    w031968 j a₁ i * w522845 j a₀ i - w522845 j a₁ i * w031968 j a₀ i
  let w916794 : M × M → MvPolynomial (M × (𝓑.v185394 ⊕ 𝓑.v185394)) ℤ := fun p =>
    w522845 j a₁ p.1 * w522845 j a₀ p.2 - w522845 j a₁ p.2 * w522845 j a₀ p.1
  let poly : Unit ⊕ (𝓑.v185394 × M) ⊕ M ⊕ (M × M) → MvPolynomial (M × (𝓑.v185394 ⊕ 𝓑.v185394)) ℤ :=
    Sum.elim (fun _ => (w748674 j).det) (Sum.elim (fun p => w522845 j p.1 p.2) (Sum.elim w989620 w916794))
  let valid : Unit ⊕ (𝓑.v185394 × M) ⊕ M ⊕ (M × M) → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun p => p.2 ∉ Set.range j) (Sum.elim (fun i => i ∉ insert o (Set.range j))
      fun p => p.1 ∉ insert o (Set.range j) ∧ p.2 ∉ insert o (Set.range j) ∧ p.1 ≠ p.2))
  let 𝒰 : Finset P.L := (Finset.univ.filter valid).image fun τ => MvPolynomial.aeval (v220501 P) (poly τ)
  have w775804 : ∀ τ, valid τ → MvPolynomial.aeval (v220501 P) (poly τ) ∈ 𝒰 := fun τ h =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hQ : ∀ i, MvPolynomial.aeval (v220501 P) (w989620 i) =
      w144367 P j a₁ i * w136368 P j a₀ i - w136368 P j a₁ i * w144367 P j a₀ i := fun i => by
    simp [w989620, w463812, w820716]
  have hR : ∀ p : M × M, MvPolynomial.aeval (v220501 P) (w916794 p) =
      w136368 P j a₁ p.1 * w136368 P j a₀ p.2 - w136368 P j a₁ p.2 * w136368 P j a₀ p.1 := fun p => by
    simp [w916794, w463812]
  have w713276 : ∀ τ, valid τ → MvPolynomial.aeval (v220501 P) (poly τ) ≠ 0 := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩) h
    · simpa [poly, w760376] using w090100
    · simpa [poly, w463812] using w549597 a i h
    · simpa [poly, hQ] using w307765 i h
    · simpa [poly, hR] using w221876 i h.1 i' h.2.1 h.2.2
  have hc : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  have w009678 : 2 ≤ Fintype.card 𝓑.v185394 := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have w626430 : (g + 2) ^ 3 ≤ G^[10] g := by
    have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
    exact h1.trans ((hG.2 g).trans h2)
  have hcg : Fintype.card 𝓑.v185394 * (1 + Fintype.card 𝓑.v185394) ≤ g * (1 + g) := Nat.mul_le_mul hc (by omega)
  have w078760 : 2 * (g * (1 + g)) + 2 * g + 3 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
  have hsize : Fintype.card 𝓑.v185394 * (1 + Fintype.card 𝓑.v185394) + 1 + Fintype.card 𝓑.v185394 +
      (Fintype.card 𝓑.v185394 * (1 + Fintype.card 𝓑.v185394) + 1 + Fintype.card 𝓑.v185394) + 1 ≤ G^[10] g := by omega
  have w724196 : ∀ τ, v992012 (Fintype.card 𝓑.v185394 * (1 + Fintype.card 𝓑.v185394) + 1 + Fintype.card 𝓑.v185394 +
      (Fintype.card 𝓑.v185394 * (1 + Fintype.card 𝓑.v185394) + 1 + Fintype.card 𝓑.v185394) + 1) (poly τ) := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩)
    · exact w006661 w259668 (by omega) (w468659 w259668 (w748674 (M := M) j) fun b c => w889041 w259668 _)
    · exact w006661 w259668 (by omega) (w406611 j w259668 a i).1
    · exact w083196 w259668 (w267958 w259668 (w406611 j w259668 a₁ i).2 (w406611 j w259668 a₀ i).1)
        (w267958 w259668 (w406611 j w259668 a₁ i).1 (w406611 j w259668 a₀ i).2)
    · exact w083196 w259668 (w267958 w259668 (w406611 j w259668 a₁ i).1 (w406611 j w259668 a₀ i').1)
        (w267958 w259668 (w406611 j w259668 a₁ i').1 (w406611 j w259668 a₀ i).1)
  have w887369 : (fun p : M × Fin (Fintype.card (𝓑.v185394 ⊕ 𝓑.v185394)) => P.x (.inr p.1) (Φ p.2)) ∘
      (fun p : M × (𝓑.v185394 ⊕ 𝓑.v185394) => (p.1, e p.2)) = v220501 P := by
    funext p
    simp [Φ, v220501]
  refine ⟨Fintype.card (𝓑.v185394 ⊕ 𝓑.v185394), Φ, 𝒰, ?_, ?_, ?_, ?_⟩
  · have h1 : 𝒰.card ≤ Fintype.card (Unit ⊕ (𝓑.v185394 × M) ⊕ M ⊕ (M × M)) :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] at h1 ⊢
    have h2 : Fintype.card 𝓑.v185394 * Fintype.card M ≤ g * g := Nat.mul_le_mul hc hM
    have h3 : Fintype.card M * Fintype.card M ≤ g * g := Nat.mul_le_mul hM hM
    have h4 : 2 * (g * g) + 3 * g + 1 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
    omega
  · intro f
    change v208099 F 𝓑.t y _ _ (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f))
    generalize e.symm f = s
    rcases s with b | b
    exacts [(w408944 w482950 hG w333706 hS le_rfl b).1, (w408944 w482950 hG w333706 hS le_rfl b).2]
  · intro u hu
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hu
    have w573381 := (Finset.mem_filter.1 hτ).2
    refine ⟨w713276 τ w573381, w826856 w259668 (fun p : M × (𝓑.v185394 ⊕ 𝓑.v185394) => (p.1, e p.2)) ?_ hsize⟩
    rw [w887369]
    exact ⟨poly τ, 1, w724196 τ, w006661 w259668 (by omega) (w136660 w259668), by simp, by simp⟩
  · intro x z hx hz hU
    have w573381 : ∀ τ, valid τ → z.val (MvPolynomial.aeval (v220501 P) (poly τ)) ≠ 0 := fun τ h => hU _ (w775804 τ h)
    have w803168 : z.val (w144437 P j).det ≠ 0 := by
      have := w573381 (Sum.inl ()) trivial
      simpa [poly, w760376] using this
    have w460620 : ∀ a, ∀ i ∉ Set.range j, z.val (w136368 P j a i) ≠ 0 := fun a i hi => by
      have := w573381 (Sum.inr (Sum.inl (a, i))) hi
      simpa [poly, w463812] using this
    have w082472 : ∀ i ∉ insert o (Set.range j), z.val (w144367 P j a₁ i * w136368 P j a₀ i -
        w136368 P j a₁ i * w144367 P j a₀ i) ≠ 0 := fun i hi => by
      have := w573381 (Sum.inr (Sum.inr (Sum.inl i))) hi
      simpa [poly, hQ] using this
    have w909415 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
        z.val (w136368 P j a₁ i * w136368 P j a₀ i' - w136368 P j a₁ i' * w136368 P j a₀ i) ≠ 0 :=
      fun i hi i' hi' hii => by
        have := w573381 (Sum.inr (Sum.inr (Sum.inr (i, i')))) ⟨hi, hi', hii⟩
        simpa [poly, hR] using this
    refine ⟨?_, fun a => ?_, fun i hi => ⟨?_, ?_, fun i' hi' hii => ?_⟩⟩
    · have w023342 : ∀ b c, w144437 P j b c ∈ z.A ∧ z.val (w144437 P j b c) = v080867 (x (j c)) (𝓑.s b) :=
        fun b c => by
          have hs : 𝓑.s b ∈ (x (j c)).1 := by simpa [Φ] using (hx (j c)).2 (e (Sum.inl b))
          simpa [w144437, v821038] using hz.mem (.inr (j c)) (𝓑.s b) hs
      have hm : (Matrix.of fun b c => z.val (w144437 P j b c)) = Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b) := by
        ext b c
        simp [(w023342 b c).2]
      intro h0
      apply w803168
      rw [w722807 z (w144437 P j) fun b c => (w023342 b c).1, hm]
      exact h0
    · rw [w734094]
      exact w805464 z (w326690 z hz.inv w803168) (w460620 a o ho)
    · rw [w734094]
      exact w805464 z (w326690 z hz.inv w803168) (w460620 a₀ i (hout hi).1)
    · rw [w784412 i hi]
      exact w307357 z hz.inv (w805464 z (w805464 z w803168 (w460620 a₀ o ho)) (w082472 i hi))
        (w805464 z (w460620 a₁ o ho) (w061524 z (w460620 a₀ i (hout hi).1) 3))
    · intro heq
      have hr : ∀ l ∉ insert o (Set.range j), z.val (v455516 P j o a₀ a₁ l) ≠ 0 := fun l hl => by
        rw [w427319 P j w090100 (w549597 a₁ o ho) (w549597 a₀ l (hout hl).1) (w549597 a₀ o ho)]
        exact w307357 z hz.inv (w805464 z (w460620 a₁ l (hout hl).1) (w460620 a₀ o ho))
          (w805464 z (w460620 a₁ o ho) (w460620 a₀ l (hout hl).1))
      have hd : z.val (v455516 P j o a₀ a₁ i - v455516 P j o a₀ a₁ i') ≠ 0 := by
        rw [w502249 i hi i' hi']
        exact w307357 z hz.inv (w805464 z (w460620 a₀ o ho) (w909415 i hi i' hi' hii))
          (w805464 z (w805464 z (w460620 a₁ o ho) (w460620 a₀ i (hout hi).1)) (w460620 a₀ i' (hout hi').1))
      rw [w850329 z (w030443 z (hr i hi)) (w030443 z (hr i' hi')), heq, sub_self] at hd
      exact hd rfl

private lemma w079038 (w403742 : w189488) {𝓑 : v354052 F K} {y : K} {H : ℝ}
    {q : 𝓑.v185394 → v566686 F K} (hq : w342859 𝓑 q) (hp : ∀ b, w712604 𝓑 y H (q b)) :
    LinearIndependent F 𝓑.s := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have w573381 : Matrix.mulVec (Matrix.of fun r b => v080867 (q r) (𝓑.s b)) c = 0 := by
    funext r
    obtain ⟨φ, hφ, hconst, -⟩ := (w403742 F K).1 (q r)
    have ht : 𝓑.t ∈ (q r).1 := ((hp r).2.2 𝓑.t (Or.inl rfl)).1
    have hs : ∀ a, 𝓑.s a ∈ (q r).1 := fun a =>
      mul_mem (pow_mem ht _) ((hp r).2.2 _ (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))).1
    have w672386 : ∀ a, algebraMap F K (c a) ∈ (q r).1 := fun a => (q r).2.1 (c a)
    let v : (q r).1 := ∑ a, ⟨algebraMap F K (c a), w672386 a⟩ * ⟨𝓑.s a, hs a⟩
    have hvc : (v : K) = ∑ a, c a • 𝓑.s a := by simp [v, Algebra.smul_def]
    have w961853 : v = 0 := Subtype.ext (by rw [hvc, hc]; rfl)
    have h := congrArg φ w961853
    rw [map_zero, map_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hφ, hφ]
    simp only [hconst]
    ring
  intro b
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hq.2.2 w573381) b

end w710782

theorem w844597 : w700265 := by
  intro w482950 w259668 w403742 w378007 w148780 G G' hL w333706 F K _ _ _ _ 𝓑 P₀ y g H₀ H q M _ _ P j o a₀ a₁ hS _ hq hn hM ho ha
  classical
  have hG : w767388 G := hL.1
  obtain ⟨-, -, -, hmono, -, -⟩ := w482950 G hG
  have hle : G^[10] g ≤ G' g := (hmono 10 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have w004413 : 0 ≤ H₀ := (w079567 P₀).trans hS.height_le
  obtain ⟨n, Φ, 𝒰, hc, hR, hU, hA⟩ := w841032 w482950 w378007 w148780 w259668 hG w333706 𝓑 P₀ y g H₀ H q M P j o a₀ a₁
    hS (w079038 w403742 hn hq) hM ho ha
  refine ⟨n, Φ, 𝒰, ∅, hc.trans hle, fun f => w645148 (hR f) hle ?_, fun u hu => by
    obtain ⟨a, b, ha, hb, w055743, he⟩ := (hU u hu).2
    exact ⟨(hU u hu).1, a, b, w006661 w259668 hle ha, w006661 w259668 hle hb, w055743, he⟩, by simp, fun x z hx hz hu =>
      hA x z (fun i => (hx i).2) hz hu⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith)

end w387988.w897473
