module
public import P.M09629
public import P.M78168

@[expose] public section

noncomputable section
namespace w387988.w897473.w683752
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section w199236
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def w436420 (F : Type) [Field F] [Algebra F K] (t y : K) (n d : ℕ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ w027929 A n ∧ B.natDegree ≤ d ∧
    aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

private theorem w436420.mono {t y f : K} {n d n' d' : ℕ} (h : w436420 F t y n d f) (hn : n ≤ n') (hd
    : d ≤ d') :
    w436420 F t y n' d' f := by
  obtain ⟨A, B, hB, hA, w259668, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hn, fun i => (hA.2 i).trans hn⟩, w259668.trans hd, he⟩

private theorem w299705 [NumberField F] {t y f : K} {g : ℕ} {H : ℝ} (h : v208099 F t y g H f) :
    w436420 F t y g g f := by
  obtain ⟨A, B, hB, hA, w259668, -, -, he⟩ := h
  exact ⟨A, B, hB, hA, w259668, he⟩

private theorem w324144 [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w948771 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private theorem v153612 [NumberField F] {t y f : K} {g : ℕ} (h : w436420 F t y g g f) : ∃ H : ℝ,
    v208099 F t y g H f := by
  classical
  obtain ⟨A, B, hB, hA, w259668, he⟩ := h
  set H : ℝ := (∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j)) +
    ∑ j ∈ B.support, ht (B.coeff j)
  have h1 : 0 ≤ ∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => w324144 _
  have h2 : 0 ≤ ∑ j ∈ B.support, ht (B.coeff j) := Finset.sum_nonneg fun j _ => w324144 _
  refine ⟨H, A, B, hB, hA, w259668, fun i j => ?_, fun j => ?_, he⟩
  · by_cases hij : (A.coeff i).coeff j = 0
    · rw [hij, w948771]; linarith
    · have hi : i ∈ A.support := by
        rw [Polynomial.mem_support_iff]; intro h0; rw [h0] at hij; exact hij (coeff_zero j)
      have hj : j ∈ (A.coeff i).support := Polynomial.mem_support_iff.mpr hij
      have := (Finset.single_le_sum (fun j _ => w324144 ((A.coeff i).coeff j)) hj).trans
        (Finset.single_le_sum (f := fun i => ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j))
          (fun i _ => Finset.sum_nonneg fun j _ => w324144 _) hi)
      linarith
  · by_cases hj : B.coeff j = 0
    · rw [hj, w948771]; linarith
    · have := Finset.single_le_sum (fun j _ => w324144 (B.coeff j))
          (Polynomial.mem_support_iff.mpr hj)
      linarith

private theorem w061295 (t y : K) (n d : ℕ) : w436420 F t y n d 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, by simp⟩

private theorem w436420.add {t y a b : K} {n n₁ n₂ d₁ d₂ : ℕ} (ha : w436420 F t y n₁ d₁ a)
    (hb : w436420 F t y n₂ d₂ b) (h₁ : n₁ + d₂ ≤ n) (h₂ : n₂ + d₁ ≤ n) :
    w436420 F t y n (d₁ + d₂) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hd₁, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hd₂, he₂⟩ := hb
  refine ⟨C B₂ * A₁ + C B₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (hA₁.1.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans (hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · simp only [eval₂_add, eval₂_mul, eval₂_C, map_mul, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] at he₁ he₂ ⊢
    linear_combination (aeval t B₂) * he₁ + (aeval t B₁) * he₂

private theorem w436420.w111020 {t y f : K} {n d : ℕ} (h : w436420 F t y n d f) (c : F) (j : ℕ)
    :
    w436420 F t y (n + j) d (algebraMap F K c * t ^ j * f) := by
  obtain ⟨A, B, hB, hA, w259668, he⟩ := h
  refine ⟨C (C c * X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, w259668, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    exact natDegree_mul_le.trans (by have := hA.2 i; have := natDegree_C_mul_X_pow_le c j; omega)
  · simp only [eval₂_mul, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at he ⊢
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    linear_combination (algebraMap F K c * t ^ j) * he

private theorem w378260 {ι : Type} (s : Finset ι) (t y : K) (f : ι → K) {n₀ d₀ : ℕ}
    (h : ∀ i ∈ s, w436420 F t y n₀ d₀ (f i)) :
    w436420 F t y (n₀ + s.card * d₀) (s.card * d₀) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w061295 (F := F) t y n₀ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := w436420.add h1 h2 (n := n₀ + (s.card + 1) * d₀) (by nlinarith) (by nlinarith)
    convert this using 1
    ring

private theorem w525818 {ι α : Type} (s : Finset ι) (A : ι → Set α) :
    (⋃ i ∈ s, A i).encard ≤ ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private theorem w734350 [NumberField F] (w403742 : w189488) (O : v566686 F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    v080867 O (a + b) = v080867 O a + v080867 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (w403742 F K).1 O
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

private theorem w427803 [NumberField F] (w403742 : w189488) (O : v566686 F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    v080867 O (a * b) = v080867 O a * v080867 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (w403742 F K).1 O
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

private theorem w736754 [NumberField F] (w403742 : w189488) (O : v566686 F K) {ι : Type} (s :
    Finset ι) (c : ι → F)
    (f : ι → K) (hf : ∀ i ∈ s, f i ∈ O.1) :
    v080867 O (∑ i ∈ s, algebraMap F K (c i) * f i) = ∑ i ∈ s, c i * v080867 O (f i) := by
  classical
  have hc : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  induction s using Finset.induction_on with
  | empty =>
    simpa using (w403742 F K).1 O |>.elim fun φ h => h.2.1 0
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ O.1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w734350 w403742 O
      (mul_mem (hc _) (hf a (Finset.mem_insert_self a s)))
      (Subring.sum_mem _ fun i hi => mul_mem (hc _) (hs i hi)), ih hs,
      w427803 w403742 O (hc _) (hf a (Finset.mem_insert_self a s))]
    obtain ⟨φ, -, w573381, -⟩ := (w403742 F K).1 O
    rw [w573381]

private theorem w536397 [NumberField F] (w875129 : w389901) {G : ℕ → ℕ} (w188411 : w592678 G)
    {𝓑 : v354052 F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : v686540 𝓑 P₁ y g₂ H₁)
    (c : 𝓑.v185394 → F) (hc : c ≠ 0) :
    {O : v566686 F K | v080867 O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0}.encard ≤ G ((g₂ + 2) ^ 2) :=
        by
  classical
  set f := ∑ b, algebraMap F K (c b) * 𝓑.s b
  have w029106 : f ≠ 0 := by
    intro h0
    apply hc
    have hli := (w875129 F K 𝓑).1
    rw [Fintype.linearIndependent_iff] at hli
    funext b
    refine hli c ?_ b
    simpa [f, Algebra.smul_def] using h0
  have w220495 : ∀ b ∈ (Finset.univ : Finset 𝓑.v185394),
      w436420 F 𝓑.t y (2 * g₂) g₂ (algebraMap F K (c b) * 𝓑.s b) := by
    intro b _
    have h := (w299705 (hS.basis b.1).2).w111020 (c b) (b.2 : ℕ)
    have hj : (b.2 : ℕ) ≤ g₂ := by have := b.2.2; have := hS.w119525 b.1; omega
    have h' := h.mono (n' := 2 * g₂) (d' := g₂) (by omega) le_rfl
    simpa [v354052.s, mul_assoc] using h'
  have hsum := w378260 Finset.univ 𝓑.t y _ w220495
  have hcard : (Finset.univ : Finset 𝓑.v185394).card ≤ g₂ := hS.card_le
  have hR := hsum.mono (n' := (g₂ + 2) ^ 2) (d' := (g₂ + 2) ^ 2) (by nlinarith) (by nlinarith)
  obtain ⟨w810378, w244673⟩ := v153612 hR
  set H' := max H₁ w810378
  have w897961 : v208099 F 𝓑.t y ((g₂ + 2) ^ 2) H' f := by
    obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := w244673
    exact ⟨A, B, hB, hA, w259668, fun i j => (w318764 i j).trans (le_max_right _ _),
      fun j => (w081617 j).trans (le_max_right _ _), he⟩
  have w795580 : w027929 P₁ ((g₂ + 2) ^ 2) :=
    ⟨hS.degree.1.trans (by nlinarith), fun i => (hS.degree.2 i).trans (by nlinarith)⟩
  have hL := ((w188411 F K P₁ 𝓑.t y 𝓑.D ((g₂ + 2) ^ 2) H' hS.model 𝓑.w308399 w795580
    (hS.height_le.trans (le_max_left _ _))).2 f f w897961 w897961).2.1 w029106
  exact (Set.encard_le_encard fun O hO => Or.inl hO).trans hL

end w199236

section Points
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]


private theorem w034531 : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private theorem w079567 (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w324144 _

private theorem w317053 (w403742 : w189488) (O : v566686 F K) : v080867 O 0 = 0 := by
  obtain ⟨φ, hφ, -, -⟩ := (w403742 F K).1 O
  have := hφ 0
  simpa using this.symm

omit [NumberField F] in
private theorem w372549 {O : v566686 F K} {f : K} (h : v080867 O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [v080867, hf])

private theorem w082582 {ι α : Type} (s : Finset ι) (A : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ s, (A i).encard ≤ c) : (⋃ i ∈ s, A i).encard ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine (Set.encard_union_le _ _).trans ?_
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

private theorem w456198 {α : Type} {s t : Set α} {a b : ℕ∞} (hs : s.encard ≤ a)
    (ht : t.encard ≤ b) : (s ∪ t).encard ≤ a + b :=
  (Set.encard_union_le s t).trans (add_le_add hs ht)

omit [NumberField F] [Field K] [Algebra F K] in
private theorem w968774 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F[X]) {b :
    ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, b := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * b := by simp

omit [NumberField F] in
private theorem w150370 (𝓑 : v354052 F K) (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) * aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' 0) := by
  have hgen : ∀ p : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) p) = aeval 𝓑.t p :=
    fun p => by rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.w692732, mul_one, ← hgen, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
        Fintype.card_fin,
      nsmul_eq_mul]
  · intro a _ ha
    rw [← hgen, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.w412264 a ha, smul_zero]
  · simp

private theorem w764477 (𝓑 : v354052 F K) :
    (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 := by
  intro h
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable F⟮𝓑.t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  apply Algebra.discr_not_zero_of_basis F⟮𝓑.t⟯ 𝓑.ω
  set ψ := (aeval (AdjoinSimple.gen F 𝓑.t) : F[X] →ₐ[F] F⟮𝓑.t⟯).toRingHom
  have hM : Algebra.traceMatrix F⟮𝓑.t⟯ 𝓑.ω =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) • (Matrix.of fun l l' => 𝓑.table l l' 0).map ψ := by
    ext l l'
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, w150370]
    simp [ψ, Matrix.smul_apply]
  rw [Algebra.discr_def, hM, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h,
      map_zero,
    mul_zero]

def w733139 (𝓑 : v354052 F K) (y t₀ y₀ : K) (A H₁ : ℝ) (O : v566686 F K) : Prop :=
  (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (v080867 O 𝓑.t) ≠ 0 ∧
  (∀ e ≤ Fintype.card 𝓑.v185394, v080867 O 𝓑.t ≠ (e : ℕ)) ∧
  (∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1) ∧
  ht (v080867 O y) ≤ A * (1 + H₁ + ht (v080867 O 𝓑.t)) ∧
  (∀ l, ht (v080867 O (𝓑.ω l)) ≤ A * (1 + H₁ + ht (v080867 O 𝓑.t) + ht (v080867 O y)) ∧
    ht (v080867 O (𝓑.dual l)) ≤ A * (1 + H₁ + ht (v080867 O 𝓑.t) + ht (v080867 O y))) ∧
  ht (v080867 O 𝓑.t) ≤ A * (1 + H₁ + ht (v080867 O t₀)) ∧
  ht (v080867 O t₀) ≤ A * (1 + H₁ + ht (v080867 O 𝓑.t) + ht (v080867 O y)) ∧
  ht (v080867 O y₀) ≤ A * (1 + H₁ + ht (v080867 O 𝓑.t) + ht (v080867 O y))

theorem w032775 (w403742 : w189488) {G : ℕ → ℕ} (w188411 : w592678 G)
    (hC : w030724 F K) {𝓑 : v354052 F K} {P₁ : F[X][X]} {y t₀ y₀ : K} {g₂ : ℕ} {H₁ : ℝ}
    (hS : v686540 𝓑 P₁ y g₂ H₁) (ht₀ : v208099 F 𝓑.t y g₂ H₁ t₀) (hy₀ : v208099 F 𝓑.t y g₂ H₁ y₀)
    (w592256 : Transcendental F t₀) (hG : 1 ≤ G g₂) :
    ∃ w839332 : Set (v566686 F K), w839332.encard ≤ ((8 * g₂ ^ 3 + 8) * G g₂ : ℕ) ∧
      ∀ O ∉ w839332, w733139 𝓑 y t₀ y₀ (G g₂) H₁ O := by
  classical
  have hfd : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hm : 𝓑.m + 1 ≤ g₂ := by
    rw [← hrank, ← hS.model.natDegree_eq]; exact hS.degree.1
  have hH₁ : 0 ≤ H₁ := (w079567 P₁).trans hS.height_le
  have w254759 : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ H₁ := by
    rintro x (rfl | rfl)
    · rw [w948771]; exact hH₁
    · rw [w034531]; exact hH₁
  have w307251 : v208099 F 𝓑.t y g₂ H₁ 𝓑.t := by
    refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => w254759 _ ?_, fun j => w254759
        _ ?_, by simp⟩
    · rw [coeff_C]; split_ifs <;> simp; omega
    · rw [coeff_C]; split_ifs
      · rw [coeff_X]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  have w163894 : v208099 F 𝓑.t y g₂ H₁ y := by
    refine ⟨X, 1, one_ne_zero, ⟨by simp; omega, fun i => ?_⟩, by simp, fun i j => w254759 _ ?_, fun j
        => w254759 _ ?_, by simp⟩
    · rw [coeff_X]; split_ifs <;> simp
    · rw [coeff_X]; split_ifs
      · rw [coeff_one]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  obtain ⟨w533442, w947525⟩ := w188411 F K P₁ 𝓑.t y 𝓑.D g₂ H₁ hS.model 𝓑.w308399 hS.degree hS.height_le
  have w583709 : ∀ a, v208099 F 𝓑.t y g₂ H₁ a → a ≠ 0 → ∃ S : Set (v566686 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      v080867 O a ≠ 0 ∧ ht (v080867 O a) ≤ G g₂ * (1 + H₁ + ht (v080867 O 𝓑.t) + ht (v080867 O y)) := by
    intro a ha ha0
    refine ⟨_, (w947525 a a ha ha).2.1 ha0, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_or, not_lt] using hO
  have w462446 : ∀ a b, v208099 F 𝓑.t y g₂ H₁ a → v208099 F 𝓑.t y g₂ H₁ b → 𝓑.D a ≠ 0 → ∃ S : Set (v566686 F K),
      S.encard ≤ G g₂ ∧ ∀ O ∉ S, ht (v080867 O b) ≤ G g₂ * (1 + H₁ + ht (v080867 O a)) := by
    intro a b ha hb w838079
    refine ⟨_, (w947525 a b ha hb).2.2 w838079, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_lt] using hO
  have w423081 : ∀ c : F, {O : v566686 F K | v080867 O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := fun c =>
    ((w403742 F K).2 𝓑.t 𝓑.transcendental hfd c).trans (by rw [hrank]; exact_mod_cast (by omega))
  have w880705 : 𝓑.D t₀ ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := w440462.w280556 hC 𝓑 h
    exact w592256 (hc ▸ isAlgebraic_algebraMap c)
  have w381486 : t₀ ≠ 0 := by
    rintro rfl; exact w592256 isAlgebraic_zero
  obtain ⟨w557936, w489073, w812302⟩ := w462446 _ _ w307251 w163894 (by rw [𝓑.w308399]; exact one_ne_zero)
  obtain ⟨w290056, w884187, w164970⟩ := w462446 _ _ ht₀ w307251 w880705
  obtain ⟨w167175, w640232, w878904⟩ := w583709 _ ht₀ w381486
  obtain ⟨w641315, w238887, w801084⟩ : ∃ S : Set (v566686 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      ht (v080867 O y₀) ≤ G g₂ * (1 + H₁ + ht (v080867 O 𝓑.t) + ht (v080867 O y)) := by
    by_cases hy0 : y₀ = 0
    · refine ⟨∅, by simp, fun O _ => ?_⟩
      rw [hy0, w317053 w403742, w948771]
      exact mul_nonneg (Nat.cast_nonneg _)
        (by linarith [w324144 (v080867 O 𝓑.t), w324144 (v080867 O y)])
    · obtain ⟨S, h1, h2⟩ := w583709 y₀ hy₀ hy0
      exact ⟨S, h1, fun O hO => (h2 O hO).2⟩
  have hω : ∀ l, ∃ S : Set (v566686 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, v080867 O (𝓑.ω l) ≠ 0 ∧
      ht (v080867 O (𝓑.ω l)) ≤ G g₂ * (1 + H₁ + ht (v080867 O 𝓑.t) + ht (v080867 O y)) :=
    fun l => w583709 _ (hS.basis l).1 (𝓑.ω.ne_zero l)
  have hd : ∀ l, ∃ S : Set (v566686 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, v080867 O (𝓑.dual l) ≠ 0 ∧
      ht (v080867 O (𝓑.dual l)) ≤ G g₂ * (1 + H₁ + ht (v080867 O 𝓑.t) + ht (v080867 O y)) := by
    intro l
    refine w583709 _ (hS.basis l).2 fun h => ?_
    have := 𝓑.w075722 l l
    simp [h] at this
  choose w897992 w718957 w243250 using hω
  choose w224615 hSd w162746 using hd
  set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with w008784
  have hp : p ≠ 0 := w764477 𝓑
  have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₂) := by
    refine (w968774 _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
    simp only [Matrix.of_apply]
    by_cases h : 𝓑.table l l' 0 = 0
    · simp [h]
    · have := 𝓑.w495396 l l' 0 h
      have := hS.w119525 l
      have := hS.w119525 l'
      omega
  set w225324 := ⋃ c ∈ p.roots.toFinset, {O : v566686 F K | v080867 O 𝓑.t = c}
  set w151739 := ⋃ e ∈ Finset.range (Fintype.card 𝓑.v185394 + 1), {O : v566686 F K | v080867 O 𝓑.t = ((e :
      ℕ) : F)}
  set S0 := {O : v566686 F K | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  refine ⟨S0 ∪ w557936 ∪ (⋃ l ∈ Finset.univ, w897992 l) ∪ (⋃ l ∈ Finset.univ, w224615 l) ∪ w290056 ∪ w167175 ∪ w641315 ∪ w225324
      ∪ w151739,
    ?_, fun O hO => ?_⟩
  · have w349006 : Fintype.card 𝓑.v185394 ≤ g₂ := hS.card_le
    have hroots : p.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g₂) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hpdeg)
    have e1 := w082582 Finset.univ w897992 _ fun l _ => w718957 l
    have e2 := w082582 Finset.univ w224615 _ fun l _ => hSd l
    have w694113 := w082582 p.roots.toFinset (fun c => {O : v566686 F K | v080867 O 𝓑.t = c})
        _
      fun c _ => w423081 c
    have w033666 := w082582 (Finset.range (Fintype.card 𝓑.v185394 + 1))
      (fun e => {O : v566686 F K | v080867 O 𝓑.t = ((e : ℕ) : F)}) _ fun e _ => w423081 _
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at e1 e2 w033666
    have w264725 := w456198 (w456198 (w456198 (w456198
      (w456198 (w456198 (w456198 (w456198 w533442
          w489073) e1) e2)
        w884187) w640232) w238887) w694113) w033666
    refine w264725.trans ?_
    have w083233 : G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.v185394 + 1) * (2 * g₂) ≤ (8 * g₂ ^ 3 + 8)
            * G g₂ := by
      have h1 : p.roots.toFinset.card * (2 * g₂) ≤ (𝓑.m + 1) * (2 * g₂) * (2 * g₂) :=
        Nat.mul_le_mul_right _ hroots
      have h2 : (𝓑.m + 1) * (2 * g₂) * (2 * g₂) ≤ 4 * g₂ ^ 3 := by
        have := Nat.mul_le_mul_right (4 * g₂ * g₂) hm
        nlinarith
      have h3 : (Fintype.card 𝓑.v185394 + 1) * (2 * g₂) ≤ (g₂ + 1) * (2 * g₂) := Nat.mul_le_mul_right
          _ (by omega)
      have h4 : (𝓑.m + 1) * G g₂ ≤ g₂ * G g₂ := Nat.mul_le_mul_right _ hm
      have hg1 : 1 ≤ g₂ := by omega
      have h5 : g₂ ≤ g₂ ^ 3 := by nlinarith
      have w340827 : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ 6 * g₂ ^ 3 + 3 := by
        rcases Nat.lt_or_ge g₂ 2 with h | h
        · interval_cases g₂; norm_num
        · have h' : g₂ + 1 ≤ g₂ * g₂ := by nlinarith
          have h'' : (g₂ + 1) * g₂ ≤ g₂ * g₂ * g₂ := Nat.mul_le_mul_right _ h'
          nlinarith
      have w911673 : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ (6 * g₂ ^ 3 + 3) * G g₂ :=
        w340827.trans (Nat.le_mul_of_pos_right _ hG)
      have h7 : g₂ * G g₂ ≤ g₂ ^ 3 * G g₂ := Nat.mul_le_mul_right _ h5
      nlinarith
    calc _ = (((G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.v185394 + 1) * (2 * g₂) : ℕ)) : ℕ∞) := by
            push_cast; ring
      _ ≤ _ := by exact_mod_cast w083233
  · simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hy⟩, w399353⟩, hd'⟩, hτ⟩, w846707⟩, hy0⟩, w557112⟩, hint⟩ := hO
    have w219662 : ∀ l, O ∉ w897992 l := fun l h => w399353 (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have w836134 : ∀ l, O ∉ w224615 l := fun l h => hd' (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have w918091 : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := by
      by_contra h; exact h0 h
    refine ⟨w918091.2.2, fun h => w557112 (Set.mem_iUnion₂.mpr ⟨v080867 O 𝓑.t, ?_, rfl⟩), fun e he h => hint
      (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_range.mpr (by omega), h⟩), ?_, w812302 O hy, fun l =>
      ⟨(w243250 l O (w219662 l)).2, (w162746 l O (w836134 l)).2⟩, w164970 O hτ, (w878904 O w846707).2, w801084 O hy0⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)
    · rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact w918091.1
      · exact w918091.2.1
      · exact w372549 (w243250 l O (w219662 l)).1
      · exact w372549 (w162746 l O (w836134 l)).1

theorem w343905 (w403742 : w189488) (w875129 : w389901) {G : ℕ → ℕ} (w188411 : w592678 G)
    {𝓑 : v354052 F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : v686540 𝓑 P₁ y g₂ H₁)
    (T : Set (v566686 F K))
    (hmem : ∀ O ∈ T, ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1)
    (w671896 : ∀ O ∈ T, ∀ e ≤ Fintype.card 𝓑.v185394, v080867 O 𝓑.t ≠ (e : ℕ))
    (hcard : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < T.encard) :
    ∃ q : 𝓑.v185394 → v566686 F K, (∀ j, q j ∈ T) ∧ w342859 𝓑 q := by
  classical
  have w423081 : ∀ c : F, {O : v566686 F K | v080867 O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := by
    intro c
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    have hr : finrank F⟮𝓑.t⟯ K ≤ g₂ := by rw [← hS.model.natDegree_eq]; exact hS.degree.1
    exact ((w403742 F K).2 𝓑.t 𝓑.transcendental hfin c).trans (Nat.cast_le.mpr (by omega))
  set w979708 : v566686 F K → F := fun O => v080867 O 𝓑.t with w509497
  have hW : ((G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (w979708 '' T).encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have w833597 : (w979708 '' T).Finite := Set.finite_of_encard_le_coe hle
    have hsub : T ⊆ ⋃ c ∈ w833597.toFinset, {O : v566686 F K | v080867 O 𝓑.t = c} := by
      intro O hO
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
      exact ⟨w979708 O, ⟨O, hO, rfl⟩, rfl⟩
    have h1 := (Set.encard_le_encard hsub).trans (w525818 _ _)
    have h2 : ∑ c ∈ w833597.toFinset, {O : v566686 F K | v080867 O 𝓑.t = c}.encard ≤
        w833597.toFinset.card • ((2 * g₂ : ℕ) : ℕ∞) := Finset.sum_le_card_nsmul _ _ _ fun c _ => w423081
            c
    have h3 : (w833597.toFinset.card : ℕ∞) ≤ (G ((g₂ + 2) ^ 2) : ℕ) := by
      rw [← w833597.encard_eq_coe_toFinset_card]; exact hle
    have h4 : w833597.toFinset.card * (2 * g₂) ≤ 2 * g₂ * G ((g₂ + 2) ^ 2) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by exact_mod_cast h3)
    have h5 : T.encard ≤ ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) := by
      refine (h1.trans h2).trans ?_
      rw [nsmul_eq_mul]
      exact_mod_cast h4
    exact absurd (hcard.trans_le h5) (lt_irrefl _)
  obtain ⟨W', w549654, w066006⟩ := Set.exists_subset_encard_eq
    (k := ((G ((g₂ + 2) ^ 2) + 1 : ℕ) : ℕ∞)) (by push_cast; exact Order.add_one_le_of_lt hW)
  have w960931 : W'.Finite := Set.finite_of_encard_eq_coe w066006
  have : Nonempty (v566686 F K) := by
    obtain ⟨O, -⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hcard).ne'
    exact ⟨O⟩
  set σ : F → v566686 F K := Function.invFunOn w979708 T
  have hσ : ∀ c ∈ W', σ c ∈ T ∧ v080867 (σ c) 𝓑.t = c := by
    intro c hc
    obtain ⟨O, hO, w970075⟩ := w549654 hc
    exact ⟨Function.invFunOn_mem ⟨O, hO, w970075⟩, Function.invFunOn_eq ⟨O, hO, w970075⟩⟩
  have w866345 : ∀ O ∈ T, ∀ b, 𝓑.s b ∈ O.1 := by
    intro O hO b
    exact mul_mem (pow_mem (hmem O hO _ (Or.inl rfl)) _)
      (hmem O hO _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩))))
  set r : W' → (𝓑.v185394 → F) := fun c b => v080867 (σ c.1) (𝓑.s b)
  have w477261 : Submodule.span F (Set.range r) = ⊤ := by
    by_contra w713276
    obtain ⟨φ, w018247, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 w713276)
    set c : 𝓑.v185394 → F := fun b => φ (fun j => if b = j then 1 else 0)
    have hφ : ∀ v, φ v = ∑ b, c b * v b := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [c, smul_eq_mul, mul_comm]
    have hc : c ≠ 0 := by
      intro h0
      apply w018247
      ext v
      simp [hφ, h0]
    have hz : σ '' W' ⊆ {O : v566686 F K | v080867 O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0} := by
      rintro _ ⟨w, hw, rfl⟩
      have h0 : φ (r ⟨w, hw⟩) = 0 := hle (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
      rw [hφ] at h0
      change v080867 (σ w) (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0
      rw [w736754 w403742 _ _ _ _ fun b _ => w866345 _ (hσ w hw).1 b]
      exact h0
    have hinj : Set.InjOn σ W' := by
      intro a ha b hb hab
      rw [← (hσ a ha).2, ← (hσ b hb).2, hab]
    have h1 := (Set.encard_le_encard hz).trans (w536397 w875129 w188411 hS c hc)
    rw [hinj.encard_image, w066006] at h1
    have : G ((g₂ + 2) ^ 2) + 1 ≤ G ((g₂ + 2) ^ 2) := by exact_mod_cast h1
    omega
  obtain ⟨κ, a, ha, w172302, hli⟩ := exists_linearIndependent' F r
  have : Finite W' := w960931.to_subtype
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let w310691 := Module.Basis.mk hli (by rw [w172302, w477261])
  have w826264 : Fintype.card κ = Fintype.card 𝓑.v185394 := by
    rw [← Module.finrank_eq_card_basis w310691, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ 𝓑.v185394 := Fintype.equivOfCardEq w826264
  refine ⟨fun j => σ (a (e.symm j)).1, fun j => (hσ _ (a (e.symm j)).2).1, ?_, fun j => w671896 _
      (hσ _ (a (e.symm j)).2).1, ?_⟩
  · intro i j hij
    simp only at hij
    rw [(hσ _ (a (e.symm i)).2).2, (hσ _ (a (e.symm j)).2).2] at hij
    exact e.symm.injective (ha (Subtype.ext hij))
  · have hrows : LinearIndependent F (Matrix.of fun j b => v080867 (σ (a (e.symm j)).1) (𝓑.s b)).row
        :=
      hli.comp e.symm e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp
        hrows)).ne_zero

end Points

end w387988.w897473.w683752
