module
public import P.M38282

@[expose] public section

noncomputable section

namespace w387988.w897473

open Finset

namespace w925944

section w991617

variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : w645814 R M)

theorem v824598 {a : R} {α α' : M → ℤ} {ρ ρ' : ℝ} (h : a ∈ S.V α ρ) (hα : α = α') (hρ : ρ ≤ ρ') :
    a ∈ S.V α' ρ' :=
  hα ▸ S.mono α ρ ρ' hρ h

theorem w821464 {a : R} (h : a ∈ S.V 0 0) (m : ℕ) : a ^ m ∈ S.V 0 0 := by
  induction m with
  | zero => simpa using S.one_mem
  | succ m ih => simpa [pow_succ] using S.mul_mem 0 0 0 0 _ _ ih h

end w991617

section Poly

variable {A M J : Type} [CommRing A] [Algebra ℚ A] {S : w645814 A M} {wt : J → M → ℤ}
  {S' : w645814 (MvPolynomial J A) M}

theorem w290570 (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : MvPolynomial.C x ∈ S'.V α ρ := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with hβ
  · subst hβ
    simpa using h
  · exact zero_mem _

theorem w598701 (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j : J) :
    MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with hβ
  · subst hβ
    simpa using S.one_mem
  · exact zero_mem _

end Poly

section Series

variable {A M : Type} [CommRing A] [Algebra ℚ A] {S : w645814 A M} {s : ℕ}
  {S' : w645814 (PowerSeries A) M}

theorem w719491 (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.v754175 s f α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : PowerSeries.C x ∈ S'.V α ρ := by
  rw [hS']
  intro m
  rw [PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    simpa using h
  · exact zero_mem _

theorem w029454 (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.v754175 s f α ρ) {a : A} (h : a ∈ S.V 0 0) :
    w968657 a ∈ S'.V 0 0 := by
  rw [hS']
  intro m
  rw [w968657, PowerSeries.coeff_mk]
  exact S.mono _ _ _ (by positivity) (Submodule.smul_mem _ _ (w821464 S h m))

theorem w668778 (a : A) : PowerSeries.constantCoeff (w968657 a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, w968657, PowerSeries.coeff_mk]
  simp

end Series

section w725573

variable {B ι J : Type} [CommRing B] [Fintype ι] [DecidableEq ι] [Fintype J]

theorem w550922 (x : B) (Z Z' : Matrix ι ι B) (h : ∀ a b, x ∣ Z a b - Z' a b) : x ∣ Z.det - Z'.det := by
  have e : ∀ y z : B, x ∣ y - z ↔
      Ideal.Quotient.mk (Ideal.span {x}) y = Ideal.Quotient.mk (Ideal.span {x}) z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact (e _ _).1 (h a b)

theorem w202601 (x θ κ : B) (γ δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ)
    (h : ∀ l, ∀ j < n, x ∣ θ * γ l j - κ * δ l j) :
    x ∣ θ ^ Fintype.card ι * (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j).det -
      κ ^ Fintype.card ι * (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det := by
  rw [← Matrix.det_smul, ← Matrix.det_smul]
  apply w550922
  intro a b
  have hsum : ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b =
      θ * ∑ l, ∑ j ∈ range n, γ l j * W l j a b - κ * ∑ l, ∑ j ∈ range n, δ l j * W l j a b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul, mul_assoc]
  have w023342 : (θ • (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j)) a b -
      (κ • (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j)) a b =
      ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b := by
    rw [hsum]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
    ring
  rw [w023342]
  exact Finset.dvd_sum fun l _ => Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (h l j (Finset.mem_range.1 hj)) _

theorem w736178 (θ : PowerSeries B) (δ : J → ℕ → PowerSeries B)
    (W : J → ℕ → Matrix ι ι (PowerSeries B)) (n : ℕ) (hθ : PowerSeries.constantCoeff θ = 1)
    (hδ : ∀ l, ∀ j < n, PowerSeries.constantCoeff (δ l j) = 0) :
    PowerSeries.constantCoeff (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det = 1 := by
  have w428092 : (PowerSeries.constantCoeff (R := B)).mapMatrix
      (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j) = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, map_add, map_mul, map_sum, hθ, one_mul]
    rw [Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j hj => by
      rw [hδ l j (Finset.mem_range.1 hj), zero_mul], add_zero]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [RingHom.map_det, w428092, Matrix.det_one]

end w725573

section Quotient

variable {B : Type} [CommRing B]

theorem w784622 (x : B) {K Θ N₀ w391937 c E₀ w675579 T₀ w890974 f w752891 w965044 w821045 w236533 : B} (hK : IsUnit K) (hN : IsUnit N₀)
    (h₁ : x ∣ w391937 * w752891 - w675579 * w890974) (h₂ : x ∣ N₀ * w965044 - E₀ * T₀) (h₃ : x ∣ Θ * w752891 - K * w821045)
    (h₄ : x ∣ Θ * w965044 - K * w236533) (h₅ : w890974 = f * T₀) (h₆ : w391937 = c * N₀) :
    x ∣ w675579 * w236533 * f - c * w821045 * E₀ := by
  set π := Ideal.Quotient.mk (Ideal.span {x})
  have e : ∀ y z : B, x ∣ y - z ↔ π y = π z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e] at h₁ h₂ h₃ h₄ ⊢
  have hu : IsUnit (π K * π N₀) := (hK.map π).mul (hN.map π)
  apply_fun π at h₅ h₆
  simp only [map_mul] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  apply hu.mul_left_cancel
  linear_combination (-(π w675579 * π f * π N₀)) * h₄ + (π Θ * π w675579 * π f) * h₂ - (π Θ * π w675579 * π E₀) * h₅ -
    (π Θ * π E₀) * h₁ + (π E₀ * π w391937) * h₃ + (π E₀ * π K * π w821045) * h₆

end Quotient

theorem w835024 (w437969 : w709938) {B M ι J : Type} [CommRing B] [Algebra ℚ B] [Fintype ι] [DecidableEq ι]
    [Fintype J] (S : w645814 B M) (θ : B) (δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ) (r : ℝ)
    (wt : J → ℕ → M → ℤ) (hθ : θ ∈ S.V 0 r) (hδ : ∀ l, ∀ j < n, δ l j ∈ S.V (-wt l j) r)
    (hW : ∀ l j a b, W l j a b ∈ S.V (wt l j) 3) :
    (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det ∈ S.V 0 (Fintype.card ι * (r + 3)) := by
  have w023342 : ∀ a b, (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j) a b ∈ S.V 0 (r + 3) := by
    intro a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine add_mem ?_ (sum_mem fun l _ => sum_mem fun j hj => ?_)
    · have h₁ : (1 : Matrix ι ι B) a b ∈ S.V 0 0 := by
        rw [Matrix.one_apply]
        split_ifs
        · exact S.one_mem
        · exact zero_mem _
      exact v824598 S (S.mul_mem _ _ _ _ _ _ hθ h₁) (by simp) (by norm_num)
    · exact v824598 S (S.mul_mem _ _ _ _ _ _ (hδ l j (mem_range.1 hj)) (hW l j a b)) (by simp) le_rfl
  have h := w437969 B M S ι _ 0 0 (fun _ => r + 3) 0 fun a b => v824598 S (w023342 a b) (by simp) (by simp)
  exact v824598 S h (by simp) (le_of_eq (by simp; ring))

end w925944

open w925944 in
theorem w038626 : w925944 := by
  classical
  intro w707272 w164660 w437969 w133031 w511009 w702120 w626674 k K _ _ _ _ hK 𝓑 ι M _ _ _ P p
  obtain ⟨Γ, A, W, κ, γ, χ, hB, w157548, hsize⟩ := w707272 k K hK 𝓑 ι M P p (Fintype.card 𝓑.v185394)
  obtain ⟨⟨T, hT, -⟩, -⟩ := w164660 k K 𝓑 ι P
  have hmul : ∀ x y : P.L, w929602 P p (x * y) = w929602 P p x * w929602 P p y := by
    have w146135 : ∀ x, w929602 P p x = PowerSeries.map (MvPolynomial.aeval fun a =>
        ∑ j, MvPolynomial.C (v821038 P (.inr (p j)) a) * MvPolynomial.X j).toRingHom (T x) := by
      intro x
      ext m
      simp [w929602, w578634, PowerSeries.coeff_map, hT]
    intro x y
    rw [w146135, w146135, w146135, map_mul, map_mul]
  have ht : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have hN₀ : v597120 P 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [Nat.cast_zero, zero_sub, neg_ne_zero, map_ne_zero]
    exact ht
  have hκ : IsUnit κ := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hB.const]; exact isUnit_one)
  have w730233 : ∀ l j, PowerSeries.constantCoeff (γ l j) = 0 := by
    intro l j
    obtain ⟨q, hq⟩ := hB.principal 1 l j
    have hT₀ : PowerSeries.constantCoeff
        (w827274 (MvPolynomial.X l : MvPolynomial M P.L) (j + 1 + 0)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, w827274, PowerSeries.coeff_monomial]
      simp
    have h := congrArg PowerSeries.constantCoeff hq
    rw [Finset.sum_range_one, map_sub, map_mul, hT₀, mul_zero, sub_zero, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow one_ne_zero, zero_mul] at h
    exact h
  refine ⟨Γ ∪ (range (Fintype.card 𝓑.v185394 + 1)).image fun e => v597120 P e / v597120 P 0, fun η hη => ?_⟩
  set s : ℕ := ⌈8 / η⌉₊ + 1 with hs
  set c : ℝ := 1 + (𝓑.m + 1) * (Fintype.card M * 9 * s + 3) with hc
  refine ⟨⌈4 * c / η⌉₊, fun e he D hD S hS => ?_⟩
  have w031514 : w561820 P p Γ S :=
    ⟨fun g hg => hS.w353121 g (Finset.mem_union_left _ hg), hS.w628129, hS.diff⟩
  obtain ⟨hA, hW⟩ := hsize S w031514
  obtain ⟨S', hS'⟩ := w133031 P.L M S M fun i => Pi.single i 1
  obtain ⟨S'', hS''⟩ := w511009 (MvPolynomial M P.L) M S' s
  have hX : ∀ i, MvPolynomial.X i ∈ S'.V (Pi.single i (-1)) 0 := fun i => by
    simpa [Pi.single_neg] using w598701 hS' i
  obtain ⟨θ, δ, hθ₀, hθs, hδ⟩ := w702120 (MvPolynomial M P.L) M S' MvPolynomial.X
    (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ 3 s (2 * D) (Nat.succ_pos _) hB hX
    (fun l k i j => w290570 hS' (v824598 S (hA l k i j) rfl (by norm_num)))
  have hθ : θ ∈ S''.V 0 (Fintype.card M * 9 * s) :=
    (hS'' _ _ _).2 fun m => v824598 S' (hθs m) rfl (le_of_eq (by push_cast; ring))
  have w006139 : ∀ l, ∀ j < 2 * D, δ l j ∈ S''.V (-Pi.single l ((j : ℤ) + 1)) (Fintype.card M * 9 * s) :=
    fun l j hj => (hS'' _ _ _).2 fun m =>
      v824598 S' ((hδ l j hj).1 m) (by rw [← Pi.single_neg]) (le_of_eq (by push_cast; ring))
  have hδ₀ : ∀ l, ∀ j < 2 * D, PowerSeries.constantCoeff (δ l j) = 0 := by
    intro l j hj
    obtain ⟨q, hq⟩ := (hδ l j hj).2
    have h := congrArg PowerSeries.constantCoeff hq
    rw [map_sub, map_mul, map_mul, hθ₀, w730233, hB.const, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul] at h
    linear_combination -h
  have w557112 : ∀ e' ≤ Fintype.card 𝓑.v185394, (θ • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) _) +
      ∑ l, ∑ j ∈ range (2 * D), δ l j • (W e' l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det ∈
      S''.V 0 ((𝓑.m + 1) * (Fintype.card M * 9 * s + 3)) := fun e' w681963 =>
    v824598 S'' (w835024 w437969 S'' θ δ _ (2 * D) _ (fun l j => Pi.single l ((j : ℤ) + 1)) hθ w006139
      fun l j a b => by simpa using w719491 hS'' (w290570 hS' (hW e' w681963 l j a b))) rfl
      (le_of_eq (by simp))
  have w354342 : ∀ e' : ℕ, w968657 (∑ i, MvPolynomial.C (((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹) *
      MvPolynomial.X i) ∈ S''.V 0 0 := by
    intro e'
    refine w029454 hS'' (sum_mem fun i _ => ?_)
    have hinv : ((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 := by
      have hmem : (e' : P.L) - P.x (.inr (p i)) 𝓑.t ∈ P.v121055 (insert (.inr (p i)) (Set.range Sum.inl)) :=
        sub_mem (natCast_mem _ e') (IntermediateField.subset_adjoin _ _
          (Set.mem_biUnion (Set.mem_insert _ _) ⟨𝓑.t, rfl⟩))
      have h := neg_mem (hS.w628129 i _ hmem)
      rw [map_sub, Derivation.map_natCast, P.w981607] at h
      simp only [↓reduceIte, 𝓑.w308399, map_one] at h
      convert h using 1
      ring
    exact v824598 S' (S'.mul_mem _ _ _ _ _ _ (w290570 hS' hinv) (hX i))
      (by rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]) (by norm_num)
  have hφ : v597120 P e / v597120 P 0 ∈ S.V 0 1 :=
    hS.w353121 _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le he))))
  have hP := S''.mul_mem _ _ _ _ _ _ (S''.mul_mem _ _ _ _ _ _ (w719491 hS'' (w290570 hS' hφ))
    (w557112 e he)) (w354342 0)
  have hQ := S''.mul_mem _ _ _ _ _ _ (w354342 e) (w557112 0 (Nat.zero_le _))
  have w070485 : IsUnit (PowerSeries.C (MvPolynomial.C (v597120 P 0)) : PowerSeries (MvPolynomial M P.L)) :=
    ((isUnit_iff_ne_zero.2 hN₀).map _).map _
  have key := w784622 _ (hκ.pow _) w070485 (w157548 e (2 * D)) (w157548 0 (2 * D))
    (w202601 _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (w202601 _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (by rw [← hmul, div_mul_cancel₀ _ hN₀])
    (by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hN₀])
  have H := w626674 (MvPolynomial M P.L) M S' s D c _ _ _
    (by rw [map_mul, w668778, w736178 _ _ _ _ hθ₀ hδ₀, one_mul]) key
    ((hS'' _ _ _).1 (v824598 S'' hP (by simp) (le_of_eq (by simp [hc]))))
    ((hS'' _ _ _).1 (v824598 S'' hQ (by simp) (by simp [hc])))
  rw [← hS']
  have hH : w578634 (fun i => v821038 P (.inr (p i))) (w470916 P e D) =
      w167561 (fun m => PowerSeries.coeff m (w929602 P p (v597120 P e / v597120 P 0))) D := by
    rw [w470916, w167561, w167561, w578634, AlgHom.map_det]
    congr 1
    ext i j
    simp [w929602, w578634]
  rw [hH]
  refine v824598 S' H rfl ?_
  have w735523 : 8 / η < s := by
    rw [hs]
    push_cast
    linarith [Nat.le_ceil (8 / η)]
  have w428549 : 8 < η * s := by rwa [div_lt_iff₀ hη, mul_comm] at w735523
  have w741553 : 4 * c ≤ η * D := by rw [← div_le_iff₀' hη]; exact Nat.ceil_le.1 hD
  have w533691 : (0 : ℝ) < s := by positivity
  have w341762 : (0 : ℝ) ≤ D := by positivity
  have h₁ : 2 * D * c ≤ η * D ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left w741553 w341762]
  have h₂ : 2 * D * (2 * D / s) ≤ η * D ^ 2 / 2 := by
    rw [show (2 : ℝ) * D * (2 * D / s) = 4 * D ^ 2 / s by ring, div_le_iff₀ w533691]
    nlinarith [mul_le_mul_of_nonneg_right w428549.le (sq_nonneg (D : ℝ))]
  rw [mul_add]
  linarith

end w387988.w897473
