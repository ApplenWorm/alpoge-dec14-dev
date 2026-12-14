import P.M28434
import P.M60088
import P.M83435

open scoped Kronecker
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Matrix w377954

namespace w839457

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem w386806 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝓞 𝔽) :
    w837720 K (v110816 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ w570371 ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [v110816, w837720, w570371, Matrix.one_apply]
  · simp [v110816, w837720, w570371, Matrix.one_apply, h]

theorem w017457 {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : v110816 b (v341367 t) = w837720 ℚ (v110816 ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [v110816, v341367, w837720, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem w479260 {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem w980800 {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P] (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : w846064 P ω τ f * w570371 (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * w846064 P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [w846064, w570371, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, w479260 ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end w839457

open w839457 in
theorem w771520 : w417017 := by
  intro hprime w890153 A 𝔽 _ _ ω E w613992 π ι _ S
  classical
  obtain ⟨P, w836062⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* w637941 P := Pair.v163401 ⟨P, w836062⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 w836062
  obtain ⟨f, w029106, hf⟩ := w245967 (P : ℕ) τ
  obtain ⟨a, b, ha0, w055743, w035608, hva, hvb, w642806⟩ := w227112 (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := w657483 (P : ℕ) ω τ hf w642806
  set V := w846064 (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (v341367 (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : v341367 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [v341367, h]
    rw [e, w744018, v834731]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (v341367 (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : v341367 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [v341367, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, w744018, v834731, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have w208937 : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map (w837720 ℚ (v110816 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (v341367 (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, w017457 ω E.b_eq]
  have hstab : ∀ c, v240138 X (w570371 ω c) := by
    intro c
    rw [v240138, ← w386806]
    refine (A.w738573 P _ _).1.trans ?_
    rw [w208937]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have w574736 : ∀ c : 𝓞 𝔽, c ≠ 0 → w322504.w553964 X - w322504.w553964 (X.map ((1 : Matrix ι ι (w637941 P)) ⊗ₖ w570371 ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * w322504.w553964 S := by
    intro c hc
    have h2 := (A.w738573 P (v110816 ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [w208937, smul_eq c hc, w386806] at h2
    have hidx := w890153 A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (w637941 P)) ⊗ₖ w570371 ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * w322504.w553964 S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X) (B := X.map ((1 : Matrix ι ι (w637941 P)) ⊗ₖ w570371 ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : w322504.w553964 X = ((A.res P).M.rel X (X.map ((1 : Matrix ι ι (w637941 P)) ⊗ₖ w570371 ω c))).toReal +
        w322504.w553964 (X.map ((1 : Matrix ι ι (w637941 P)) ⊗ₖ w570371 ω c)) := by
      rw [w322504.w553964, hsplit, ENNReal.toReal_add (w322504.w306537 _ _) (w322504.w306537 _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * w322504.w553964 S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have w513451 : w322504.w553964 X = (finrank ℚ 𝔽 : ℝ) * w322504.w553964 S := by
    rw [hX, A.w884336, E.st.w553964, Fintype.card_fin]
  have w660569 : 0 ≤ w322504.w553964 S := ENNReal.toReal_nonneg
  have w908846 : ∀ i : ℕ, w322504.w553964 (X.map (w264314 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      w322504.w553964 (X.map (w306335 ω ⟨P, w836062⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [w264314, w306335, hτ]
    | succ i ih =>
      rw [← ih, ← w613992 P (w264314 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [w264314, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := w322504.w553964 (X.map (w306335 ω ⟨P, w836062⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (w175341 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (w175341 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := w284838 (w570371 (K := w637941 P) ω) V (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (w980800 ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, w322504.w553964 (X.map (w264314 ι (V i))) = L := fun i => w908846 i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have w814983 : V * w570371 (K := w637941 P) ω a = 0 := by
    rw [hV, w980800, w035608]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have w974735 := w476113 V X w814983 (hstab a)
  have hca := w574736 a ha0
  have w800715 := w135129 X C V hC
  have hcb := w574736 b w055743
  have w544177 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have w649318 : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast w029106
  show w322504.w553964 (X.map (w306335 ω ⟨P, w836062⟩ ι)) = w322504.w553964 S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * w322504.w553964 S := by nlinarith
  have h2 : (f : ℝ) * w322504.w553964 S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end w439130.w906888
