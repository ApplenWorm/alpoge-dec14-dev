module
public import P.M12944
public import P.M00670

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial

namespace w034838

private lemma coeff_add' {R : Type} [CommRing R] {c : ℕ} (F G : MvPolynomial (Fin c) R)
    (α : Fin c →₀ ℕ) : (F + G).coeff α = F.coeff α + G.coeff α := by
  simp

section Small

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {c : ℕ}

private def v721114 (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, O.valuation (F.coeff α) < 1

private def Integral (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, F.coeff α ∈ O

private lemma w332805 {ι : Type} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, O.valuation (f i) < 1) :
    O.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Valuation.map_add_lt _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma v436379 {F G : MvPolynomial (Fin c) Ω} (hF : v721114 O F) (hG : v721114 O G) :
    v721114 O (F + G) := fun α => by
  have : (F + G).coeff α = F.coeff α + G.coeff α := by simp
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (hG α)

private lemma v441871 {F G : MvPolynomial (Fin c) Ω} (hF : v721114 O F) (hG : v721114 O G) :
    v721114 O (F - G) := fun α => by
  have : (F - G).coeff α = F.coeff α + -G.coeff α := by simp [sub_eq_add_neg]
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (by rw [Valuation.map_neg]; exact hG α)

private lemma v504964 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial (Fin c) Ω)
    (h : ∀ i ∈ s, v721114 O (F i)) : v721114 O (∑ i ∈ s, F i) := fun α => by
  rw [coeff_sum]
  exact w332805 O _ _ fun i hi => h i hi α

private lemma v571768 {F G : MvPolynomial (Fin c) Ω} (hF : v721114 O F) (hG : Integral O G) :
    v721114 O (F * G) := fun α => by
  classical
  rw [coeff_mul]
  refine w332805 O _ _ fun x _ => ?_
  rw [mul_comm]
  exact w986015 O ((O.valuation_le_one_iff _).2 (hG _)) (hF _)

private lemma v553281 (G : MvPolynomial (Fin c) O) : Integral O (map O.subtype G) :=
    fun α => by
  rw [coeff_map]
  exact (G.coeff α).2

private lemma w023006 (b₀ : Ω) (b : Fin c → Ω) (h₀ : O.valuation b₀ < 1)
    (hb : ∀ j, O.valuation (b j) < 1) : v721114 O (w651751 b₀ b) := by
  classical
  refine v436379 O (fun α => ?_) (v504964 O _ _ fun j _ α => ?_)
  · rw [coeff_C]
    split_ifs
    · exact h₀
    · simp
  · rw [coeff_C_mul, mul_comm]
    refine w986015 O ?_ (hb j)
    rw [X, coeff_monomial]
    split_ifs <;> simp

private lemma w934933 (G : MvPolynomial (Fin c) O) (h : v721114 O (map O.subtype G)) :
    map (IsLocalRing.residue O) G = 0 := by
  ext α
  rw [coeff_map, show (0 : MvPolynomial (Fin c) (IsLocalRing.ResidueField O)).coeff α = 0 by simp]
  have := h α
  rw [coeff_map] at this
  exact (w881959 O _).1 this

end Small

private lemma w179873 {Ω : Type} [Field Ω] {c : ℕ} (s : Fin c → Ω) (F : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) :
    (aeval (fun j => C (s j) * X j) F).coeff α = (∏ j, s j ^ α j) * F.coeff α := by
  classical
  refine MvPolynomial.induction_on' F (fun β x => ?_) (fun p q hp hq => ?_)
  · have h : aeval (fun j => C (s j) * X j) (monomial β x) = monomial β ((∏ j, s j ^ β j) * x) := by
      rw [aeval_monomial, monomial_eq, algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [← map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hβ
    · subst hβ; rfl
    · simp
  · rw [map_add, coeff_add', coeff_add', hp, hq, mul_add]

private lemma w244718 {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {n c : ℕ}
    (S : Finset (Fin n))
    (j₀ : Fin c) (w342743 : Fin n → O) (w517334 w460306 : Fin n → Fin c → O) (w373428 : Fin c → O)
    (w611545 : map (IsLocalRing.residue O) (∑ l, w651751 0 (fun j => w517334 l j * w460306 l j) *
      ∏ k ∈ Finset.univ.erase l, w651751 (w342743 k) (w517334 k)) = 0)
    (hκ : O.valuation (w373428 j₀ : Ω) = 1)
    (w898539 : ∀ l ∈ S, w342743 l = 1 ∧ ∀ j, O.valuation ((w517334 l j : Ω) - w373428 j) < 1)
    (hTm : ∀ l ∉ S, (w342743 l = 1 ∧ ¬ ∀ j, O.valuation ((w517334 l j : Ω) - w373428 j) < 1) ∨
      (O.valuation (w342743 l : Ω) < 1 ∧ ∃ j, w517334 l j = -1)) :
    O.valuation (∑ l ∈ S, (w460306 l j₀ : Ω)) < 1 := by
  have hres : ∀ x y : O, IsLocalRing.residue O x = IsLocalRing.residue O y ↔
      O.valuation ((x : Ω) - y) < 1 := fun x y => by
    rw [← sub_eq_zero, ← map_sub, ← w881959]
    exact Iff.rfl
  have hκ' : IsLocalRing.residue O (w373428 j₀) ≠ 0 := fun h => by
    have h1 := (w881959 O _).2 h
    rw [hκ] at h1
    exact lt_irrefl _ h1
  have hS' : ∀ l ∈ S, map (IsLocalRing.residue O) (w651751 (w342743 l) (w517334 l)) =
      w651751 1 (fun j => IsLocalRing.residue O (w373428 j)) := fun l hl => by
    rw [w049934, (w898539 l hl).1, map_one]
    congr 1
    funext j
    exact (hres _ _).2 ((w898539 l hl).2 j)
  have hT' : ∀ l ∉ S, ∃ b₀ b, map (IsLocalRing.residue O) (w651751 (w342743 l) (w517334 l)) = w651751 b₀ b ∧
      ¬ ∀ j, b j = b₀ * IsLocalRing.residue O (w373428 j) := by
    intro l hl
    refine ⟨IsLocalRing.residue O (w342743 l), fun j => IsLocalRing.residue O (w517334 l j), w049934 _ _ _,
      fun w264725 => ?_⟩
    rcases hTm l hl with ⟨h1, h2⟩ | ⟨h1, w874362, h2⟩
    · refine h2 fun j => ?_
      have h3 := w264725 j
      rw [h1, map_one, one_mul] at h3
      exact (hres _ _).1 h3
    · have h3 := w264725 w874362
      rw [(w881959 O _).1 h1, zero_mul] at h3
      dsimp only at h3
      rw [h2, map_neg, map_one, neg_eq_zero] at h3
      exact one_ne_zero h3
  have hsum : ∑ l, w651751 0 (fun j => IsLocalRing.residue O (w517334 l j * w460306 l j)) *
      ∏ k ∈ Finset.univ.erase l, map (IsLocalRing.residue O) (w651751 (w342743 k) (w517334 k)) = 0 := by
    rw [← w611545, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_prod, w049934, map_zero]
  have key := w176919 (fun l => map (IsLocalRing.residue O) (w651751 (w342743 l) (w517334 l)))
    (fun l j => IsLocalRing.residue O (w517334 l j * w460306 l j)) S _ j₀ hκ' hS' hT' hsum
  have w415429 : IsLocalRing.residue O (w373428 j₀) * IsLocalRing.residue O (∑ l ∈ S, w460306 l j₀) = 0 := by
    rw [← key, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, (hres _ _).2 ((w898539 l hl).2 j₀)]
  have h := (w881959 O _).2 ((mul_eq_zero.1 w415429).resolve_left hκ')
  rwa [show ((∑ l ∈ S, w460306 l j₀ : O) : Ω) = ∑ l ∈ S, (w460306 l j₀ : Ω) from map_sum O.subtype _ _] at h

section Main

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : v413650 O N)
  (D : Derivation ℚ Ω Ω)

private lemma w518666 {n c : ℕ} (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c)
    (S : Finset (Fin n))
    (hp : ∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O)
    (hr : ∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) (hi : O.valuation (p i j₀ / r j₀) = 1)
    (w752278 : ∀ α, 𝒲.w623087 D ((∏ l, (1 - ∑ j, X j * C (p l j)) : MvPolynomial (Fin c) Ω).coeff α))
    (hS : ∀ l, l ∈ S ↔ ∀ j, O.valuation ((p l j - p i j) / r j) < 1) :
    O.valuation (∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1 := by
  classical
  have hr0 : ∀ j, r j ≠ 0 := fun j => w960875 𝒲 (hr j).1
  have w889340 : ∀ j, (r j)⁻¹ ∈ 𝒲.H := fun j => (w369519 𝒲 (hr j).1).1
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin c → Ω, q = fun l j => p l j * (r j)⁻¹ := ⟨_, rfl⟩
  have hqv : ∀ l j, q l j = p l j * (r j)⁻¹ := fun l j => by rw [hq]
  have w751579 : ∀ j, q i j ∈ O := fun j => by rw [hqv, ← div_eq_mul_inv]; exact (hr j).2
  have w006533 : ∀ l j, p l j ≠ 0 → q l j ∈ 𝒲.H := fun l j h => by
    rw [hqv]; exact (w787001 𝒲 ((hp l j).resolve_left h).1 (w889340 j)).1
  have w641307 : ∀ l ∈ S, ∀ j, O.valuation (q l j - q i j) < 1 := fun l hl j => by
    have := (hS l).1 hl j
    rwa [div_eq_mul_inv, sub_mul, ← hqv, ← hqv] at this
  have w799368 : ∀ l ∈ S, ∀ j, q l j ∈ O := fun l hl j => by
    have h1 : q l j - q i j ∈ O := (O.valuation_le_one_iff _).1 (w641307 l hl j).le
    simpa using O.add_mem _ _ h1 (w751579 j)
  have w605702 : ∀ l, ∃ μ : Ω, μ ∈ 𝒲.H ∧ μ⁻¹ ∈ O ∧ (∀ j, q l j * μ⁻¹ ∈ O) ∧
      ((∀ j, q l j ∈ O) → μ = 1) ∧ (μ = 1 ∨ O.valuation μ⁻¹ < 1 ∧ ∃ j, q l j * μ⁻¹ = 1) := by
    intro l
    by_cases h : ∀ j, q l j ∈ O
    · exact ⟨1, (one_mem' 𝒲).1, by simp, fun j => by simpa using h j,
        fun _ => rfl, Or.inl rfl⟩
    · push Not at h
      obtain ⟨j₁, hj₁⟩ := h
      obtain ⟨w874362, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (q l j))
        ⟨j₁, Finset.mem_univ _⟩
      have h1 : 1 < O.valuation (q l j₁) := not_le.1 fun h' => hj₁ ((O.valuation_le_one_iff _).1 h')
      have hgt : 1 < O.valuation (q l w874362) := lt_of_lt_of_le h1 (hjm j₁ (Finset.mem_univ _))
      have w713276 : q l w874362 ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; simp at hgt
      have hp0 : p l w874362 ≠ 0 := fun h0 => w713276 (by rw [hqv, h0, zero_mul])
      have hpos : 0 < O.valuation (q l w874362) := lt_trans zero_lt_one hgt
      refine ⟨q l w874362, w006533 l w874362 hp0, (O.valuation_le_one_iff _).1 ?_,
        fun j => (O.valuation_le_one_iff _).1 ?_, fun h' => absurd (h' j₁) hj₁,
        Or.inr ⟨?_, w874362, mul_inv_cancel₀ w713276⟩⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      · rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact (div_le_one₀ hpos).2 (hjm j (Finset.mem_univ _))
      · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  choose lam w097829 w010523 w733457 w585435 w761949 using w605702
  have w740422 : ∀ l, lam l ≠ 0 := fun l => w960875 𝒲 (w097829 l)
  have w459687 : ∀ l ∈ S, lam l = 1 := fun l hl => w585435 l (w799368 l hl)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin c → Ω,
      a = fun l j => if p l j = 0 then 0 else D (p l j) / p l j - 𝒲.ch (p l j) := ⟨_, rfl⟩
  have w278159 : ∀ l j, a l j ∈ O := fun l j => by
    rw [ha]
    dsimp only
    split_ifs with h
    · exact O.zero_mem
    · exact sub_mem ((hp l j).resolve_left h).2 (𝒲.integral _ ((hp l j).resolve_left h).1)
  obtain ⟨w128421, w917417⟩ : ∃ w128421 : Fin n → Fin c → Ω, w128421 = fun l j => -(q l j * (lam l)⁻¹) := ⟨_, rfl⟩
  have w895482 : ∀ l j, w128421 l j = -(q l j * (lam l)⁻¹) := fun l j => by rw [w917417]
  have w235137 : ∀ l j, w128421 l j ∈ O := fun l j => by rw [w895482]; exact O.neg_mem _ (w733457 l j)
  let w856118 : Fin n → MvPolynomial (Fin c) O :=
    fun l => w651751 ⟨(lam l)⁻¹, w010523 l⟩ (fun j => ⟨w128421 l j, w235137 l j⟩)
  let w839784 : Fin n → MvPolynomial (Fin c) O :=
    fun l => w651751 0 (fun j => ⟨w128421 l j, w235137 l j⟩ * ⟨a l j, w278159 l j⟩)
  have w220796 : ∀ l, map O.subtype (w856118 l) = w651751 (lam l)⁻¹ (w128421 l) := fun l => by
    simp only [w856118, w049934]; rfl
  have w236949 : ∀ l, map O.subtype (w839784 l) = w651751 0 (fun j => w128421 l j * a l j) := fun l => by
    simp only [w839784, w049934, map_zero, map_mul]; rfl
  have w321595 : ∀ s : Finset (Fin n), Integral O (∏ k ∈ s, w651751 (lam k)⁻¹ (w128421 k)) := fun s => by
    have : ∏ k ∈ s, w651751 (lam k)⁻¹ (w128421 k) = map O.subtype (∏ k ∈ s, w856118 k) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun k _ => (w220796 k).symm
    rw [this]; exact v553281 O _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin c → Ω, ρ = fun j => D (r j) / r j - 𝒲.ch (r j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → Ω, κ = fun l => D (lam l) / lam l - 𝒲.ch (lam l) := ⟨_, rfl⟩
  have hA : ∀ l, v721114 O (v224228 D ρ (w651751 (lam l)⁻¹ (w128421 l)) +
      C (κ l) * w651751 (lam l)⁻¹ (w128421 l) -
      w651751 0 (fun j => w128421 l j * a l j)) := by
    intro l
    rw [w571693, w011815]
    refine w023006 O _ _ ?_ fun j => ?_
    · have w490991 := w369519 𝒲 (w097829 l)
      have e : D (lam l)⁻¹ + κ l * (lam l)⁻¹ - 0 = (lam l)⁻¹ * ((-w545476 𝒲 (lam l) : O) : Ω) := by
        rw [hκ]
        push_cast
        rw [w660819 𝒲 (w097829 l), Derivation.leibniz_inv, smul_eq_mul]
        field_simp [w740422 l]
        ring
      rw [e]
      refine w300224 𝒲 (w010523 l) w490991.1 _ ?_
      rw [map_neg, w490991.2]
      rfl
    · by_cases h0 : p l j = 0
      · have w055743 : w128421 l j = 0 := by rw [w895482, hqv, h0]; simp
        simp [w055743]
      · have w487474 := ((hp l j).resolve_left h0).1
        have h1 := w787001 𝒲 w487474 (w369519 𝒲 (hr j).1).1
        have h2 := w787001 𝒲 h1.1 (w369519 𝒲 (w097829 l)).1
        have h3 := w787001 𝒲 (w018347 𝒲).1 h2.1
        have hbe : w128421 l j = -1 * (p l j * (r j)⁻¹ * (lam l)⁻¹) := by rw [w895482, hqv]; ring
        have w657158 : w128421 l j ∈ 𝒲.H ∧
            w143361 𝒲 (w128421 l j) =
              w143361 𝒲 (p l j) - w143361 𝒲 (r j) - w143361 𝒲 (lam l) := by
          rw [hbe]
          refine ⟨h3.1, ?_⟩
          rw [h3.2, h2.2, h1.2, (w018347 𝒲).2, (w369519 𝒲 (hr j).1).2,
            (w369519 𝒲 (w097829 l)).2]
          ring
        have e : D (w128421 l j) + ρ j * w128421 l j + κ l * w128421 l j - w128421 l j * a l j =
            w128421 l j * ((w545476 𝒲 (p l j) - w545476 𝒲 (r j) - w545476 𝒲 (lam l) : O) : Ω) := by
          push_cast
          rw [w660819 𝒲 w487474, w660819 𝒲 (hr j).1, w660819 𝒲 (w097829 l), hbe, hρ, hκ, ha]
          simp only [h0, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv,
            Derivation.leibniz_inv]
          simp only [smul_eq_mul, map_neg, Derivation.map_one_eq_zero]
          field_simp [h0, hr0 j, w740422 l]
          ring
        rw [e]
        refine w300224 𝒲 (w235137 l j) w657158.1 _ ?_
        rw [map_sub, map_sub, w657158.2]
        rfl
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin c) Ω, P = ∏ l, (1 - ∑ j, X j * C (p l j)) := ⟨_, rfl⟩
  have w472240 : ∀ l, w651751 (lam l)⁻¹ (w128421 l) =
      C (lam l)⁻¹ * aeval (fun j => C (r j)⁻¹ * X j) (1 - ∑ j, X j * C (p l j)) := by
    intro l
    rw [map_sub, map_one, map_sum, w651751, mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq, w895482, hqv, map_neg]
    ring
  have hQ : ∏ l, w651751 (lam l)⁻¹ (w128421 l) =
      C (∏ l, (lam l)⁻¹) * aeval (fun j => C (r j)⁻¹ * X j) P := by
    rw [hP, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => w472240 l
  have hB : v721114 O (v224228 D ρ (∏ l, w651751 (lam l)⁻¹ (w128421 l)) +
      C (∑ l, κ l) * ∏ l, w651751 (lam l)⁻¹ (w128421 l)) := by
    intro α
    have w515693 := w321595 Finset.univ α
    have hcoeff : (∏ l, w651751 (lam l)⁻¹ (w128421 l)).coeff α =
        (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) := by
      rw [hQ, coeff_C_mul, w179873]
    rw [coeff_add', w049359, coeff_C_mul, hcoeff]
    rw [hcoeff] at w515693
    have hnα := w752278 α
    rw [← hP] at hnα
    rcases hnα with he | ⟨heH, w009369⟩
    · rw [he]; simp
    have hu := w374372 𝒲 Finset.univ (fun l => (lam l)⁻¹) fun l _ => (w369519 𝒲 (w097829 l)).1
    have hs := w374372 𝒲 Finset.univ (fun j => (r j)⁻¹ ^ α j)
      fun j _ => (w547862 𝒲 (w889340 j) _).1
    have w671154 := w787001 𝒲 hs.1 heH
    have hc := w787001 𝒲 hu.1 w671154.1
    have hu0 := w960875 𝒲 hu.1
    have hs0 := w960875 𝒲 hs.1
    have he0 := w960875 𝒲 heH
    have hc0 := w960875 𝒲 hc.1
    have w575570 : D (∏ l, (lam l)⁻¹) / ∏ l, (lam l)⁻¹ = -∑ l, D (lam l) / lam l := by
      rw [w200656 D _ _ fun l _ => inv_ne_zero (w740422 l), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => w425071 D (w740422 l)
    have hDs : D (∏ j, (r j)⁻¹ ^ α j) / ∏ j, (r j)⁻¹ ^ α j =
        -∑ j, (α j : Ω) * (D (r j) / r j) := by
      rw [w200656 D _ _ fun j _ => pow_ne_zero _ (inv_ne_zero (hr0 j)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w372639 D (inv_ne_zero (hr0 j)), w425071 D (hr0 j)]
      ring
    have w058356 := w001718 D hu0 (mul_ne_zero hs0 he0)
    rw [w001718 D hs0 he0, w575570, hDs] at w058356
    set cc := (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) with hcc
    have w373123 : D cc = cc * (-∑ l, D (lam l) / lam l + (-∑ j, (α j : Ω) * (D (r j) / r j) +
        D (P.coeff α) / P.coeff α)) := by
      rw [← w058356]; field_simp
    have hwt : w818946 ρ α = ∑ j, (α j : Ω) * (D (r j) / r j) - ∑ j, (α j : Ω) * 𝒲.ch (r j) := by
      simp only [w818946, hρ, mul_sub, Finset.sum_sub_distrib]
    have hκs : ∑ l, κ l = ∑ l, D (lam l) / lam l - ∑ l, 𝒲.ch (lam l) := by
      simp only [hκ, Finset.sum_sub_distrib]
    let w186797 : O := w545476 𝒲 (P.coeff α) - ∑ j, (α j : O) * w545476 𝒲 (r j) - ∑ l, w545476 𝒲 (lam l)
    have w132871 : (w186797 : Ω) = 𝒲.ch (P.coeff α) - ∑ j, (α j : Ω) * 𝒲.ch (r j) - ∑ l, 𝒲.ch (lam l) := by
      simp only [w186797]
      push_cast
      rw [w660819 𝒲 heH]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [w660819 𝒲 (hr j).1]
      · exact Finset.sum_congr rfl fun l _ => w660819 𝒲 (w097829 l)
    have e : D cc + w818946 ρ α * cc + (∑ l, κ l) * cc =
        cc * (D (P.coeff α) / P.coeff α - 𝒲.ch (P.coeff α)) + cc * w186797 := by
      rw [w373123, hwt, hκs, w132871]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (w986015 O ((O.valuation_le_one_iff _).2 w515693) w009369) ?_
    refine w300224 𝒲 w515693 hc.1 w186797 ?_
    rw [hc.2, w671154.2, hu.2, hs.2]
    simp only [w186797, map_sub, map_sum, map_mul, map_natCast]
    have h1 : ∑ l, w143361 𝒲 (lam l)⁻¹ = -∑ l, w143361 𝒲 (lam l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => (w369519 𝒲 (w097829 l)).2
    have h2 : ∑ j, w143361 𝒲 ((r j)⁻¹ ^ α j) =
        -∑ j, (α j : IsLocalRing.ResidueField O) * w143361 𝒲 (r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(w547862 𝒲 (w889340 j) _).2, (w369519 𝒲 (hr j).1).2]
      ring
    rw [h1, h2]
    simp only [w143361]
    ring
  have hF : v721114 O (∑ l, w651751 0 (fun j => w128421 l j * a l j) *
      ∏ k ∈ Finset.univ.erase l, w651751 (lam k)⁻¹ (w128421 k)) := by
    have w986545 := w281993 D ρ Finset.univ (fun l => w651751 (lam l)⁻¹ (w128421 l))
    have w923972 : C (∑ l, κ l) * ∏ l, w651751 (lam l)⁻¹ (w128421 l) =
        ∑ l, (C (κ l) * w651751 (lam l)⁻¹ (w128421 l)) *
        ∏ k ∈ Finset.univ.erase l, w651751 (lam k)⁻¹ (w128421 k) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun k => w651751 (lam k)⁻¹ (w128421 k))
          (Finset.mem_univ l)]
    have e : ∑ l, w651751 0 (fun j => w128421 l j * a l j) *
        ∏ k ∈ Finset.univ.erase l, w651751 (lam k)⁻¹ (w128421 k) =
        (v224228 D ρ (∏ l, w651751 (lam l)⁻¹ (w128421 l)) + C (∑ l, κ l) * ∏ l, w651751 (lam l)⁻¹ (w128421 l)) -
        ∑ l, (v224228 D ρ (w651751 (lam l)⁻¹ (w128421 l)) + C (κ l) * w651751 (lam l)⁻¹ (w128421 l) -
          w651751 0 (fun j => w128421 l j * a l j)) *
            ∏ k ∈ Finset.univ.erase l, w651751 (lam k)⁻¹ (w128421 k) := by
      rw [w986545, w923972, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact v441871 O hB (v504964 O _ _ fun l _ => v571768 O (hA l) (w321595 _))
  have w611545 : map (IsLocalRing.residue O) (∑ l, w839784 l * ∏ k ∈ Finset.univ.erase l, w856118 k) = 0 := by
    refine w934933 O _ ?_
    have : map O.subtype (∑ l, w839784 l * ∏ k ∈ Finset.univ.erase l, w856118 k) =
        ∑ l, w651751 0 (fun j => w128421 l j * a l j) *
          ∏ k ∈ Finset.univ.erase l, w651751 (lam k)⁻¹ (w128421 k) := by
      simp only [map_sum, map_mul, map_prod, w220796, w236949]
    rw [this]
    exact hF
  have hfin := w244718 S j₀ (fun l => ⟨(lam l)⁻¹, w010523 l⟩) (fun l j => ⟨w128421 l j, w235137 l j⟩)
    (fun l j => ⟨a l j, w278159 l j⟩) (fun j => ⟨-(q i j), O.neg_mem _ (w751579 j)⟩) w611545 ?_ ?_ ?_
  · have e : ∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀)) = ∑ l ∈ S, a l j₀ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hp0 : p l j₀ ≠ 0 := by
        intro h0
        have h1 := w641307 l hl j₀
        rw [hqv l j₀, h0, zero_mul, zero_sub, Valuation.map_neg, hqv, ← div_eq_mul_inv, hi] at h1
        exact lt_irrefl _ h1
      rw [ha]
      simp only [hp0, ↓reduceIte]
    rw [e]
    exact hfin
  · change O.valuation (-(q i j₀)) = 1
    rw [Valuation.map_neg, hqv, ← div_eq_mul_inv, hi]
  · intro l hl
    refine ⟨Subtype.ext (by simp [w459687 l hl]), fun j => ?_⟩
    change O.valuation (w128421 l j - -(q i j)) < 1
    rw [w895482, w459687 l hl, inv_one, mul_one, show -q l j - -q i j = -(q l j - q i j) by ring,
      Valuation.map_neg]
    exact w641307 l hl j
  · intro l hl
    rcases w761949 l with h1 | ⟨w387345, w874362, hjm⟩
    · left
      refine ⟨Subtype.ext (by simp [h1]), fun w264725 => hl ((hS l).2 fun j => ?_)⟩
      have h2 := w264725 j
      change O.valuation (w128421 l j - -(q i j)) < 1 at h2
      rw [w895482, h1, inv_one, mul_one, hqv, hqv,
        show -(p l j * (r j)⁻¹) - -(p i j * (r j)⁻¹) = -((p l j - p i j) / r j) by ring,
        Valuation.map_neg] at h2
      exact h2
    · right
      exact ⟨w387345, w874362, Subtype.ext (by change w128421 l w874362 = -1; rw [w895482, hjm])⟩

end Main

end w034838

open w034838 in
theorem w513984 : w034838 := by
  intro _ Ω _ _ _ O N n c 𝒲 D p r i j₀ hp hr hi w752278
  exact w518666 𝒲 D p r i j₀ _ hp hr hi w752278 fun l => by simp

end w439130.V.w121505
