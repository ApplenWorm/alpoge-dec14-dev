module
public import P.M09459
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w842788.v083320
open MvPolynomial NumberField w351061 w439130.V.w618655 w439130.V.v817492
open w439130.V.w564828 (w440787)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}


variable {τ K : Type} [Field K] {w : τ → K}

theorem w326829 {g g' : ℕ} {x : K} (h : g ≤ g') (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  exact ⟨a, b, w450958.w586498 h ha, w450958.w586498 h hb, w055743, hab⟩

theorem w359892 (g : ℕ) : v992012 g (1 : MvPolynomial τ ℤ) := by
  have := w450958.w191211 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  simpa using this

theorem w968304 {g : ℕ} {P : MvPolynomial τ ℤ} (hP : v992012 g P) : w913216 g w (aeval w P) :=
  ⟨P, 1, hP, w359892 g, by simp, by simp⟩

theorem w774510 (i : τ) : w913216 1 w (w i) := by
  simpa using w968304 (w := w) (w450958.w721313 i)

theorem w038755 (g : ℕ) : w913216 g w (0 : K) := by
  simpa using w968304 (w := w) (w450958.w231464 (σ := τ) g)

theorem w986659 {g g' : ℕ} {x y : K} (hx : w913216 g w x) (hy : w913216 g' w y) :
    w913216 (g + g') w (x * y) := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  obtain ⟨a', b', ha', hb', w021028, hab'⟩ := hy
  refine ⟨a * a', b * b', w450958.w248387 ha ha', w450958.w248387 hb hb', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero w055743 w021028
  · rw [map_mul, map_mul, ← hab, ← hab']; ring

theorem w969538 {g g' : ℕ} {x y : K} (hx : w913216 g w x) (hy : w913216 g' w y) :
    w913216 (g + g' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  obtain ⟨a', b', ha', hb', w021028, hab'⟩ := hy
  have h1 := w450958.w248387 ha hb'
  have h2 := w450958.w248387 ha' hb
  rw [add_comm g' g] at h2
  refine ⟨a * b' + a' * b, b * b', w450958.w996726 h1 h2,
    w450958.w586498 (Nat.le_succ _) (w450958.w248387 hb hb'), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero w055743 w021028
  · rw [map_mul, map_add, map_mul, map_mul, ← hab, ← hab']; ring

theorem w981805 {g : ℕ} {x : K} (hx : w913216 g w x) : w913216 g w (-x) := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  exact ⟨-a, b, w450958.w480969 ha, hb, w055743, by rw [map_neg, ← hab]; ring⟩

theorem w257147 {g g' : ℕ} {x y : K} (hx : w913216 g w x) (hy : w913216 g' w y) :
    w913216 (g + g' + 1) w (x - y) := by
  simpa [sub_eq_add_neg] using w969538 hx (w981805 hy)

theorem w770396 {g g' : ℕ} {x y : K} (hx : w913216 g w x) (hy : w913216 g' w y) (hy0 : y ≠ 0) :
    w913216 (g + g') w (x / y) := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  obtain ⟨a', b', ha', hb', w021028, hab'⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero w021028 hy0
  refine ⟨a * b', b * a', w450958.w248387 ha hb', w450958.w248387 hb ha', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero w055743 ha0
  · rw [map_mul, map_mul, ← hab, ← hab']; field_simp

theorem w452212 {g : ℕ} {x : K} (hx : w913216 g w x) (k : ℕ) : w913216 (k * g) w (x ^ k) := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  refine ⟨a ^ k, b ^ k, w450958.w266155 ha k, w450958.w266155 hb k, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ w055743
  · rw [map_pow, map_pow, ← hab]; ring

theorem w910698 {ι : Type} {g : ℕ} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, w913216 g w (f i)) :
    w913216 (S.card * (g + 1)) w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w038755 (w := w) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine w326829 (le_of_eq (by ring)) (w969538 (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem w279905 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ)
    (hφ : w ∘ φ = Sum.elim c t) (Q : MvPolynomial (γ' ⊕ ι) ℤ) : w439130.V.w021680 c t Q = aeval w (rename φ Q) := by
  rw [aeval_rename, hφ]
  simp [w439130.V.w021680, aeval_def, algebraMap_int_eq]

theorem w930653 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {Q : MvPolynomial (γ' ⊕ ι) ℤ} (hQ : v992012 m Q) : w913216 m w (w439130.V.w021680 c t Q) := by
  rw [w279905 c t φ hφ]
  exact w968304 (w450958.w903527 hQ φ)

theorem w318795 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {ϑ : K} (w370961 : w913216 m w ϑ) {P : Polynomial (MvPolynomial (γ' ⊕ ι) ℤ)} (hP : w596923 m P) :
    w913216 ((m + 1) ^ 3) w (w439130.V.w930919 c t ϑ P) := by
  unfold w439130.V.w930919
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1)]
  refine w326829 ?_ (w910698 (g := m + m * m) _ _ fun i hi => ?_)
  · rw [Finset.card_range]
    have : m + m * m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1) * (m + m * m + 1) ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 1) ^ 3 := by ring
  · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact w326829 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _)
      (w986659 (w930653 c t φ hφ (hP.2 i)) (w452212 w370961 i))

theorem w008342 {ι : Type} {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)} (hP : w596923 m P) :
    w596923 (2 * m) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := hP.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hn : n + 1 ≤ m
  · have hC : ((n : MvPolynomial ι ℤ) + 1) = C ((n : ℤ) + 1) := by simp
    rw [hC, two_mul]
    refine w450958.w248387 (hP.2 _) (w450958.w191211 ?_)
    have : n + 1 < 2 ^ m := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), zero_mul]
    exact w450958.w231464 _

theorem w650343 {ι : Type} (k : ι) (P : Polynomial (MvPolynomial ι ℤ)) (j : ℕ) :
    (P.sum fun n b => Polynomial.monomial n (pderiv k b)).coeff j = pderiv k (P.coeff j) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem w837982 {ι : Type} (k : ι) {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (hP : w596923 m P) : w596923 (2 * m) (P.sum fun n b => Polynomial.monomial n (pderiv k b)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [w650343, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), map_zero]
  · rw [w650343]
    exact w450958.w954167 (hP.2 j) k

omit [Fintype σ] [DecidableEq σ] in
theorem w993932 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ ⊕ Fin s → K)
    (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t) {g₀ : ℕ} (hz : ∀ k, w913216 1 w (z k))
    (w370961 : w913216 g₀ w ϑ) {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : w596923 g₀ f)
    (hW : w596923 g₀ 𝒮.W) (w547309 : w439130.V.w930919 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) :
    w913216 (2 * ((card γ + s) * ((2 * g₀ + 1) ^ 3 + 2)) + 2 * (2 * g₀ + 1) ^ 3 + 1) w
      (𝒮.v739766 c t ϑ z f) := by
  set H := (2 * g₀ + 1) ^ 3 with hH
  have w208193 : w913216 (2 * g₀) w ϑ := w326829 (by omega) w370961
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), w596923 g₀ h →
      w913216 ((card γ + s) * (H + 2)) w
        (∑ k, z k * w439130.V.w930919 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))) := by
    intro h hh
    have := w910698 (g := 1 + H) Finset.univ _ fun k _ =>
      w986659 (hz k) (w318795 c t φ hφ w208193 (w837982 k hh))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    exact w326829 (le_of_eq (by ring)) this
  have hE : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), w596923 g₀ h →
      w913216 H w (w439130.V.w930919 c t ϑ (Polynomial.derivative h)) := fun h hh =>
    w318795 c t φ hφ w208193 (w008342 hh)
  have key := w257147 (hd f hf) (w770396 (w986659 (hE f hf) (hd _ hW)) (hE _ hW) w547309)
  exact w326829 (le_of_eq (by ring)) key

omit [Fintype σ] [DecidableEq σ] in
theorem w462648 {τ : Type} (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ)
    (z : γ → ℚ) (l : σ ⊕ Fin r) (w : τ → ℚ) (g₀ : ℕ) (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t)
    (ζ : γ → τ) (hζ : w ∘ ζ = z) (i : τ) (hW : w596923 g₀ 𝒮.W) (hB : w596923 g₀ 𝒮.B)
    (hA : w596923 g₀ (𝒮.A l)) (w370961 : w913216 g₀ w ϑ) (hreg : 𝒮.v703907 c t ϑ) :
    w913216 (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.w481404 c t ϑ (Sum.elim z 0) l) := by
  have hz : ∀ k, w913216 1 w (Sum.elim z (0 : Fin s → ℚ) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using w774510 (w := w) (ζ k)
    · exact w038755 1
  have w721131 := hreg.2.2 l
  unfold w156643.v724479 at w721131
  have w671926 : w439130.V.w930919 c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at w721131; exact w721131 rfl
  have hB0 : w439130.V.w930919 c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at w721131; exact w721131 rfl
  have w129952 := w326829 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (w318795 c t φ hφ w370961 hA)
  have w374189 := w326829 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (w318795 c t φ hφ w370961 hB)
  have hsA := w993932 𝒮 c t ϑ _ φ hφ hz w370961 hA hW hreg.2.1
  have hsB := w993932 𝒮 c t ϑ _ φ hφ hz w370961 hB hW hreg.2.1
  have key := w986659 (w774510 (w := w) i)
    (w257147 (w770396 hsA w129952 w671926) (w770396 hsB w374189 hB0))
  refine w326829 ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end w439130.v262029.w988133.v645707.w842788.v083320
