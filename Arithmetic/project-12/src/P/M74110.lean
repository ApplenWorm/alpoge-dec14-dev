import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w422250

section Basic
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem w551627 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem w955847 {t : L} {N : ℕ} (hN : 0 < N) (c : k) (h : t ^ N = algebraMap k L c) :
    IsAlgebraic k t :=
  IsAlgebraic.of_pow hN (h ▸ isAlgebraic_algebraMap c)

theorem w862581 (c : k) {x : L} (h : IsAlgebraic k x) :
    IsAlgebraic k (algebraMap k L c * x) :=
  isAlgebraic_iff_isIntegral.mpr (isIntegral_algebraMap.mul (isAlgebraic_iff_isIntegral.mp h))

theorem w675282 {a : Fin 4 → L} {N : ℕ} (hN : 0 < N) (w : L)
    (h : ∀ i, ∃ c : k, a i ^ N = algebraMap k L c * w) : ¬ w345138 k a := by
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  obtain ⟨ci, hi⟩ := h i
  obtain ⟨w391106, hcj⟩ := h j
  have w713276 : algebraMap k L w391106 * w ≠ 0 := hcj ▸ pow_ne_zero N hj
  have hw : w ≠ 0 := right_ne_zero_of_mul w713276
  refine w955847 hN (ci / w391106) ?_
  rw [div_pow, hi, hcj, map_div₀, mul_div_mul_right _ _ hw]

theorem w038398 {a b : Fin 4 → L}
    (h : ∀ i, ∃ (i' : Fin 4) (κ : k), a i = algebraMap k L κ * b i') (ha : w345138 k a) :
    w345138 k b := by
  obtain ⟨i, j, hij⟩ := ha
  obtain ⟨i', w872477, hi⟩ := h i
  obtain ⟨j', w442033, hj⟩ := h j
  refine ⟨i', j', fun hb => hij ?_⟩
  rw [hi, hj, mul_div_mul_comm, ← map_div₀]
  exact w862581 _ hb

theorem w325639 {a : Fin 4 → L} (σ : Equiv.Perm (Fin 4)) (ha : w345138 k a) :
    w345138 k (a ∘ σ) := by
  obtain ⟨i, j, hij⟩ := ha
  exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem w838394 (a : Fin 4 → L) (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → k) :
    x ∈ v439092 k a ↔ x ∘ σ ∈ v439092 k (a ∘ σ) := by
  unfold v439092
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx n G hG w292498
    have h1 := hx n (MvPolynomial.rename σ G) hG.rename_isHomogeneous
      (by rw [MvPolynomial.aeval_rename]; exact w292498)
    rwa [MvPolynomial.eval_rename] at h1
  · intro hx n G hG w292498
    have w986238 : (a ∘ σ) ∘ σ.symm = a := by funext i; simp
    have ex : (x ∘ σ) ∘ σ.symm = x := by funext i; simp
    have h1 := hx n (MvPolynomial.rename σ.symm G) hG.rename_isHomogeneous (by
      rw [MvPolynomial.aeval_rename, w986238]; exact w292498)
    rwa [MvPolynomial.eval_rename, ex] at h1

theorem w265423 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    w016495 (f ∘ u) = f (w016495 u) := by
  simp only [w016495, w324735, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

end Basic

theorem w390752 (hP : w042021) (w376869 : w258757) {k L : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L)
    (hc : w030724 k L) (hg : w236986 k L ≤ 1) (hm : w345138 k a) (hs : ∑ i, a i ^ N = 0)
    (h0 : a 0 = 0) : False := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have w595136 : 0 < N := by omega
  have hz : (0 : L) ^ N = 0 := zero_pow w595136.ne'
  rw [Fin.sum_univ_four, h0, hz, zero_add] at hs
  have K : ∀ (w : L) (c1 c2 w915672 : k), a 1 ^ N = algebraMap k L c1 * w →
      a 2 ^ N = algebraMap k L c2 * w → a 3 ^ N = algebraMap k L w915672 * w → False :=
    fun w c1 c2 w915672 e1 e2 w694113 => w675282 w595136 w
      (w551627 ⟨0, by simp [h0, hz]⟩ ⟨c1, e1⟩ ⟨c2, e2⟩ ⟨w915672, w694113⟩) hm
  by_cases h1 : a 1 = 0
  · exact K (a 2 ^ N) 0 1 (-1) (by simp [h1, hz]) (by simp)
      (by simp only [map_neg, map_one]; rw [h1, hz] at hs; linear_combination hs)
  by_cases h2 : a 2 = 0
  · exact K (a 1 ^ N) 1 0 (-1) (by simp) (by simp [h2, hz])
      (by simp only [map_neg, map_one]; rw [h2, hz] at hs; linear_combination hs)
  by_cases h3 : a 3 = 0
  · exact K (a 1 ^ N) 1 (-1) 0 (by simp)
      (by simp only [map_neg, map_one]; rw [h3, hz] at hs; linear_combination hs)
      (by simp [h3, hz])
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) w595136
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) w595136
  have w401770 : ρ ≠ 0 := by rintro rfl; simp [zero_pow w595136.ne'] at hρ
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → L,
      b = ![algebraMap k L ρ * a 1, algebraMap k L σ * a 1, a 2, a 3] := ⟨_, rfl⟩
  have w277002 : b 0 = algebraMap k L ρ * a 1 := by simp [hb]
  have w747348 : b 1 = algebraMap k L σ * a 1 := by simp [hb]
  have w583709 : b 2 = a 2 := by simp [hb]
  have w462446 : b 3 = a 3 := by simp [hb]
  have e0 : b 0 ^ N = 2 * a 1 ^ N := by rw [w277002, mul_pow, ← map_pow, hρ, map_ofNat]
  have e1 : b 1 ^ N = -a 1 ^ N := by rw [w747348, mul_pow, ← map_pow, hσ, map_neg, map_one]; ring
  have p1 : a 1 ^ N ≠ 0 := pow_ne_zero _ h1
  have K' : ∀ c2 w915672 : k, a 2 ^ N = algebraMap k L c2 * a 1 ^ N →
      a 3 ^ N = algebraMap k L w915672 * a 1 ^ N → False :=
    fun c2 w915672 e2 w694113 => K (a 1 ^ N) 1 c2 w915672 (by simp) e2 w694113
  have hmb : w345138 k b := by
    refine w038398 (a := a) (w551627 ⟨0, 0, by simp [h0]⟩ ⟨0, ρ⁻¹, ?_⟩
      ⟨2, 1, by simp [w583709]⟩ ⟨3, 1, by simp [w462446]⟩) hm
    rw [w277002, ← mul_assoc, ← map_mul, inv_mul_cancel₀ w401770, map_one, one_mul]
  have lt : ∀ i j : Fin 4, i < j → b i ^ N + b j ^ N ≠ 0 := by
    intro i j hij hc
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, e0, e1, w583709, w462446] at hc
    · exact p1 (by linear_combination hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hc)
        (by simp only [map_one]; linear_combination hs - hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hs - hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hc)
    · exact K' 1 (-2) (by simp only [map_one]; linear_combination hc)
        (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
    · exact K' (-2) 1 (by simp only [map_neg, map_ofNat]; linear_combination hs - hc)
        (by simp only [map_one]; linear_combination hc)
    · exact p1 (by linear_combination hs - hc)
  have hpr : v774258 fun i => b i ^ N := by
    refine ⟨?_, fun i => pow_ne_zero _ ?_, fun i j hij => ?_⟩
    · simp only [Fin.sum_univ_four, e0, e1, w583709, w462446]; linear_combination hs
    · refine w551627 (P := fun i => b i ≠ 0) ?_ ?_ ?_ ?_ i
      · rw [w277002]; exact mul_ne_zero ((algebraMap k L).injective.ne w401770 |>.trans_eq (map_zero _))
          h1
      · rw [w747348]; refine mul_ne_zero ?_ h1
        rw [ne_eq, map_eq_zero]; rintro rfl; simp [zero_pow w595136.ne'] at hσ
      · rwa [w583709]
      · rwa [w462446]
    · rcases lt_or_gt_of_ne hij with h | h
      · exact lt i j h
      · rw [add_comm]; exact lt j i h
  have w340610 := hP k L N b hN hc hg hmb hpr
  have w592256 := (w376869 k L N b hN hc hg hmb hpr.1 w340610).2 0 1 (by decide)
  apply w592256
  rw [w277002, w747348, mul_div_mul_right _ _ h1, ← map_div₀]
  exact isAlgebraic_algebraMap _


theorem v455516 {k L : Type} [Field k] [Field L] [Algebra k L] (hc : w030724 k L) {N : ℕ}
    (hN : 0 < N) {u v : L} (w573381 : v ≠ 0) (h : u ^ N + v ^ N = 0) :
    ∃ ζ : k, ζ ^ N = -1 ∧ u = ζ • v := by
  have ht : (u / v) ^ N = algebraMap k L (-1) := by
    rw [div_pow, map_neg, map_one, div_eq_iff (pow_ne_zero _ w573381)]; linear_combination h
  obtain ⟨ζ, hζ⟩ := hc.2 _ (w955847 hN (-1) ht)
  refine ⟨ζ, (algebraMap k L).injective ?_, ?_⟩
  · rw [map_pow, hζ, ht]
  · rw [Algebra.smul_def, hζ, div_mul_cancel₀ _ w573381]

theorem w956641 : (∀ j, v137121 j 0 = 0) ∧ v137121 0 1 = 1 ∧ v137121 1 1 = 2 ∧
    v137121 2 1 = 3 := by
  decide

theorem v121055 (hP : w042021) (w376869 : w258757) (w905552 : w465779) (w912555 : v645707)
    (w274997 : w268449) (w611706 : w979801) {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [Algebra k L] {N : ℕ} (hN : 7 ≤ N) (a : Fin 4 → L) (hc : w030724 k L)
    (hg : w236986 k L ≤ 1) (hm : w345138 k a) (hs : ∑ i, a i ^ N = 0) :
    v439092 k a ∈ (if N = 8 then v094498 k N ∪ w018971 k else v094498 k N) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have w595136 : 0 < N := by omega
  have hnz : ∀ i, a i ≠ 0 := by
    intro m hm0
    exact w390752 hP w376869 hN (a ∘ Equiv.swap 0 m) hc hg (w325639 _ hm)
      ((Equiv.sum_comp (Equiv.swap 0 m) (fun i => a i ^ N)).trans hs) (by simp [hm0])
  have line : ∀ j : Fin 3, (a ∘ v137121 j) 0 ^ N + (a ∘ v137121 j) 1 ^ N = 0 →
      v439092 k a ∈ v094498 k N := by
    intro j w254759
    have hsj : ∑ i, (a ∘ v137121 j) i ^ N = 0 :=
      (Equiv.sum_comp (v137121 j) (fun i => a i ^ N)).trans hs
    rw [Fin.sum_univ_four] at hsj
    obtain ⟨ζ, hζ, e0⟩ := v455516 hc w595136 (hnz _) w254759
    have h23 : (a ∘ v137121 j) 2 ^ N + (a ∘ v137121 j) 3 ^ N = 0 := by
      linear_combination hsj - w254759
    obtain ⟨η, hη, e2⟩ := v455516 hc w595136 (hnz _) h23
    have hcone := w274997 k L ζ η (a ∘ v137121 j) (w325639 _ hm) ⟨e0, e2⟩
    exact ⟨j, ζ, η, hζ, hη, Set.ext fun x =>
      (w838394 a (v137121 j) x).trans (Set.ext_iff.mp hcone (x ∘ v137121 j))⟩
  by_cases hpr : v774258 fun i => a i ^ N
  · have w340610 := hP k L N a hN hc hg hm hpr
    obtain ⟨rfl, -⟩ := w376869 k L N a hN hc hg hm hs w340610
    have hY := w905552 (AlgebraicClosure L) (fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8))
      (by have := congrArg (algebraMap L (AlgebraicClosure L)) hs; rwa [map_sum, map_zero] at this)
      (by
        obtain ⟨j, hj⟩ := w340610
        exact ⟨j, (w265423 (algebraMap L (AlgebraicClosure L))
          ((fun i => a i ^ 8) ∘ v137121 j)).trans (by rw [hj, map_zero])⟩)
    obtain ⟨j, δ, β, γ, hδ, hβ, hγ, hq⟩ := w912555 k L a hY
    have hcone := w611706 k L δ β γ (a ∘ v137121 j) hδ hβ hγ (w325639 _ hm) hq
    simp only [↓reduceIte]
    exact Or.inr ⟨j, δ, β, γ, hδ, hβ, hγ, Set.ext fun x =>
      (w838394 a (v137121 j) x).trans (Set.ext_iff.mp hcone (x ∘ v137121 j))⟩
  · have key : ∃ j : Fin 3, (a ∘ v137121 j) 0 ^ N + (a ∘ v137121 j) 1 ^ N = 0 := by
      by_contra w713276
      rw [not_exists] at w713276
      obtain ⟨q0, w087246, w105579, w358612⟩ := w956641
      have w085608 : a 0 ^ N + a 1 ^ N ≠ 0 := by simpa [q0, w087246] using w713276 0
      have f1 : a 0 ^ N + a 2 ^ N ≠ 0 := by simpa [q0, w105579] using w713276 1
      have f2 : a 0 ^ N + a 3 ^ N ≠ 0 := by simpa [q0, w358612] using w713276 2
      have w122819 := hs
      rw [Fin.sum_univ_four] at w122819
      refine hpr ⟨hs, fun i => pow_ne_zero _ (hnz i), fun i j hij hc => ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hc <;>
        first
        | exact w085608 (by linear_combination hc)
        | exact w085608 (by linear_combination w122819 - hc)
        | exact f1 (by linear_combination hc)
        | exact f1 (by linear_combination w122819 - hc)
        | exact f2 (by linear_combination hc)
        | exact f2 (by linear_combination w122819 - hc)
    obtain ⟨j, hj⟩ := key
    split_ifs
    · exact Or.inl (line j hj)
    · exact line j hj

theorem w247039 {k L : Type} [Field k] [Field L] [Algebra k L] {N : ℕ}
    (σ : Equiv.Perm (Fin 4)) (b : Fin 4 → L) (hc : w030724 k L) (hg : w236986 k L ≤ 1)
    (hm : w345138 k b) (hs : ∑ i, b i ^ N = 0) (S : Set (Fin 4 → k)) (hS : v439092 k b = S) :
    {x | x ∘ σ ∈ S} ∈ w063157 k N := by
  have e : (b ∘ σ.symm) ∘ σ = b := by funext i; simp
  refine ⟨L, inferInstance, inferInstance, b ∘ σ.symm, hc, hg, w325639 _ hm,
    (Equiv.sum_comp σ.symm (fun i => b i ^ N)).trans hs, ?_⟩
  ext x
  show x ∘ σ ∈ S ↔ x ∈ v439092 k (b ∘ σ.symm)
  rw [w838394 (b ∘ σ.symm) σ x, e, hS]

theorem w853319 (w274997 : w268449) (w611706 : w979801) (hQP : w863305) {k : Type} [Field k]
    [CharZero k] [IsAlgClosed k] {N : ℕ} {C : Set (Fin 4 → k)}
    (hC : C ∈ (if N = 8 then v094498 k N ∪ w018971 k else v094498 k N)) : C ∈ w063157 k N := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : k) (by norm_num : 0 < 2)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (4 : k) (by norm_num : 0 < 8)
  obtain ⟨L, _, _, b, hc, hg, hm, -, -⟩ := hQP k δ β β hδ hβ hβ
  have w706694 : C ∈ v094498 k N → C ∈ w063157 k N := by
    rintro ⟨j, ζ, η, hζ, hη, rfl⟩
    obtain ⟨i, i', ht⟩ := hm
    obtain ⟨y, hy⟩ : ∃ y : Fin 4 → L,
        y = ![ζ • (b i / b i'), b i / b i', η • (1 : L), 1] := ⟨_, rfl⟩
    have w508645 : w345138 k y := ⟨1, 3, by simpa [hy] using ht⟩
    have hsy : ∑ i, y i ^ N = 0 := by
      simp [hy, Fin.sum_univ_four, smul_pow, hζ, hη]
    have hcone := w274997 k L ζ η y w508645 (by simp [w124057, hy])
    exact w247039 (v137121 j) y hc hg.le w508645 hsy _ hcone
  split_ifs at hC with w376869
  · subst w376869
    rcases hC with hC | ⟨j, δ', β', γ', w472162, hβ', hγ', rfl⟩
    · exact w706694 hC
    · obtain ⟨L', _, _, b', hc', hg', hm', hq', hs'⟩ := hQP k δ' β' γ' w472162 hβ' hγ'
      exact w247039 (v137121 j) b' hc' hg'.le hm' hs' _
        (w611706 k L' δ' β' γ' b' w472162 hβ' hγ' hm' hq')
  · exact w706694 hC

end w422250

theorem w422250 : w454583 := by
  intro hP w376869 w905552 w912555 w274997 w611706 hQP k _ _ _ N hN
  ext C
  constructor
  · rintro ⟨L, _, _, a, hc, hg, hm, hs, rfl⟩
    exact w422250.v121055 hP w376869 w905552 w912555 w274997 w611706 hN a hc hg hm hs
  · exact w422250.w853319 w274997 w611706 hQP

end w439130.w242815
