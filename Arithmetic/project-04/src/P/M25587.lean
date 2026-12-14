import P.M68376
import P.M96457
import P.M13895

noncomputable section

namespace w439130.w101341

open IntermediateField MvPolynomial v518328 w680124

variable {M r : ℕ} (X : w379801 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ)

open Classical in
def v490912 (O : ValuationSubring X.K) : ℕ :=
  if (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, w402805 X O b ∧ w932892 X B O b then 1 else 0

theorem w678192 {O : ValuationSubring X.K}
    (h : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, w402805 X O b ∧ w932892 X B O b) : v490912 X B O = 1 := by
  unfold v490912
  split_ifs
  rfl

theorem w338477 {O : ValuationSubring X.K}
    (h : ¬((∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, w402805 X O b ∧ w932892 X B O b)) : v490912 X B O = 0 := by
  unfold v490912
  split_ifs
  rfl

theorem w454113 {O : ValuationSubring X.K} (w : Fin X.n → O) :
    (Matrix.of fun i j => w945955 X i (w j : X.K)).det = v511422 (fun j => X.D j) fun l => (w l : X.K) := by
  rw [← Matrix.det_transpose]
  rfl

theorem w978000 {K : Type} [Field K] {O : ValuationSubring K} {y : K} (hy : y ≠ 0)
    (h₁ : y ∈ O) (h₂ : y⁻¹ ∈ O) : O.valuation y = 1 := by
  have w713276 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h₂' := (O.valuation_le_one_iff _).2 h₂
  rw [map_inv₀] at h₂'
  exact le_antisymm ((O.valuation_le_one_iff _).2 h₁) ((inv_le_one₀ (zero_lt_iff.2 w713276)).1 h₂')

theorem w196662 {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O) :
    ∃ b, w402805 X O b := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (X.x i))
    Finset.univ_nonempty
  have w055743 : O.valuation (X.x b) ≠ 0 := by
    intro h0
    have h1 := hb 0 (Finset.mem_univ _)
    rw [h0, X.one, map_one] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  refine ⟨b, hO, fun h => w055743 (by rw [h, map_zero]), fun i => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 w055743)).2 (hb i (Finset.mem_univ _))

theorem w686317 {m : ℕ} {f : X.K} (hf : ∀ O b, w402805 X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation f ≤ O.valuation (X.v542752 u) ^ m ∧ (w932892 X B O b → ∀ l, O.valuation (u l) = 1)) :
    v160468 (w945955 X) (v490912 X B) m f := by
  classical
  intro O _ hk π hπ
  have hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := fun q => by simpa using w012493 X hk q
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, w402805 X O b ∧ w932892 X B O b
  · obtain ⟨b, w660186, hoff⟩ := hμ hO
    obtain ⟨u, -, hfu, hU⟩ := hf O b w660186
    have w573381 : O.valuation (X.v542752 u) = O.valuation (v511422 (fun j => X.D j) u) :=
      w038238 O _ (hU hoff)
    refine ⟨fun l => ⟨u l, (O.valuation_le_one_iff _).1 (hU hoff l).le⟩, ?_⟩
    rw [w454113, w678192 X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, ← w573381]
    exact hfu
  · obtain ⟨b, w660186⟩ := w196662 X hO
    obtain ⟨u, hu0, hfu, -⟩ := hf O b w660186
    obtain ⟨w, hw, hwv⟩ := w427930 O (fun j => X.D j) hπ hu0
    refine ⟨fun l => ⟨w l, hw l⟩, ?_⟩
    rw [w454113, w338477 X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow]
    calc O.valuation f * O.valuation (π : X.K) ^ m ≤ O.valuation (X.v542752 u) ^ m * O.valuation (π : X.K) ^ m :=
          mul_le_mul_left hfu _
      _ = (O.valuation (π : X.K) * O.valuation (X.v542752 u)) ^ m := by rw [mul_pow, mul_comm]
      _ ≤ _ := pow_le_pow_left' hwv m

theorem w059551 (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : v160468 (w945955 X) (v490912 X B) m g) : X.w884518 B m 0 g := by
  classical
  intro O b hO hb hi
  have w257657 := w392586 X hn hO
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have w452736 : (π : X.K) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have hq : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := hO.1
  obtain ⟨w, hw⟩ := h O w257657 (w343516 X hq) π hπ
  rw [w454113] at hw
  have w513829 : v511422 (fun j => X.D j) (fun l => (w l : X.K)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow hm.ne'] at hw
    apply hg
    have h1 : g * (π : X.K) ^ (m - m ⌈/⌉ v490912 X B O) = 0 := (Valuation.zero_iff _).1 (le_antisymm hw zero_le)
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ w452736)
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, w402805 X O b ∧ w932892 X B O b
  · rw [w678192 X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at hw
    have hunit : ∀ l, IsUnit (if IsUnit (w l) then w l else w l + 1) := by
      intro l
      split_ifs with h
      · exact h
      · have h1 := IsLocalRing.isUnit_or_isUnit_one_sub_self (-w l)
        rw [IsUnit.neg_iff, sub_neg_eq_add, add_comm] at h1
        exact h1.resolve_left h
    let w' : Fin X.n → O := fun l => if IsUnit (w l) then w l else w l + 1
    have hv1 : ∀ l, O.valuation (w' l : X.K) = 1 := fun l => (O.valuation_eq_one_iff _).1 (hunit l)
    have w083319 : v511422 (fun j => X.D j) (fun l => (w' l : X.K)) = v511422 (fun j => X.D j) fun l => (w l : X.K) := by
      unfold v511422
      congr 1
      ext i j
      by_cases h : IsUnit (w i) <;> simp [w', h]
    have hvol : O.valuation (X.v542752 fun l => (w' l : X.K)) =
        O.valuation (v511422 (fun j => X.D j) fun l => (w l : X.K)) := by
      rw [← w083319]
      exact w038238 O _ hv1
    have w034129 : X.v542752 (fun l => (w' l : X.K)) ≠ 0 := fun h0 => w513829 (by
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvol
      exact hvol)
    refine ⟨fun l => (w' l : X.K), w034129, ?_, fun _ l => hv1 l⟩
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow, hvol]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 w513829)))).2 hw
  · rw [w338477 X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow] at hw
    obtain ⟨u, hu, hle⟩ := w860977 O (fun j => X.D j) hq hO.2.1 X.basis hπ (fun l => (w l).2) w513829
    refine ⟨u, hu, ?_, fun hoff => ((not_imp.1 hμ).2 ⟨b, ⟨hq, hb, hi⟩, hoff⟩).elim⟩
    have w236690 : 0 < O.valuation (π : X.K) ^ m := zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 w452736))
    have hvu : O.valuation (w907786 (fun j => X.D j) u) ≠ 0 := (Valuation.ne_zero_iff _).2 hu
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    refine (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))).2 ((mul_le_mul_iff_left₀ w236690).1 ?_)
    calc O.valuation g * O.valuation (π : X.K) ^ m ≤ O.valuation (v511422 (fun j => X.D j) fun l => (w l : X.K)) ^ m := hw
      _ ≤ (O.valuation (π : X.K) * O.valuation (w907786 (fun j => X.D j) u)) ^ m := pow_le_pow_left' hle m
      _ = O.valuation (X.v542752 u) ^ m * O.valuation (π : X.K) ^ m := by rw [mul_pow, mul_comm]; rfl

theorem w229057 {k K : Type} [Field k] [Field K] [Algebra k K] {L₁ L₂ : IntermediateField k K}
    (hle : L₁ ≤ L₂) [Algebra.IsAlgebraic L₁ K] : Algebra.IsAlgebraic L₂ K := by
  let : Algebra L₁ L₂ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower L₁ L₂ K := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := L₁) a).extendScalars
    (IntermediateField.inclusion_injective hle)⟩

theorem w090633 (hL : w166620 X B) : ∃ l, Algebra.IsAlgebraic (w546738 (w945955 X) (v490912 X B) l) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hL
  have w114966 : ∀ i, v160468 (w945955 X) (v490912 X B) m (f i) := fun i => w686317 X B (hf i)
  set z : Fin X.n → X.K := fun i => f i.succ / f 0
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  have w579332 := w129545 X hz
  have hle : adjoin (w116844 X) (Set.range z) ≤ w546738 (w945955 X) (v490912 X B) m := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨f i.succ, f 0, w114966 _, w114966 _, rfl⟩
  have : Algebra.IsAlgebraic (adjoin (w116844 X) (Set.range z)) X.K := w579332.isAlgebraic_field
  exact ⟨m, w229057 hle⟩

theorem v638606 {j : Fin r} (hj : aeval X.x (B j) ≠ 0) (O : ValuationSubring X.K)
    (hO : ∀ t ∈ insert (aeval X.x (B j))⁻¹ (Set.range X.x), t ∈ O) : v490912 X B O = 1 := by
  refine w678192 X B fun hq => ⟨0, ⟨hq, by rw [X.one]; exact one_ne_zero, fun i => ?_⟩, j, ?_⟩
  · rw [X.one, div_one]
    exact hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · simp only [X.one, div_one]
    have hmem : aeval X.x (B j) ∈ O := by
      have hx : ∀ i, X.x i ∈ O := fun i => hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      induction B j using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa using add_mem hp hq
      | mul_X p i hp => simpa using mul_mem hp (hx i)
    exact w978000 hj hmem (hO _ (Set.mem_insert _ _))

theorem w655304 {m : ℕ} (h : adjoin (w116844 X) {a | ∃ g g', v160468 (w945955 X) (v490912 X B) m g ∧
    v160468 (w945955 X) (v490912 X B) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, v160468 (w945955 X) (v490912 X B) m (g i)) ∧
      (∀ i, v160468 (w945955 X) (v490912 X B) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', v160468 (w945955 X) (v490912 X B) m g ∧ v160468 (w945955 X) (v490912 X B) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (w116844 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (w116844 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := w116844 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (w129545 X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (w116844 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => w082701 (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind


theorem w309401 : w498463 := by
  classical
  intro m₀ hm₀ hP M r X B e hn _ hB hL
  obtain ⟨j, hj⟩ := hB
  have hgen := hP X.n (w116844 X) X.K (X.x ∘ X.T) (w945955 X) (w708414 X) (w278848 X)
    (w129545 X X.basis) (w200170 X) (v490912 X B)
    (insert (aeval X.x (B j))⁻¹ (Finset.univ.image X.x))
    (fun O hO => v638606 X B hj O fun t ht => hO t (by simpa using ht)) (w090633 X B hL)
  obtain ⟨g, g', hg, hg', hind⟩ := w655304 X B hgen
  have w713276 : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, X.w884518 B (m₀ X.n) 0 (g i) := fun i =>
    w059551 X B hn (hm₀ _) (w713276 i).1 (hg i)
  have hr' : ∀ i, X.w884518 B (m₀ X.n) 0 (g' i) := fun i =>
    w059551 X B hn (hm₀ _) (w713276 i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, X.w884518 B (m₀ X.n) 0 (a j)) →
      X.w884518 B (X.n * m₀ X.n) 0 (∏ j, a j) := fun a ha => by
    simpa using w884518.v227210 (ha ⟨0, hn⟩) Finset.univ ha
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (w713276 j).2]
      · simp
    rw [this]
    exact hind

end w439130.w101341
