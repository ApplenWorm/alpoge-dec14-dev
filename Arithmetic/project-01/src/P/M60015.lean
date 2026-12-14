module
public import P.M75169

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w238577.w597018
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)
open w439130.v262029.w988133.v645707.w238577.w534390

section w646453

theorem w440215 {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ F) x ↔ AlgebraicIndependent ℚ x := by
  have h := algebraicIndependent_ringHom_iff_of_comp_eq (x := x) (R := ℚ) (S := (⊥ : IntermediateField ℚ F))
    (A := F) (B := F) (IntermediateField.botEquiv ℚ F).symm.toRingEquiv (RingHom.id F) (fun _ _ h => h)
    (RingHom.ext_rat _ _)
  simpa using h

theorem w831726 {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ F) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, w440215]

theorem w831356 {k : Type} [Field k] [CharZero k] (G : Set k)
    (hG : IntermediateField.adjoin ℚ G = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin ℚ G) k := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ G := hG ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin ℚ G) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at h1
      apply h0
      have h2 := congrArg Subtype.val h1
      simpa using h2
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring

end w646453

section w597018
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (w292559 : γ → k)

abbrev w286863 (k : Type) [Field k] (s : ℕ) : Type := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) k))

def w922381 : Fin s → w286863 k s := fun i => algebraMap (MvPolynomial (Fin s) k) _ (X i)

theorem w569889 (w241891 : w850248.w248227) (w251088 : w850248.w469660)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) (K : Type) [Field K] [CharZero K] [Algebra k K] :
    ∃ δ : Derivation ℚ K K, ∀ x, δ (algebraMap k K x) = algebraMap k K (D x) := by
  classical
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨G, hG⟩ := hfg
  have := w831356 (G : Set k) hG
  obtain ⟨t, w449538, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := k) (G : Set k)
  have : Fintype t := ((G.finite_toSet).subset w449538).fintype
  obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis k K
  have hx := ht.sumElim_comp (A := K) hT'
  rw [← w831726] at hx
  obtain ⟨part, w998640⟩ := w241891 K ⊥ _ _ hx
  have hp : ∀ j i : t, part (Sum.inr j) (algebraMap k K i) = if j = i then 1 else 0 := fun j i => by
    simpa using w998640.2 (Sum.inr j) (Sum.inr i)
  let δ : Derivation ℚ K K := ∑ i : t, algebraMap k K (D i) • part (Sum.inr i)
  refine ⟨δ, ?_⟩
  let d1 : Derivation ℚ k K := δ.compAlgebraMap k
  let d2 : Derivation ℚ k K := (Algebra.linearMap k K).compDer D
  have key := w251088 k ⊥ K t (↑) ((w831726 _).mpr ht) (d1 - d2) ?_ ?_
  · intro x
    have := congrArg (fun d : Derivation ℚ k K => d x) key
    simpa [sub_eq_zero, d1, d2] using this
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact Derivation.map_algebraMap _ q
  · intro i
    simp [d1, d2, δ, hp, Algebra.smul_def]

theorem w890495 {γ' σ' S : Type} [Fintype γ'] [Fintype σ'] [DecidableEq σ'] [Field S] {s' r' : ℕ}
    (𝒯 : w156643 γ' s' (σ' ⊕ Fin r')) (w335059 : w564701) (d : Derivation ℤ S S) (c : γ' → S)
    (t : Fin s' → S) (ϑ : S) (hW : w930919 c t ϑ 𝒯.W = 0) (hW' : w930919 c t ϑ (Polynomial.derivative 𝒯.W) ≠ 0)
    (hB : w930919 c t ϑ 𝒯.B ≠ 0) (l : σ' ⊕ Fin r') (hA : w930919 c t ϑ (𝒯.A l) ≠ 0) :
    𝒯.w481404 c t ϑ (Sum.elim (d ∘ c) (d ∘ t)) l = d (𝒯.v724479 c t ϑ l) / 𝒯.v724479 c t ϑ l := by
  unfold w156643.w481404 w156643.v724479
  rw [← w335059 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW', ← w335059 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW',
    Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w438573 {k' K : Type} [Field k'] [Field K] [CharZero K] [Algebra k' K]
    (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' → x ∈ Set.range (algebraMap k' K)) (R : Set K) (x : K)
    (h : IsIntegral (Algebra.adjoin κ' R) x) : IsIntegral (Algebra.adjoin k' R) x := by
  have hle : ∀ y ∈ Algebra.adjoin κ' R, y ∈ Algebra.adjoin k' R := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap z =>
      obtain ⟨a, ha⟩ := hκ' z z.2
      change (z : K) ∈ _
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ a
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  let φ : Algebra.adjoin κ' R →+* Algebra.adjoin k' R :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem w153783 (hLog : w850248.w791401) (w335059 : w564701) {K : Type} [Field K]
    [CharZero K] [Algebra k K] (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' ↔ x ∈ Set.range (algebraMap k K))
    (hfg : (⊤ : IntermediateField κ' K).FG) (D : Derivation ℚ k k) (δ : Derivation ℚ K K)
    (hδ : ∀ x, δ (algebraMap k K x) = algebraMap k K (D x)) (t : Fin s → K) (ϑ : K)
    (hW : aeval (v779970 t ϑ) (subst w292559 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (v779970 t ϑ) (w788420 𝒮 w292559 * w866497 𝒮 w292559 I) ≠ 0) (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (v779970 t ϑ) (w866497 𝒮 w292559 I') / aeval (v779970 t ϑ) (w866497 𝒮 w292559 I)))
      (aeval (v779970 t ϑ) (w743162 𝒮 w292559 (fun g => D (w292559 g)) I l) /
        aeval (v779970 t ϑ) (w788420 𝒮 w292559 * w866497 𝒮 w292559 I)) := by
  classical
  have hP : aeval (v779970 t ϑ) (w788420 𝒮 w292559) ≠ 0 := by
    rw [map_mul] at hd; exact left_ne_zero_of_mul hd
  have hμ : aeval (v779970 t ϑ) (w866497 𝒮 w292559 I) ≠ 0 := by
    rw [map_mul] at hd; exact right_ne_zero_of_mul hd
  have hP' := hP
  simp only [w788420, map_mul, map_prod] at hP'
  have hW' : w930919 (algebraMap k K ∘ w292559) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 := by
    rw [w836320]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hB : w930919 (algebraMap k K ∘ w292559) t ϑ 𝒮.B ≠ 0 := by
    rw [w836320]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hA : ∀ l', w930919 (algebraMap k K ∘ w292559) t ϑ (𝒮.A l') ≠ 0 := by
    intro l'; rw [w836320]
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP')) l' (Finset.mem_univ _)
  have w547309 : w930919 (algebraMap k K ∘ w292559) t ϑ 𝒮.W = 0 := by rw [w836320]; exact hW
  have w159613 : ∀ J, 𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ J * aeval (v779970 t ϑ) (w788420 𝒮 w292559) ^ s =
      aeval (v779970 t ϑ) (w866497 𝒮 w292559 J) := fun J => w819072 𝒮 w292559 t ϑ hP J
  have w438260 : 𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ I ≠ 0 := by
    intro h; apply hμ; rw [← w159613 I, h, zero_mul]
  have hz : algebraMap k K ∘ (Sum.elim (fun g => D (w292559 g)) 0 : γ ⊕ Fin s → k) =
      Sum.elim (algebraMap k K ∘ fun g => D (w292559 g)) 0 := by
    funext x; cases x <;> simp
  have w463900 : ∀ l', 𝒮.w481404 (algebraMap k K ∘ w292559) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (w292559 g)) 0) l' *
      aeval (v779970 t ϑ) (w788420 𝒮 w292559) = aeval (v779970 t ϑ) (w055177 𝒮 w292559 (Sum.elim (fun g => D (w292559 g)) 0) l') := by
    intro l'; rw [← hz]; exact w372883 𝒮 w292559 t ϑ _ hP l'
  have hV : aeval (v779970 t ϑ) (w743162 𝒮 w292559 (fun g => D (w292559 g)) I l) /
      aeval (v779970 t ϑ) (w788420 𝒮 w292559 * w866497 𝒮 w292559 I) =
      (𝒮.w481404 (algebraMap k K ∘ w292559) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (w292559 g)) 0) l *
          𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ I -
        ∑ i, 𝒮.w481404 (algebraMap k K ∘ w292559) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (w292559 g)) 0) (I i) *
          𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ (Function.update I i l)) / 𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ I := by
    have hnum : aeval (v779970 t ϑ) (w743162 𝒮 w292559 (fun g => D (w292559 g)) I l) =
        aeval (v779970 t ϑ) (w788420 𝒮 w292559) ^ (s + 1) *
        (𝒮.w481404 (algebraMap k K ∘ w292559) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (w292559 g)) 0) l *
          𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ I -
        ∑ i, 𝒮.w481404 (algebraMap k K ∘ w292559) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (w292559 g)) 0) (I i) *
          𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ (Function.update I i l)) := by
      simp only [w743162, map_sub, map_mul, map_sum, ← w463900, ← w159613]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hden : aeval (v779970 t ϑ) (w788420 𝒮 w292559 * w866497 𝒮 w292559 I) =
        aeval (v779970 t ϑ) (w788420 𝒮 w292559) ^ (s + 1) * 𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ I := by
      rw [map_mul, ← w159613]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hP)]
  by_contra hnot
  have hnot' : ¬ IsIntegral (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (v779970 t ϑ) (w866497 𝒮 w292559 I') / aeval (v779970 t ϑ) (w866497 𝒮 w292559 I)))
      (aeval (v779970 t ϑ) (w743162 𝒮 w292559 (fun g => D (w292559 g)) I l) /
        aeval (v779970 t ϑ) (w788420 𝒮 w292559 * w866497 𝒮 w292559 I)) :=
    fun h => hnot (w438573 κ' (fun x hx => (hκ' x).1 hx) _ _ h)
  have w153802 : (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (v779970 t ϑ) (w866497 𝒮 w292559 I') / aeval (v779970 t ϑ) (w866497 𝒮 w292559 I))).FG := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, w287946, w873977, w550570⟩ := hLog K κ' hfg _ w153802 _ hnot'
  have hpres : w850248.v901424 κ' δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hκ' x).1 hx
    rw [hδ]; exact (hκ' _).2 ⟨_, rfl⟩
  obtain ⟨E, hE, w610154⟩ := w550570 δ hpres
  have hdc : ((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ (algebraMap k K ∘ w292559) =
      algebraMap k K ∘ fun g => D (w292559 g) := by
    funext g
    simp only [Function.comp_apply, Derivation.restrictScalars_apply, Derivation.coe_sub, Pi.sub_apply, hδ,
      hE _ ((hκ' _).2 ⟨_, rfl⟩), sub_zero]
  have hw : ∀ l', 𝒮.w481404 (algebraMap k K ∘ w292559) t ϑ
      (Sum.elim (algebraMap k K ∘ fun g => D (w292559 g)) (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t)) l' ∈ O := by
    intro l'
    rw [← hdc, w890495 𝒮 w335059 _ _ t ϑ w547309 hW' hB l' (hA l')]
    exact w610154 _
  apply w873977
  rw [hV, w877327 𝒮 (algebraMap k K ∘ w292559) t ϑ I _ 0
    (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t) l, sub_div, Finset.sum_div]
  refine sub_mem ?_ (sum_mem fun i _ => ?_)
  · rw [mul_div_assoc, div_self w438260, mul_one]; exact hw l
  · rw [mul_div_assoc]
    refine mul_mem (hw _) ?_
    have : 𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ (Function.update I i l) / 𝒮.v015178 (algebraMap k K ∘ w292559) t ϑ I =
        aeval (v779970 t ϑ) (w866497 𝒮 w292559 (Function.update I i l)) / aeval (v779970 t ϑ) (w866497 𝒮 w292559 I) := by
      rw [← w159613, ← w159613, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
    rw [this]
    exact w287946 _ (Algebra.subset_adjoin ⟨_, rfl⟩)

abbrev w313293 (ϑ : w286863 k s) : IntermediateField k (w286863 k s) :=
  IntermediateField.adjoin k (Set.range w922381 ∪ {ϑ})

def w452074 (ϑ : w286863 k s) : Fin s → w313293 ϑ :=
  fun i => ⟨w922381 i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩

def w408085 (ϑ : w286863 k s) : w313293 ϑ :=
  ⟨ϑ, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩

omit [CharZero k] in
theorem w033066 (ϑ : w286863 k s) :
    (w313293 ϑ).val ∘ v779970 (w452074 ϑ) (w408085 ϑ) = v779970 w922381 ϑ := by
  funext o
  cases o <;> rfl

omit [CharZero k] in
theorem w505867 (ϑ : w286863 k s) (p : MvPolynomial (Option (Fin s)) k) :
    (w313293 ϑ).val (aeval (v779970 (w452074 ϑ) (w408085 ϑ)) p) = aeval (v779970 w922381 ϑ) p := by
  rw [MvPolynomial.comp_aeval_apply, ← w033066 ϑ]
  rfl

abbrev v573760 (K : Type) [Field K] [CharZero K] [Algebra k K] : IntermediateField ℚ K :=
  (⊥ : IntermediateField k K).restrictScalars ℚ

theorem w760958 {K : Type} [Field K] [CharZero K] [Algebra k K] (x : K) :
    x ∈ v573760 (k := k) K ↔ x ∈ Set.range (algebraMap k K) := by
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]

theorem w509663 (ϑ : w286863 k s) :
    (⊤ : IntermediateField (v573760 (k := k) (w313293 ϑ)) (w313293 ϑ)).FG := by
  classical
  refine ⟨(Finset.univ.image (w452074 ϑ)) ∪ {w408085 ϑ}, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine IntermediateField.adjoin_induction (p := fun y hy => (⟨y, hy⟩ : w313293 ϑ) ∈
    IntermediateField.adjoin (v573760 (k := k) (w313293 ϑ))
      (↑((Finset.univ.image (w452074 ϑ)) ∪ {w408085 ϑ}) : Set (w313293 ϑ))) k ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨i, rfl⟩ | rfl)
    · exact IntermediateField.subset_adjoin _ _ (by simp [w452074])
    · exact IntermediateField.subset_adjoin _ _ (by simp [w408085])
  · intro a
    have hmem : (algebraMap k (w313293 ϑ) a) ∈ v573760 (k := k) (w313293 ϑ) :=
      (w760958 _).2 ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : v573760 (k := k) (w313293 ϑ))
  · intro y z hy hz w978985 w044465
    exact IntermediateField.add_mem _ w978985 w044465
  · intro y hy w978985
    exact IntermediateField.inv_mem _ w978985
  · intro y z hy hz w978985 w044465
    exact IntermediateField.mul_mem _ w978985 w044465

omit [CharZero k] in
theorem w748186 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (R : Set A) {x : A} (hx : IsIntegral (Algebra.adjoin k R) x) : IsIntegral (Algebra.adjoin k (f '' R)) (f x) := by
  have hle : ∀ a : Algebra.adjoin k R, f a ∈ Algebra.adjoin k (f '' R) := fun a => by
    rw [← AlgHom.map_adjoin]
    exact ⟨a, a.2, rfl⟩
  refine IsIntegral.map_of_comp_eq (((f.comp (Algebra.adjoin k R).val).codRestrict _ hle).toRingHom)
    f.toRingHom ?_ hx
  ext a
  rfl

theorem w499706 (hLog : w850248.w791401) (w241891 : w850248.w248227)
    (w251088 : w850248.w469660) (w335059 : w564701) (hfg : (⊤ : IntermediateField ℚ k).FG)
    (D : Derivation ℚ k k) (ϑ : w286863 k s) (hW : aeval (v779970 w922381 ϑ) (subst w292559 𝒮.W) = 0)
    (I : Fin s → σ ⊕ Fin r) (hd : aeval (v779970 w922381 ϑ) (w788420 𝒮 w292559 * w866497 𝒮 w292559 I) ≠ 0)
    (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (v779970 w922381 ϑ) (w866497 𝒮 w292559 I') / aeval (v779970 w922381 ϑ) (w866497 𝒮 w292559 I)))
      (aeval (v779970 w922381 ϑ) (w743162 𝒮 w292559 (fun g => D (w292559 g)) I l) /
        aeval (v779970 w922381 ϑ) (w788420 𝒮 w292559 * w866497 𝒮 w292559 I)) := by
  obtain ⟨δ, hδ⟩ := w569889 w241891 w251088 hfg D (w313293 ϑ)
  have hW' : aeval (v779970 (w452074 ϑ) (w408085 ϑ)) (subst w292559 𝒮.W) = 0 := by
    apply Subtype.val_injective
    exact (w505867 ϑ _).trans hW
  have hd' : aeval (v779970 (w452074 ϑ) (w408085 ϑ)) (w788420 𝒮 w292559 * w866497 𝒮 w292559 I) ≠ 0 := by
    intro h
    apply hd
    rw [← w505867, h]
    rfl
  have key := w153783 𝒮 w292559 hLog w335059 (v573760 (k := k) (w313293 ϑ)) w760958
    (w509663 ϑ) D δ hδ (w452074 ϑ) (w408085 ϑ) hW' I hd' l
  have w428092 := w748186 (w313293 ϑ).val _ key
  have w181343 : (w313293 ϑ).val '' (Set.range fun I' =>
      aeval (v779970 (w452074 ϑ) (w408085 ϑ)) (w866497 𝒮 w292559 I') /
        aeval (v779970 (w452074 ϑ) (w408085 ϑ)) (w866497 𝒮 w292559 I)) =
      Set.range fun I' => aeval (v779970 w922381 ϑ) (w866497 𝒮 w292559 I') / aeval (v779970 w922381 ϑ) (w866497 𝒮 w292559 I) := by
    rw [← Set.range_comp]
    congr 1
    funext I'
    rw [Function.comp_apply, map_div₀, w505867, w505867]
  rw [w181343, map_div₀, w505867, w505867] at w428092
  exact w428092
end w597018
end w439130.v262029.w988133.v645707.w238577.w597018
