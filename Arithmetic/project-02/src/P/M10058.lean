import P.M00195
import P.M49748
noncomputable section
namespace w439130.w618655.w504458
open MvPolynomial w902588 IntermediateField

abbrev w169351 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem w350198 {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] (rename w169351 f) = aeval ![b, a] f := by
  rw [aeval_rename, show (![a, b] ∘ w169351 : Fin 2 → K) = ![b, a] from by funext j; fin_cases j <;> rfl]

theorem w447540 {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : Irreducible (rename w169351 G) :=
  (MulEquiv.irreducible_iff (renameEquiv ℂ w169351).toMulEquiv).2 hG

theorem w028786 (f : MvPolynomial (Fin 2) ℂ) : rename w169351 (rename w169351 f) = f := by
  rw [rename_rename]
  have : (w169351 ∘ w169351 : Fin 2 → Fin 2) = id := by funext j; fin_cases j <;> rfl
  rw [this, rename_id_apply]

theorem w869949 {G H : MvPolynomial (Fin 2) ℂ} (h : rename w169351 G ∣ rename w169351 H) : G ∣ H := by
  have := map_dvd (rename w169351 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) h
  rwa [w028786, w028786] at this

theorem w845403 {K : Type} (z : Fin 2 → K) : ![z 0, z 1] = z := by
  funext j; fin_cases j <;> rfl

theorem w924172 (C : w523303) : ∃ j, ∀ c : ℂ, C.z j ≠ algebraMap ℂ C.K c := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, -⟩ := C.w482450.w059386
  have hle : adjoin ℂ (Set.range C.z) ≤ ⊥ := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := h j
    rw [hc]; exact IntermediateField.algebraMap_mem _ c
  rw [C.top] at hle
  have hxb : x ∈ (⊥ : IntermediateField ℂ C.K) := hle (mem_top (x := x))
  obtain ⟨c, rfl⟩ := mem_bot.1 hxb
  exact hx (isAlgebraic_algebraMap c)

theorem w010717 (C : w523303) {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (h0 : aeval C.z G = 0) {H : MvPolynomial (Fin 2) ℂ} (hH : aeval C.z H = 0) : G ∣ H := by
  rw [← w845403 C.z] at h0 hH
  by_cases h1 : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c
  · exact w050448 _ _ (w740290 h1) hG h0 hH
  · obtain ⟨j, hj⟩ := w924172 C
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj h1
    subst hj0
    apply w869949
    refine w050448 (C.z 1) (C.z 0) (w740290 hj) (w447540 hG) ?_ ?_
    · rw [w350198]; exact h0
    · rw [w350198]; exact hH

theorem v572746 (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![0, c + 1]) h
  simp at this

theorem w846263 (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem w992408 {G H : MvPolynomial (Fin 2) ℂ} (h : G ∣ H) (hH : H ≠ 0) (j : Fin 2) :
    G.degreeOf j ≤ H.degreeOf j := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  omega

section
variable {K : Type} [Field K] [Algebra ℂ K] (z : Fin 2 → K) (G : MvPolynomial (Fin 2) ℂ)

theorem w058800 (hG : Irreducible G) (w441061 : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) (w795580 : 0 < G.degreeOf 0) :
    Transcendental ℂ (z 1) ∧ FiniteDimensional ℂ⟮z 1⟯ K := by
  have w592256 : Transcendental ℂ (z 1) := by
    intro ha
    obtain ⟨c, hc⟩ := w979372 ha
    have hd : G ∣ X 1 - MvPolynomial.C c := (w441061 _).1 (by simp [hc])
    have := w992408 hd (v572746 c) 0
    rw [w846263] at this
    omega
  refine ⟨w592256, ?_⟩
  let F := ℂ⟮z 1⟯
  let w : F := ⟨z 1, mem_adjoin_simple_self ℂ (z 1)⟩
  let φ : MvPolynomial (Fin 1) ℂ →+* F := (aeval fun _ : Fin 1 => w).toRingHom
  have hcomp : (algebraMap F K).comp φ = (aeval fun _ : Fin 1 => z 1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ, w]
  have hinj : Function.Injective ((algebraMap F K).comp φ) := by
    rw [hcomp]
    have h := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => z 1)).2 w592256
    exact algebraicIndependent_iff_injective_aeval.1 h
  have hφ : Function.Injective φ := fun a b h => hinj (by simp only [RingHom.comp_apply, h])
  let P := (finSuccEquiv ℂ 1 G).map φ
  have hP0 : P ≠ 0 := by
    intro h
    have : finSuccEquiv ℂ 1 G = 0 :=
      Polynomial.map_injective φ hφ (by rw [Polynomial.map_zero]; exact h)
    exact hG.ne_zero ((finSuccEquiv ℂ 1).injective (by rw [this, map_zero]))
  have hPe : Polynomial.aeval (z 0) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← w699844, w845403]
    exact (w441061 G).2 dvd_rfl
  have ha : IsAlgebraic F (z 0) := ⟨P, hP0, hPe⟩
  have hint : IsIntegral F (z 0) := ha.isIntegral
  have hfd : FiniteDimensional F F⟮z 0⟯ := adjoin.finiteDimensional hint
  have w578022 : F⟮z 0⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, ← htop]
    congr 1
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    tauto
  rw [w578022] at hfd
  exact LinearEquiv.finiteDimensional (topEquiv (F := F) (E := K)).toLinearEquiv

theorem w323094 (hG : Irreducible G) (w441061 : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) : w030724 ℂ K := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases h0 : 0 < G.degreeOf 0
  · exact ⟨z 1, w058800 z G hG w441061 htop h0⟩
  · have h1 : 0 < G.degreeOf 1 := by
      by_contra h1
      have hj : ∀ j, G.degreeOf j ≤ 0 := by
        intro j; fin_cases j
        · exact Nat.le_of_not_lt h0
        · exact Nat.le_of_not_lt h1
      have hc := w096983 G 0 hj
      simp [w455305] at hc
      rw [← hc] at hG
      exact hG.not_isUnit ((v176407 _).2 ⟨_, fun h => hG.ne_zero (by rw [h, map_zero]), rfl⟩)
    have hd : 0 < (rename w169351 G).degreeOf 0 := by
      have := degreeOf_rename_of_injective (Equiv.injective w169351) (p := G) 1
      rw [show w169351 1 = 0 from rfl] at this
      rw [this]; exact h1
    have w759481 : ∀ f, aeval (z ∘ w169351) f = 0 ↔ rename w169351 G ∣ f := by
      intro f
      rw [← aeval_rename, w441061]
      constructor
      · intro h; have := map_dvd (rename w169351 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [w028786] at this
      · intro h; have := map_dvd (rename w169351 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [w028786] at this
    have w578022 : adjoin ℂ (Set.range (z ∘ w169351)) = ⊤ := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, htop]
    exact ⟨z 0, w058800 (z ∘ w169351) (rename w169351 G) (w447540 hG) w759481 w578022 hd⟩
end

section
variable (G : MvPolynomial (Fin 2) ℂ) [hp : (Ideal.span {G}).IsPrime]

abbrev Q := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {G}

def gen (j : Fin 2) : FractionRing (Q G) := algebraMap (Q G) _ (Ideal.Quotient.mk _ (X j))

theorem w347076 (f : MvPolynomial (Fin 2) ℂ) :
    aeval (gen G) f = algebraMap (Q G) (FractionRing (Q G)) (Ideal.Quotient.mk _ f) := by
  have : (aeval (gen G) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G)) =
      (IsScalarTower.toAlgHom ℂ (Q G) (FractionRing (Q G))).comp (Ideal.Quotient.mkₐ ℂ _) :=
    MvPolynomial.algHom_ext fun i => by simp [gen]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G) => φ f) this

theorem w288184 (f : MvPolynomial (Fin 2) ℂ) : aeval (gen G) f = 0 ↔ G ∣ f := by
  rw [w347076, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h; exact IsFractionRing.injective (Q G) (FractionRing (Q G)) (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

theorem w646065 : adjoin ℂ (Set.range (gen G)) = ⊤ := by
  rw [eq_top_iff]
  intro k _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Q G) k
  have hm : ∀ a : Q G, algebraMap (Q G) (FractionRing (Q G)) a ∈ adjoin ℂ (Set.range (gen G)) := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← w347076]
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  exact div_mem (hm a) (hm b)
end

def w804694 (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) : w523303 :=
  haveI : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  { K := FractionRing (Q G)
    w482450 := w323094 (gen G) G hG (w288184 G) (w646065 G)
    z := gen G
    top := w646065 G }

theorem w578982 (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) :
    aeval (w804694 G hG).z G = 0 := by
  have : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  exact (w288184 G G).2 dvd_rfl

end w439130.w618655.w504458
