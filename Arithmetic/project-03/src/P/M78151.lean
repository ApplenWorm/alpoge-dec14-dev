module
public import P.M61307
public import P.M33533
public import P.M45443
public import P.M32284

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w217716.w115538
open NumberField IsDedekindDomain Module KaehlerDifferential w150362
open scoped Nat

section w738162
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem w743698 (O : Subring K) (v : Fin n → V) (α : Fin n → Fin n → K)
    (hα : ∀ i k, α i k ∈ O) : ∃ F ∈ O,
    exteriorPower.ιMulti K n (fun i => ∑ k, α i k • v k) = F • exteriorPower.ιMulti K n v := by
  classical
  have hsum := (exteriorPower.ιMulti K n (M := V)).toMultilinearMap.map_sum (fun i k => α i k • v k)
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  have key : ∀ s : Fin n → Fin n, ∃ F ∈ O,
      exteriorPower.ιMulti K n (fun i => α i (s i) • v (s i)) = F • exteriorPower.ιMulti K n v := by
    intro s
    rw [AlternatingMap.map_smul_univ]
    by_cases hs : Function.Injective s
    · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
      have w333519 : (fun i => v (s i)) = v ∘ σ := rfl
      refine ⟨(∏ i, α i (s i)) * ((Equiv.Perm.sign σ : ℤ) : K),
        O.mul_mem (O.prod_mem fun i _ => hα _ _) (intCast_mem O _), ?_⟩
      rw [w333519, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_smul]
    · have w573381 : ¬Function.Injective (fun i => v (s i)) := fun h => hs h.of_comp
      exact ⟨0, O.zero_mem, by
        rw [AlternatingMap.map_eq_zero_of_not_injective _ _ w573381, smul_zero, zero_smul]⟩
  choose F hF heq using key
  exact ⟨∑ s, F s, O.sum_mem fun s _ => hF s, by
    rw [hsum, Finset.sum_smul]; exact Finset.sum_congr rfl fun s _ => heq s⟩

end w738162

theorem w164412 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (O : Subring K) (T : Fin g → K)
    (w477261 : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧ D L K f = ∑ i, a i • D L K (T i))
    (ω : ⋀[K]^g Ω[K⁄L]) (h : w620455 L (O : Set K) ω) :
    ∃ F ∈ O, ω = F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := h
  have key : ∀ j, ∃ F ∈ O, exteriorPower.ιMulti K g (fun i => D L K (f j i)) =
      F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
    intro j
    choose α hα hD using fun i => w477261 (f j i) ((hmem j).2 i)
    obtain ⟨F, hF, w826622⟩ := w743698 O (fun i => D L K (T i)) α hα
    refine ⟨F, hF, ?_⟩
    rw [← w826622]
    congr 1
    funext i
    exact hD i
  choose F hF heq using key
  refine ⟨∑ j, a j * F j, O.sum_mem fun j _ => O.mul_mem (hmem j).1 (hF j), ?_⟩
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [heq j, smul_smul]

section w400494
variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  [Algebra K K']

theorem w994791 (j : L →+* L')
    (hj : w765773 j (algebraMap L K) (algebraMap L' K') (algebraMap K K')) :
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ := by
  set A := IntermediateField.adjoin L' (Set.range (algebraMap K K'))
  have hsub : Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) ≤
      A.toSubfield := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      exact A.algebraMap_mem l
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hj.2.2] at hsub
  exact eq_top_iff.mpr fun z _ => hsub (Subfield.mem_top z)

theorem w580578 [NumberField L] [NumberField L'] {g : ℕ}
    (m₀ : w219925 L K g) (j : L →+* L')
    (hj : w765773 j (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (halg : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) :
    ∃ B : Basis (Fin g) K' Ω[K'⁄L'], ∀ i, B i = D L' K' (algebraMap K K' (m₀.coord i : K)) := by
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : FiniteDimensional L L' := FiniteDimensional.right ℚ L L'
  have htop := w994791 j hj
  have w291879 := w304846.w144675 (K := L) (E := K) (F := L')
    fun x hx => halg x hx.isAlgebraic
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) :=
    w304846.w950644 w291879 (Algebra.TensorProduct.productMap _ _).toRingHom
  have hx := w158905 (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis
    hinj htop
  exact w687197 _ hx.1
    (w831356 (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis.isAlgebraic_field
      htop)

end w400494

theorem w100392 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (u : Fin g → K') (u₀ : Fin g → L') (r : ℕ) (hr : (r : K') ≠ 0 ∨ g = 0) :
    exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) = ((r : K') ^ g) •
      exteriorPower.ιMulti K' g (fun i => D L' K' ((u i - algebraMap L' K' (u₀ i)) / r)) := by
  rcases hr with hr | rfl
  · have hinv : ((r : K'))⁻¹ = algebraMap L' K' ((r : L'))⁻¹ := by rw [map_inv₀, map_natCast]
    have hT : (fun i => D L' K' (u i)) =
        fun i => (r : K') • D L' K' ((u i - algebraMap L' K' (u₀ i)) / r) := by
      funext i
      rw [div_eq_mul_inv, hinv, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add,
        map_sub, Derivation.map_algebraMap, sub_zero, smul_smul, ← hinv, mul_inv_cancel₀ hr,
        one_smul]
    rw [hT, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [pow_zero, one_smul]
    congr 1
    funext i
    exact i.elim0

theorem w341941 : w217716.w115538 := by
  intro w860386 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ hy hInt w365541 halg L' K' _ _ _ _ _ j hj w'
    ⟨w141433, u₀, r, O, hdvd, w824370, hx0, w831384, w003287⟩ c hc
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' :=
    ((algebraMap (w508860 hM ρ) K').comp (algebraMap L (w508860 hM ρ))).toAlgebra
  haveI : IsScalarTower L (w508860 hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have w005394 : ∀ x : L, algebraMap L K' x = algebraMap L' K' (j x) := fun x => RingHom.congr_fun hj.1 x
  obtain ⟨B, hB⟩ := w580578 m₀ j hj halg
  have he : exteriorPower.ιMulti K' g B ≠ 0 := w552800 B
  set κ := algebraMap (w508860 hM ρ) K' (m₀.coeff : w508860 hM ρ) with w615772
  have hκ : κ ≠ 0 := by
    rw [w615772]
    refine (map_ne_zero_iff _ (algebraMap (w508860 hM ρ) K').injective).2 ?_
    intro h
    exact m₀.coeff_ne_zero (by simpa using h)
  have w685449 : m₀.w876779 L' K' = κ • exteriorPower.ιMulti K' g B := by
    rw [w219925.w876779]
    congr 2
    funext i
    exact (hB i).symm
  have w328282 : m₀.w876779 L' K' ≠ 0 := by
    rw [w685449]
    exact smul_ne_zero hκ he
  set u : Fin g → K' := fun i => w587932 hM ρ (w141433 i.succ) / w587932 hM ρ (w141433 0)
    with w428303
  set T : Fin g → K' := fun i => (u i - algebraMap L' K' (u₀ i)) / r with w921673
  have hr : (r : K') ≠ 0 ∨ g = 0 := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · exact Or.inr hg
    · refine Or.inl (Nat.cast_ne_zero.2 ?_)
      rintro rfl
      rw [zero_pow hg.ne'] at hdvd
      exact pow_ne_zero _ (Nat.factorial_ne_zero δ) (zero_dvd_iff.1 hdvd)
  have w575570 := w100392 u u₀ r hr
  set τ := B.det fun i => D L' K' (T i) with w536454
  have w432260 : exteriorPower.ιMulti K' g (fun i => D L' K' (T i)) = τ • exteriorPower.ιMulti K' g B :=
    w837884 B _
  have hreg : w620455 L' (O : Set K') (algebraMap L' K' c • m.w876779 L' K') :=
    hc O w003287.smooth fun x => O.algebraMap_mem x
  obtain ⟨w609625, hFc, w839783⟩ := w164412 O.toSubring T w003287.span _ hreg
  have w976298 := w860386 g L (w508860 hM ρ) m m₀ a L' K' w365541
  have w036682 : algebraMap L' K' c * algebraMap L' K' (j a) * κ = w609625 * τ := by
    apply smul_left_injective K' he
    simp only
    rw [w976298, w685449, w432260, smul_smul, smul_smul, w005394] at w839783
    rw [smul_smul] at w839783
    rw [← w839783, mul_assoc]
  have hy' : (fun b => j (y b)) ≠ 0 := by
    intro h
    apply hy
    funext b
    exact j.injective (by simpa using congrFun h b)
  obtain ⟨b, hyb, -, w593853⟩ := w187880 w' (fun b => j (y b)) hy'
  have w112671 : j (y b) ≠ 0 := hyb
  have w793801 : y b ≠ 0 := fun h => w112671 (by simp [h])
  set Y := algebraMap L' K' (j (y b)) with w474468
  have hY : Y ≠ 0 := (map_ne_zero_iff _ (algebraMap L' K').injective).2 hyb
  set β := (r : K') ^ g * τ / (Y ^ 2 * κ) with w181592
  have hβ : exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) =
      β • (algebraMap L K' (y b ^ 2) • m₀.w876779 L' K') := by
    rw [w575570, w432260, w685449, smul_smul, smul_smul, smul_smul, w005394, map_pow, map_pow]
    congr 1
    rw [w181592, ← w474468]
    field_simp
  have hI := hInt L' K' b w141433 β w793801 hx0 w328282 hβ
  let w056356 : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := w003287.smooth.1 }
  have hcst : ∀ e : L', w'.valuation L' e ≤ 1 → algebraMap L' K' e ∈ w056356 :=
    fun e he => (w003287.above e).2 he
  have w205049 : (N₁ : K') * β ∈ w056356 := by
    refine w920724 w056356 _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨w707046, rfl⟩) | ⟨c', rfl⟩) | ⟨c', rfl⟩))
    · exact hcst _ (w'.valuation_le_one ⟨(e : L'), e.2⟩)
    · exact hcst _ (w824370 _ _)
    · show algebraMap L K' (y c' / y b) ∈ w056356
      rw [w005394, map_div₀]
      exact hcst _ (by simpa using w593853 c')
    · exact w831384 c'
  have hz : algebraMap L' K' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) =
      w609625 * ((N₁ : K') * β) := by
    rw [w181592]
    simp only [map_div₀, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow, ← w474468]
    field_simp
    linear_combination ((N₁ : K') * (r : K') ^ g) * w036682
  have w107972 : w'.valuation L' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) ≤ 1 :=
    (w003287.above _).1 (hz ▸ O.mul_mem hFc w205049)
  obtain ⟨q, hq⟩ := hdvd
  have w094685 : w'.valuation L' (q : L') ≤ 1 := by simpa using w'.valuation_le_one (q : 𝓞 L')
  refine ⟨b, ?_⟩
  have hsplit : c * j (a * ((N₁ * δ ! ^ (6 * g) : ℕ) : L)) =
      (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) * (q : L') * j (y b) ^ 2 := by
    rw [hq]
    simp only [map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow]
    field_simp <;> ring
  rw [hsplit, map_mul, map_mul]
  calc _ ≤ 1 * 1 * w'.valuation L' (j (y b)) ^ 2 := by
        rw [map_pow]; exact mul_le_mul' (mul_le_mul' w107972 w094685) le_rfl
    _ = _ := by rw [one_mul, one_mul]

end w439130.w611278.w681870.w217716.w115538
