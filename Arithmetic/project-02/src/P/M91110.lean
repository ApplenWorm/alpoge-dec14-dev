import P.M32220
import P.M83051

namespace w439130.w902588

open scoped Classical TensorProduct

namespace w357421

variable {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
  [Algebra k' F'] [Algebra F F']

private noncomputable def w062865
    (h : ∀ P : w877358 k F, ∃! P' : w877358 k' F', P'.R.comap (algebraMap F F') = P.R)
    (P : w877358 k F) : w877358 k' F' :=
  (h P).exists.choose

variable (h : ∀ P : w877358 k F, ∃! P' : w877358 k' F', P'.R.comap (algebraMap F F') = P.R)

private theorem w504586 (P : w877358 k F) :
    (w062865 h P).R.comap (algebraMap F F') = P.R :=
  (h P).exists.choose_spec

private theorem w877715 {P : w877358 k F} {P' : w877358 k' F'}
    (hP : P'.R.comap (algebraMap F F') = P.R) : P' = w062865 h P :=
  (h P).unique hP (w504586 h P)

private theorem w324104 [w030724 k F] : Function.Injective (w062865 h) := by
  intro P Q hPQ
  apply w877358.w906786
  rw [← w504586 h P, ← w504586 h Q, hPQ]

private noncomputable def w840498 (E : v211053 k F) : v211053 k' F' :=
  E.mapDomain (w062865 h)

private theorem w812977 [w030724 k F] (E : v211053 k F) (P : w877358 k F) :
    w840498 h E (w062865 h P) = E P :=
  Finsupp.mapDomain_apply_of_injective (w324104 h) E P

private theorem w583238 (E : v211053 k F) {P' : w877358 k' F'}
    (hP' : ∀ P : w877358 k F, P'.R.comap (algebraMap F F') ≠ P.R) : w840498 h E P' = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨P, rfl⟩
  exact hP' P (w504586 h P)

private theorem w352413 [w030724 k F] (E : v211053 k F) (E' : v211053 k' F')
    (h1 : ∀ (P : w877358 k F) (P' : w877358 k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P)
    (h2 : ∀ P' : w877358 k' F', (∀ P : w877358 k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      E' P' = 0) :
    E' = w840498 h E := by
  ext P'
  by_cases hex : ∃ P : w877358 k F, P'.R.comap (algebraMap F F') = P.R
  · obtain ⟨P, hP⟩ := hex
    rw [h1 P P' hP, w877715 h hP, w812977]
  · simp only [not_exists] at hex
    rw [h2 P' hex, w583238 h E hex]

private theorem w672947 (E : v211053 k F) : (w840498 h E).v957260 = E.v957260 := by
  unfold w840498 v211053.v957260
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

private theorem w780690 (E : v211053 k F) (P : w877358 k F) (n : ℤ) :
    w840498 h (E + Finsupp.single P n) = w840498 h E + Finsupp.single (w062865 h P) n := by
  unfold w840498
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private theorem w221478 (P : w877358 k F) (n : ℤ) :
    v211053.v957260 (Finsupp.single P n : v211053 k F) = n := by
  unfold v211053.v957260
  exact Finsupp.sum_single_index rfl

private theorem w073840 {D : v211053 k F} (hD : 0 ≤ D) : 0 ≤ D.v957260 :=
  Finsupp.sum_nonneg fun P _ => hD P

variable [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [w030724 k F] [w030724 k' F']

private theorem w844979 (hPl : w287096) (hR : w420554) (hc : w643451 k F k' F')
    {P : w877358 k F} {P' : w877358 k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.v121985 (algebraMap F F' f) = P.v121985 f := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, w472461⟩ | hreg
  · have hQP : Q = P := w877358.w906786 (hQ.symm.trans hP)
    subst hQP
    exact w472461 f
  · exfalso
    apply P.ne_top
    rw [eq_top_iff]
    intro a _
    rw [← hP, ValuationSubring.mem_comap]
    exact (hR k' F' P' _).2 (hreg a)

private theorem w035965 (hPl : w287096) (hR : w420554) (hc : w643451 k F k' F')
    {P : w877358 k F} {P' : w877358 k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (n : ℤ)
    (f : F) : P'.v494659 n (algebraMap F F' f) ↔ P.v494659 n f := by
  unfold w877358.v494659
  rw [w844979 hPl hR hc hP f, map_eq_zero_iff _ (algebraMap F F').injective]

private theorem w279736 (hPl : w287096) (hc : w643451 k F k' F')
    {P' : w877358 k' F'} (hP' : ∀ P : w877358 k F, P'.R.comap (algebraMap F F') ≠ P.R) (f : F) :
    P'.v494659 0 (algebraMap F F' f) := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, _⟩ | hreg
  · exact absurd hQ (hP' Q)
  · exact hreg f

private theorem w906212 (hPl : w287096) (hR : w420554) (hc : w643451 k F k' F')
    (hI : w312677) (E : v211053 k F) (f : F) :
    algebraMap F F' f ∈ w169090 k' (w840498 h E) ↔ f ∈ w169090 k E := by
  rw [hI k' F', hI k F]
  constructor
  · intro hf P
    have hP := hf (w062865 h P)
    rwa [w812977, w035965 hPl hR hc (w504586 h P)] at hP
  · intro hf P'
    by_cases hex : ∃ P : w877358 k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [w877715 h hP, w812977,
        w035965 hPl hR hc (w504586 h P)]
      exact hf P
    · simp only [not_exists] at hex
      rw [w583238 h E hex, neg_zero]
      exact w279736 hPl hc hex f


private theorem w123271 (hPl : w287096) (hR : w420554) (hc : w643451 k F k' F')
    (hI : w312677) (w674138 : w246001) (E : v211053 k F) :
    Module.finrank k (w169090 k E) ≤ Module.finrank k' (w169090 k' (w840498 h E)) := by
  have := w674138 k F E
  have := w674138 k' F' (w840498 h E)
  let φ : k' ⊗[k] F →ₐ[k'] F' :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k' F') (IsScalarTower.toAlgHom k F F')
  have hφ : Function.Injective φ := by
    have heq : ∀ x, φ x = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
        (IsScalarTower.toAlgHom k F F') x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [φ]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro x y hxy
    apply hc.2
    rw [← heq, ← heq, hxy]
  let ψ : k' ⊗[k] w169090 k E →ₗ[k'] F' := φ.toLinearMap ∘ₗ (w169090 k E).subtype.baseChange k'
  have hψ : Function.Injective ψ := by
    apply hφ.comp
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hrange : ∀ x, ψ x ∈ w169090 k' (w840498 h E) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hb : algebraMap F F' b ∈ w169090 k' (w840498 h E) :=
        (w906212 h hPl hR hc hI E b).2 b.2
      have hab := (w169090 k' (w840498 h E)).smul_mem a hb
      simpa [ψ, φ, Algebra.smul_def] using hab
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict (w169090 k' (w840498 h E)) ψ hrange)
    (fun x y hxy => hψ (congrArg Subtype.val hxy))
  rwa [Module.finrank_baseChange] at hle

private theorem w493921 (hPl : w287096) (hR : w420554)
    (hc : w643451 k F k' F') (hI : w312677) (w674138 : w246001) (hS : w377650) (E : v211053 k F)
    (P : w877358 k F) :
    (Module.finrank k (w169090 k (E + Finsupp.single P 1)) : ℤ) - Module.finrank k (w169090 k E) ≤
      (Module.finrank k' (w169090 k' (w840498 h (E + Finsupp.single P 1))) : ℤ) -
        Module.finrank k' (w169090 k' (w840498 h E)) := by
  have := w674138 k F (E + Finsupp.single P 1)
  have := w674138 k' F' (w840498 h (E + Finsupp.single P 1))
  have hle : E ≤ E + Finsupp.single P 1 :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hle' : w840498 h E ≤ w840498 h (E + Finsupp.single P 1) := by
    rw [w780690]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have w424931 := hS k F E _ hle
  rw [add_sub_cancel_left, w221478] at w424931
  have w464507 := Submodule.finrank_mono (w916034 hI hle')
  by_cases hlt : w169090 k E < w169090 k (E + Finsupp.single P 1)
  · obtain ⟨f, hf, hfE⟩ := SetLike.exists_of_lt hlt
    have hlt' : w169090 k' (w840498 h E) < w169090 k' (w840498 h (E + Finsupp.single P 1)) :=
      SetLike.lt_iff_le_and_exists.2 ⟨w916034 hI hle', algebraMap F F' f,
        (w906212 h hPl hR hc hI _ f).2 hf,
        fun hf' => hfE ((w906212 h hPl hR hc hI _ f).1 hf')⟩
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    omega
  · have heq : w169090 k E = w169090 k (E + Finsupp.single P 1) :=
      eq_of_le_of_not_lt (w916034 hI hle) hlt
    rw [← heq]
    omega

private theorem w554033 (hPl : w287096) (hR : w420554) (hc : w643451 k F k' F')
    (hD : w980246) (hK : w742985) (hO : w259040) (hM : w458836) (hC : w620385)
    (hP : w478370)
    (hE : w540610) (hX : w491458) (w795580 : w407845) :
    w236986 k F ≤ w236986 k' F' := by
  have h := (hPl k F k' F' ‹_› ‹_› hc).2
  obtain ⟨x, hxt, -⟩ := (‹w030724 k F›).w059386
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hx =>
    hxt (by rw [hx]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, w252782⟩ := hE k F x hxc
  obtain ⟨D', hD'⟩ := (hD k F k' F' ‹_› ‹_› hc).1 D
  let Φ : Frame k F := ⟨x, D, w252782⟩
  let Φ' : Frame k' F' := ⟨algebraMap F F' x, D', by rw [hD', w252782, map_one]⟩
  have hK1 : ∀ P : w877358 k F, Φ'.K (w062865 h P) = Φ.K P := by
    intro P
    obtain ⟨z, hz⟩ := hP k F P
    have hz' : (w062865 h P).v121985 (algebraMap F F' z) = 1 := by
      rw [w844979 hPl hR hc (w504586 h P)]
      exact hz
    rw [hK k' F' Φ' _ _ hz', hK k F Φ P z hz]
    change -((w062865 h P).v121985 (D' (algebraMap F F' z))) = -(P.v121985 (D z))
    rw [hD', w844979 hPl hR hc (w504586 h P)]
  have hK2 : ∀ P' : w877358 k' F', (∀ P : w877358 k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      0 ≤ Φ'.K P' := by
    intro P' hP'
    obtain ⟨t, ht⟩ := hP k' F' P'
    have htc : ∀ c : k', t ≠ algebraMap k' F' c := by
      intro c htc
      by_cases hc0 : c = 0
      · rw [htc, hc0, map_zero, w877358.v511322] at ht
        exact absurd ht (by norm_num)
      · rw [htc, hC k' F' P' c hc0] at ht
        exact absurd ht (by norm_num)
    obtain ⟨w063846, w378312⟩ := hE k' F' t htc
    have hx1 : D' t * w063846 (algebraMap F F' x) = 1 := by
      have h1 := congrArg (fun δ : Derivation k' F' F' => δ (algebraMap F F' x))
        (hO k' F' w063846 D' t w378312)
      simp only [Derivation.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      exact Φ'.hD
    have hreg : w063846 (algebraMap F F' x) ∈ P'.R := by
      have hX' := (hX k' F' P' t (w063846.restrictScalars ℤ) 0 ht (by intro c; simp)).1
      have w264725 := hX'.2 (by simp [w378312])
      exact w264725 _ ((hR k' F' P' _).2 (w279736 hPl hc hP' x))
    have w713276 : w063846 (algebraMap F F' x) ≠ 0 := right_ne_zero_of_mul_eq_one hx1
    have w472461 := hM k' F' P' _ _ (left_ne_zero_of_mul_eq_one hx1) w713276
    rw [hx1, w877358.v976526 P' hM] at w472461
    rcases (hR k' F' P' _).1 hreg with h0 | h0
    · exact absurd h0 w713276
    rw [hK k' F' Φ' P' t ht]
    change 0 ≤ -P'.v121985 (D' t)
    omega
  have hdiff : 0 ≤ Φ'.K - w840498 h Φ.K := by
    intro P'
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, sub_nonneg]
    by_cases hex : ∃ P : w877358 k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [w877715 h hP, w812977, hK1]
    · simp only [not_exists] at hex
      rw [w583238 h _ hex]
      exact hK2 P' hex
  have w416158 := w073840 hdiff
  rw [v211053.w670036, w672947, w795580 k F Φ, w795580 k' F' Φ'] at w416158
  omega

end w357421

open w357421 in
theorem w403412 : w980246 → w742985 → w259040 → w420554 → w458836 → w290944 → w620385 → w478370 → w424825 → w419132 → w281008 → w402676 → w491458 → w503973 → w539264 := by
  intro hD hK hO hR hM _ hC hP _ w926984 _ _ hX _ hPl hI w674138 _ w795580 w114902 hS hE k F k' F'
    _ _ _ _ _ _ _ _ _ _ _ hF hF' hc E E' h1 h2
  have h := (hPl k F k' F' hF hF' hc).2
  rw [w352413 h E E' h1 h2]
  have hg := w554033 hPl hR hc hD hK hO hM hC hP hE hX w795580
  have : Nonempty (w877358 k F) := (w926984 k F).nonempty
  obtain ⟨P₀⟩ := this
  have w974735 : ∀ n : ℕ,
      (Module.finrank k' (w169090 k' (w840498 h E)) : ℤ) - Module.finrank k (w169090 k E) ≤
        (Module.finrank k' (w169090 k' (w840498 h (E + Finsupp.single P₀ (n : ℤ)))) : ℤ) -
          Module.finrank k (w169090 k (E + Finsupp.single P₀ (n : ℤ))) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]
    | succ n ih =>
      have hsplit : E + Finsupp.single P₀ ((n + 1 : ℕ) : ℤ) =
          (E + Finsupp.single P₀ (n : ℤ)) + Finsupp.single P₀ 1 := by
        rw [add_assoc, ← Finsupp.single_add]
        push_cast
        rfl
      have w424931 := w493921 h hPl hR hc hI w674138 hS
        (E + Finsupp.single P₀ (n : ℤ)) P₀
      rw [hsplit]
      omega
  set n : ℕ := 2 * w236986 k F + 2 * w236986 k' F' + E.v957260.natAbs with hn
  set B := E + Finsupp.single P₀ (n : ℤ) with hB
  have w391557 : B.v957260 = E.v957260 + n := by rw [hB, v211053.w763942, w221478]
  have w657095 : 2 * (w236986 k F : ℤ) - 2 < B.v957260 := by omega
  have w016117 : 2 * (w236986 k' F' : ℤ) - 2 < (w840498 h B).v957260 := by
    rw [w672947]
    omega
  have hB1 := w114902 k F B w657095
  have w347809 := w114902 k' F' (w840498 h B) w016117
  rw [w672947] at w347809
  have w076856 := w123271 h hPl hR hc hI w674138 E
  have w052936 := w974735 n
  rw [← hB] at w052936
  omega

end w439130.w902588
