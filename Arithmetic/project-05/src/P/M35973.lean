module
public import P.M28698
public import P.M05425
public import P.M63048

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w628948

theorem w713358 {E L σ : Type} [Field E] [Field L] [Algebra E L] (O : ValuationSubring L)
    (hE : ∀ c, algebraMap E L c ∈ O) (y : σ → L) (hy : ∀ v, y v ∈ O) (P : MvPolynomial σ E) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy v)

theorem w945655 {E A : Type} [CommRing E] [CommRing A] [Algebra E A] {m n : ℕ} (c : Fin m → E)
    (y : Fin n → A) (F : MvPolynomial (Fin m ⊕ Fin n) E) :
    aeval y (aeval (Sum.elim (fun s => C (c s)) X) F) = aeval (Sum.elim (fun s => algebraMap E A (c s)) y) F := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext v
  cases v <;> simp

theorem w855211 {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {S : Subalgebra E K₂} (ψ : S →ₐ[E] L) (s : S) (hs : (s : K₂)⁻¹ ∈ S) (h0 : (s : K₂) ≠ 0) : ψ s ≠ 0 := by
  intro h
  have h1 : s * ⟨_, hs⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have h2 := congrArg ψ h1
  rw [map_mul, h, zero_mul, map_one] at h2
  exact zero_ne_one h2

theorem w366012 {R' : Type} [CommRing R'] {n p m' : ℕ} (l : Fin n) (w480852 : Fin p → R')
    (coef : Fin p → Fin n → R') (σ : Fin m' → Fin n) (w734711 : Fin m' → R') (w094225 : Fin n → R') :
    ∑ l', ((if l' = l then 1 else 0) - ∑ j, w480852 j * coef j l' - ∑ s, if σ s = l' then w734711 s else 0) * w094225 l' =
      w094225 l - ∑ j, w480852 j * ∑ l', coef j l' * w094225 l' - ∑ s, w734711 s * w094225 (σ s) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun l' j => w480852 j * (coef j l' * w094225 l'))]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem w332065 {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {n p m' : ℕ} (S : Subalgebra E K₂) (ψ : S →ₐ[E] L) (w : Fin n → K₂) (hw : ∀ l, w l ∈ S)
    (w487369 : ∀ a : Fin n → S, (∀ D₀ : Derivation E K₂ K₂, ∑ l, (a l : K₂) * D₀ (w l) = 0) →
      ∀ D : Derivation E L L, ∑ l, ψ (a l) * D (ψ ⟨w l, hw l⟩) = 0)
    (l : Fin n) (w480852 : Fin p → S) (coef : Fin p → Fin n → S) (σ : Fin m' → Fin n) (w734711 : Fin m' → S)
    (hK : ∀ D₀ : Derivation E K₂ K₂, D₀ (w l) =
      ∑ j, (w480852 j : K₂) * ∑ l', (coef j l' : K₂) * D₀ (w l') + ∑ s, (w734711 s : K₂) * D₀ (w (σ s)))
    (D : Derivation E L L) :
    D (ψ ⟨w l, hw l⟩) = ∑ j, ψ (w480852 j) * ∑ l', ψ (coef j l') * D (ψ ⟨w l', hw l'⟩) +
      ∑ s, ψ (w734711 s) * D (ψ ⟨w (σ s), hw (σ s)⟩) := by
  classical
  let a' : Fin n → S := fun l' =>
    (if l' = l then 1 else 0) - ∑ j, w480852 j * coef j l' - ∑ s, if σ s = l' then w734711 s else 0
  have h := w487369 a' (fun D₀ => ?_) D
  · have e := w366012 l (fun j => ψ (w480852 j)) (fun j l' => ψ (coef j l')) σ (fun s => ψ (w734711 s))
      (fun l' => D (ψ ⟨w l', hw l'⟩))
    beta_reduce at e
    simp only [a', map_sub, map_sum, map_mul, apply_ite ψ, map_one, map_zero] at h
    linear_combination h - e
  · have e := w366012 l (fun j => (w480852 j : K₂)) (fun j l' => (coef j l' : K₂)) σ (fun s => (w734711 s : K₂))
      (fun l' => D₀ (w l'))
    beta_reduce at e
    have hc : ∀ l', (a' l' : K₂) = (if l' = l then 1 else 0) - ∑ j, (w480852 j : K₂) * coef j l' -
        ∑ s, if σ s = l' then (w734711 s : K₂) else 0 := by
      intro l'
      simp [a', apply_ite Subtype.val]
    simp only [hc]
    linear_combination e + hK D₀

end w628948

theorem w627624 : w628948 := by
  intro w251088 k _ _ r ι ρ hρ ω G w217862 E K K₀ _ _ _ _ _ _ _ _ _ _ _ m p e lam w629422 o β hβ h1 h2 w737203 ζ hζ _
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨K₂, _, _, _, _, i, β₂, z', o', j₀, m', σ, A, B, w791227, w347195, hB, hℓ, w451795, hinj, w759487⟩ :=
    w628948.w278811 hρ G w217862 e lam w629422 hβ h1 h2 hζ
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  have hζ₂ : ω.w402805 w737203 ζ₂ := w628948.w864281 (i.restrictScalars k) hζ
  set t : Fin m' → K₂ := fun s => z' (σ s)
  set ℓ := aeval (Sum.elim ζ₂ β₂) (G.law j₀ o')
  obtain ⟨hb, -, w229010⟩ := w628948.w097315 (E := E) β₂
  obtain ⟨hz, -, w901570⟩ := w628948.w097315 (E := E) z'
  let w083519 : Set K₂ := Set.range ζ₂ ∪ Set.range β₂ ∪ Set.range z' ∪
    Set.range (fun x : Fin (r + 1) × Fin p => A x.1 x.2) ∪ Set.range (fun x : Fin (r + 1) × Fin m' => B x.1 x.2) ∪
    Set.range (fun l => (aeval β₂ (hb l))⁻¹) ∪ Set.range (fun l => (aeval z' (hz l))⁻¹) ∪ {ℓ⁻¹}
  let S : Subalgebra E K₂ := Algebra.adjoin E w083519
  have w044020 : ∀ x ∈ w083519, x ∈ S := fun x hx => Algebra.subset_adjoin hx
  have w431622 : ∀ l, ζ₂ l ∈ S := fun l => w044020 _ (by simp [w083519])
  have w236181 : ∀ l, β₂ l ∈ S := fun l => w044020 _ (by simp [w083519])
  have w055033 : ∀ l, z' l ∈ S := fun l => w044020 _ (by simp [w083519])
  have w001722 : ∀ l j, A l j ∈ S := fun l j => w044020 _ (by simp [w083519])
  have hBS : ∀ l s, B l s ∈ S := fun l s => w044020 _ (by simp [w083519])
  have w418262 : ∀ l, (aeval β₂ (hb l))⁻¹ ∈ S := fun l => w044020 _ (by simp [w083519])
  have w819892 : ∀ l, (aeval z' (hz l))⁻¹ ∈ S := fun l => w044020 _ (by simp [w083519])
  have w430772 : ℓ⁻¹ ∈ S := w044020 _ (by simp [w083519])
  have hfin : w083519.Finite :=
    (((((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_singleton _)
  haveI : Algebra.FiniteType E S := (Subalgebra.fg_iff_finiteType S).1 ⟨hfin.toFinset, by simp [S]⟩
  let R : Subalgebra E K₂ := (aeval (Sum.elim t ζ₂) : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E →ₐ[E] K₂).range
  have hRS : R ≤ S := by
    rintro _ ⟨F, rfl⟩
    show aeval (Sum.elim t ζ₂) F ∈ S
    induction F using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, aeval_X]
      refine S.mul_mem hp ?_
      rcases v with s | l
      · exact w055033 (σ s)
      · exact w431622 l
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  haveI : IsScalarTower E R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType E R S
  obtain ⟨f, w029106, hf⟩ := w251088 R S (Subalgebra.inclusion_injective hRS)
  obtain ⟨F, hF⟩ := f.2
  have hF0 : aeval (Sum.elim t fun l => i (ζ l)) F ≠ 0 := fun h => w029106 (Subtype.ext (hF.symm.trans h))
  obtain ⟨c, hc⟩ := w628948.w183499 i t ζ F hF0
  refine ⟨aeval (Sum.elim (fun s => C (c s)) X) F, by rwa [w628948.w945655], ?_⟩
  intro L _ _ _ _ _ x hx w255491
  rw [w628948.w945655] at w255491 ⊢
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := E) (Sum.elim t ζ₂)
    (Sum.elim (fun s => algebraMap E L (c s)) x)
    fun G' hG' => w628948.w164525 i t hinj ζ x hx c G' hG'
  have w195420 : ∀ G' : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E,
      φ ((aeval (Sum.elim t ζ₂)).rangeRestrict G') = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) G' := by
    intro G'
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v => ?_) G'
    rw [AlgHom.comp_apply, aeval_X, ← hφ v]
    congr 1
    exact Subtype.ext (by simp)
  have w369937 : f = (aeval (Sum.elim t ζ₂)).rangeRestrict F := Subtype.ext hF.symm
  have w285404 : φ f = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) F := by rw [w369937, w195420]
  obtain ⟨ψ, hψ, w005699⟩ := hf L φ.toRingHom (by show φ f ≠ 0; rw [w285404]; exact w255491)
  have w525823 : ∀ y : R, ψ (Subalgebra.inclusion hRS y) = φ y := fun y => RingHom.congr_fun hψ y
  let w430347 : S →ₐ[E] L :=
    { ψ with commutes' := fun a => (congrArg ψ (Subtype.ext rfl)).trans ((w525823 (algebraMap E R a)).trans (φ.commutes a)) }
  let w464911 : Fin (r + 1) → S := fun l => ⟨ζ₂ l, w431622 l⟩
  let w592107 : Fin (r + 1) → S := fun l => ⟨β₂ l, w236181 l⟩
  let w998085 : Fin (r + 1) → S := fun l => ⟨z' l, w055033 l⟩
  have w484250 : ∀ l, w430347 (w464911 l) = x l := by
    intro l
    have h := (w525823 ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inr l)))).trans (w195420 _)
    rw [aeval_X, Sum.elim_inr] at h
    exact (congrArg ψ (Subtype.ext (by
      show ζ₂ l = aeval (Sum.elim t ζ₂) (X (Sum.inr l))
      rw [aeval_X]; rfl))).trans h
  have w032352 : ∀ s, w430347 (w998085 (σ s)) = algebraMap E L (c s) := by
    intro s
    have h := (w525823 ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inl s)))).trans (w195420 _)
    rw [aeval_X, Sum.elim_inl] at h
    exact (congrArg ψ (Subtype.ext (by
      show z' (σ s) = aeval (Sum.elim t ζ₂) (X (Sum.inl s))
      rw [aeval_X]; rfl))).trans h
  have tr : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      w430347 (aeval u (map (algebraMap k E) P)) = aeval (fun v => w430347 (u v)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => w430347 (u v)) P, w883088.w075495]
  have w224524 : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      ((aeval u (map (algebraMap k E) P) : S) : K₂) = aeval (fun v => (u v : K₂)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => (u v : K₂)) P]
    exact (w883088.w075495 S.val u _).symm
  have w003287 : ∀ {w696705 : Fin (r + 1)} (u : Fin (r + 1) → S), ω.w402805 w696705 (fun l => (u l : K₂)) →
      ω.w402805 w696705 (fun l => w430347 (u l)) := by
    intro w696705 u hu
    refine ⟨hu.1, ?_, fun j => ?_⟩
    · show w430347 (u w696705) = 1
      rw [show u w696705 = 1 from Subtype.ext hu.2.1, map_one]
    · rw [← tr, show aeval u (map (algebraMap k E) (ρ j)) = 0 from
        Subtype.ext ((w224524 u (ρ j)).trans (hu.2.2 j)), map_zero]
  have hxc : ω.w402805 w737203 x := by
    have h := w003287 w464911 hζ₂
    rwa [show (fun l => w430347 (w464911 l)) = x from funext w484250] at h
  have hbc : ω.w402805 o (fun l => w430347 (w592107 l)) := w003287 w592107 w791227
  have w528013 : ω.w402805 o' (fun l => w430347 (w998085 l)) := w003287 w998085 w347195
  have hint : ∀ {w696705 : Fin (r + 1)} {v : Fin (r + 1) → L}, ω.w402805 w696705 v → w728480 ω.Λ v :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨w322294, hpx⟩ := w473788.v294081.w345183 (ω := ω) hρ hxc.2.2 (hint hxc)
  obtain ⟨pb, hpb⟩ := w473788.v294081.w345183 (ω := ω) hρ hbc.2.2 (hint hbc)
  let uS : Fin (r + 1) ⊕ Fin (r + 1) → S := Sum.elim w464911 w592107
  have w625383 : (fun v => (uS v : K₂)) = Sum.elim ζ₂ β₂ := funext fun v => by cases v <;> rfl
  have w625572 : (fun v => w430347 (uS v)) = Sum.elim x fun l => w430347 (w592107 l) :=
    funext fun v => by cases v <;> simp [uS, w484250]
  let w477230 : Fin (r + 1) → S := fun l => aeval uS (map (algebraMap k E) (G.law j₀ l))
  have w383105 : ∀ l, (w477230 l : K₂) = aeval (Sum.elim ζ₂ β₂) (G.law j₀ l) := fun l => by
    rw [w224524, w625383]
  have w361841 : ∀ l, w430347 (w477230 l) = aeval (Sum.elim x fun l => w430347 (w592107 l)) (G.law j₀ l) := fun l => by
    rw [tr, w625572]
  have w453151 : w430347 (w477230 o') ≠ 0 :=
    w628948.w855211 w430347 (w477230 o') (by rw [w383105]; exact w430772) (by rw [w383105]; exact hℓ)
  have w960596 : ∀ l, w430347 (w998085 l) * w430347 (w477230 o') = w430347 (w477230 l) := fun l => by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, w383105, w383105]
    exact w451795 l
  have hsub := G.sound L w322294 pb x _ hpx hpb j₀ o' (by rw [← w361841]; exact w453151)
  have hη : ((G.group L).sub w322294 pb).v753664 fun l => w430347 (w998085 l) := by
    have h := hsub.smul (inv_ne_zero w453151)
    convert h using 1
    funext l
    show w430347 (w998085 l) = (w430347 (w477230 o'))⁻¹ * aeval (Sum.elim x fun l => w430347 (w592107 l)) (G.law j₀ l)
    rw [← w361841, ← w960596 l, mul_comm (w430347 (w998085 l)), ← mul_assoc, inv_mul_cancel₀ w453151, one_mul]
  have w276266 : ∀ (D : Derivation E L L) a, ω.v080867 a o' (fun l => w430347 (w998085 l)) D =
      ω.v080867 a w737203 x D - ω.v080867 a o (fun l => w430347 (w592107 l)) D :=
    fun D a => G.invariant L w322294 pb x _ _ w737203 o o' hpx hpb hη hxc hbc w528013 a (D.restrictScalars k)
  have hbL : ∀ (D : Derivation E L L) j, ∑ a, lam j a • ω.v080867 a o (fun l => w430347 (w592107 l)) D = 0 := by
    intro D j
    have hs := w229010 S w236181 w418262
      (fun l => ∑ a, lam j a • aeval w592107 (map (algebraMap k E) (ω.c a o l))) (fun D₀ => ?_) L w430347 D
    · rw [w628948.w577014]
      simp only [map_sum, map_smul, tr] at hs
      exact hs
    · have h := hB D₀ j
      rw [w628948.w577014] at h
      simpa [w224524, w592107] using h
  have w282593 : ∀ (D : Derivation E L L) l, D (w430347 (w998085 l)) = ∑ j, w430347 ⟨A l j, w001722 l j⟩ *
      ∑ a, lam j a • ω.v080867 a o' (fun l => w430347 (w998085 l)) D + ∑ s, w430347 ⟨B l s, hBS l s⟩ * D (w430347 (w998085 (σ s))) := by
    intro D l
    let w670216 : Fin p → Fin (r + 1) → S := fun j l' =>
      ∑ a, lam j a • aeval w998085 (map (algebraMap k E) (ω.c a o' l'))
    have h := w628948.w332065 S w430347 z' w055033 (fun a' ha' D => w901570 S w055033 w819892 a' ha' L w430347 D) l
      (fun j => ⟨A l j, w001722 l j⟩) w670216 σ (fun s => ⟨B l s, hBS l s⟩) (fun D₀ => ?_) D
    · simp only [w670216, map_sum, map_smul, tr] at h
      simp only [w628948.w577014]
      exact h
    · rw [w759487 D₀ l]
      simp only [w670216, w628948.w577014, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, w224524]
      rfl
  refine ⟨o', fun l => w430347 (w998085 l), w528013, fun O hE w538510 w966650 l => ?_, fun D => ⟨fun j => ?_, fun hD l => ?_⟩⟩
  · refine w005699 O (fun y => ?_) ?_ (w998085 l)
    · obtain ⟨G', hG'⟩ := y.2
      have hy : y = (aeval (Sum.elim t ζ₂)).rangeRestrict G' := Subtype.ext hG'.symm
      show φ y ∈ O
      rw [hy, w195420]
      exact w628948.w713358 O hE _ (fun v => by rcases v with s | l'; exacts [hE (c s), w538510 l']) G'
    · show (φ f)⁻¹ ∈ O
      rw [w285404]
      exact w966650
  · simp only [w276266, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
  · have hθ : ∀ j, ∑ a, lam j a • ω.v080867 a o' (fun l => w430347 (w998085 l)) D = 0 := fun j => by
      simp only [w276266, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
      exact hD j
    have w846707 : ∀ s, D (w430347 (w998085 (σ s))) = 0 := fun s => by rw [w032352 s]; exact D.map_algebraMap _
    show D (w430347 (w998085 l)) = 0
    rw [w282593 D l]
    simp [hθ, w846707]

end w387988.w430892
