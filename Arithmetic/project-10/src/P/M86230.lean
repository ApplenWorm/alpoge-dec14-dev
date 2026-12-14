module
public import P.M32837

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core MvPolynomial w304926

private theorem w646704 {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n) {P : MvPolynomial ι ℤ}
    (h : v721114 X b P) : v721114 X n (rename (Sum.inr : ι → Empty ⊕ ι) P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans (h.1.trans hb), le_trans (le_of_eq ?_)
    (h.2.trans (Nat.pow_le_pow_right (by omega) hb))⟩
  rw [w526300, w526300, support_rename_of_injective Sum.inr_injective,
    Finset.sum_image fun _ _ _ _ e => Finsupp.mapDomain_injective Sum.inr_injective e]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain _ Sum.inr_injective]

private theorem w883505 {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n)
    {q : Polynomial (MvPolynomial ι ℤ)} (h : w901085 X b q) :
    w901085 X n (q.map (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (h.1.trans hb), fun k => by
    rw [Polynomial.coeff_map]
    exact w646704 hX hb (h.2 k)⟩

private theorem v546883 {s d X b : ℕ} {K : w246491 s} {𝒟 : w297992 K} {ζ : K} {x : Fin d → K}
    {S : Finset (Frame d s)} (𝒯 : w295194 𝒟 (w342508 ζ x) X b S) (h0 : ∀ φ, 𝒯.v220501 φ ≠ 0) {A : Type}
    [CommRing A] {Γ : Subring (K × A)} (hΓ : w313858 Γ) {T : Fin s → A} {v : w747716 d s S → A}
    (hT : ∀ i, (w577011 K i, T i) ∈ Γ) (w573381 : ∀ φ, (𝒯.v220501 φ, v φ) ∈ Γ) :
    (∀ φ, v φ * v (!φ.1, φ.2) = 1) ∧ (∀ i, v (w180996 𝒯.root i) = T i) ∧ v (w787979 𝒯.root 2) = ∏ i, T i ∧
    ∀ β ≠ 𝒯.root, ∀ y : Option (Fin s) → A, y none = v (w180996 (𝒯.par β) (𝒯.pos β)) →
      (∀ i, y (some i) = v (w180996 β i)) → aeval y (𝒯.P β) = 0 ∧
      v (w787979 β 0) * aeval y (pderiv none (𝒯.P β)) = 1 ∧
      v (w787979 β 1) * aeval y (pderiv (some (𝒯.pos β)) (𝒯.P β)) = 1 ∧
      v (w787979 β 2) * v (w180996 (𝒯.par β) (𝒯.pos β)) * v (w787979 β 1) =
        -(v (w787979 (𝒯.par β) 2) * v (w180996 β (𝒯.pos β)) * v (w787979 β 0)) := by
  have eq : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → a = a' → c = c' :=
    fun h h' e => w915665 hΓ h (e ▸ h')
  have mul : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → (a * a', c * c') ∈ Γ := fun h h' => Γ.mul_mem h h'
  have one : ((1 : K), (1 : A)) ∈ Γ := Γ.one_mem
  have fr : ∀ (β : S) i, (w109198 (w342508 ζ x) β.1 i, v (w180996 β i)) ∈ Γ := fun β i => by
    have e : 𝒯.v220501 (w180996 β i) = w109198 (w342508 ζ x) β.1 i := by
      unfold w180996 w109198
      cases β.1 i <;> rfl
    exact e ▸ w573381 _
  have w353116 : ∀ β : S, ((∏ i, w109198 (w342508 ζ x) β.1 i) / 𝒟.det (w109198 (w342508 ζ x) β.1),
    v (w787979 β 2)) ∈ Γ := fun β => w573381 (w787979 β 2)
  have w022064 : w109198 (w342508 ζ x) 𝒯.root.1 = w577011 K := by
    rw [𝒯.w822129]
    rfl
  refine ⟨?_, fun i => eq (fr _ i) (hT i) (congrFun w022064 i), ?_, fun β hβ y w253539 w223984 => ?_⟩
  · rintro ⟨_ | _, φ⟩
    · exact eq (mul (w573381 _) (w573381 _)) one (mul_inv_cancel₀ (h0 (false, φ)))
    · exact eq (mul (w573381 _) (w573381 _)) one (inv_mul_cancel₀ (h0 (false, φ)))
  · have h1 := w409726 hT (∏ i, MvPolynomial.X i)
    simp only [map_prod, aeval_X] at h1
    have h2 : (Matrix.of fun a i => 𝒟.D i (w577011 K a)) = 1 := Matrix.ext fun a i => by
      rw [Matrix.of_apply, 𝒟.coord, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    exact eq (w353116 _) h1 (by rw [w022064, w297992.det, h2, Matrix.det_one, div_one])
  obtain ⟨-, e1, e2, w694113, w033666, w574061⟩ := 𝒯.edge β hβ
  have p1 : w109198 (w342508 ζ x) (𝒯.par β).1 (𝒯.pos β) = w577011 K (𝒯.pos β) := by
    rw [w109198, e1, Function.update_self]
    rfl
  have p2 : ∏ i ∈ Finset.univ.erase (𝒯.pos β), w109198 (w342508 ζ x) (𝒯.par β).1 i =
      ∏ i ∈ Finset.univ.erase (𝒯.pos β), w109198 (w342508 ζ x) β.1 i := Finset.prod_congr rfl fun i hi => by
    rw [w109198, w109198, e1, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have arg : ∀ o, (w640233 (w342508 ζ x) β.1 (𝒯.pos β) o, y o) ∈ Γ := by
    rintro (_ | i)
    · have := fr (𝒯.par β) (𝒯.pos β)
      rwa [p1, ← w253539] at this
    · exact w223984 i ▸ fr β i
  have u0 : (w892626 (aeval (w640233 (w342508 ζ x) β.1 (𝒯.pos β)) (pderiv none (𝒯.P β)))⁻¹, v (w787979 β 0)) ∈ Γ :=
    w573381 (w787979 β 0)
  have u1 : (w892626 (aeval (w640233 (w342508 ζ x) β.1 (𝒯.pos β)) (pderiv (some (𝒯.pos β)) (𝒯.P β)))⁻¹,
    v (w787979 β 1)) ∈ Γ := w573381 (w787979 β 1)
  rw [w892626, if_neg (inv_ne_zero w694113)] at u0
  rw [w892626, if_neg (inv_ne_zero w033666)] at u1
  refine ⟨hΓ _ (e2 ▸ w409726 arg _), eq (mul u0 (w409726 arg _)) one (inv_mul_cancel₀ w694113),
    eq (mul u1 (w409726 arg _)) one (inv_mul_cancel₀ w033666),
    eq (mul (mul (w353116 β) (fr _ _)) u1) (Γ.neg_mem (mul (mul (w353116 _) (fr β _)) u0)) ?_⟩
  have d1 := (𝒯.w783438 β).1
  show _ = -(_ : K)
  rw [eq_div_of_mul_eq w694113 w574061, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (𝒯.pos β)),
    ← Finset.mul_prod_erase _ (w109198 (w342508 ζ x) (𝒯.par β).1) (Finset.mem_univ (𝒯.pos β)), p2]
  field_simp

theorem w098105 : w893781 := by
  intro X b₁ b₂ n s d Θ 𝒟 ζ x S 𝒯 R hX h₁ h₂ h0
  refine ⟨{
    dl := rename .inr R.dl
    W := (minpoly (w222586 s) Θ).map (rename .inr).toRingHom
    el := fun φ => (R.el φ).map (rename .inr).toRingHom
    mp := fun φ => (minpoly (w222586 s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
    inv := fun φ => (!φ.1, φ.2)
    fr := w180996
    root := 𝒯.root
    par := 𝒯.par
    rk := fun β => (Finset.univ.filter fun i => β.1 i ≠ none).card
    pos := 𝒯.pos
    P := fun β => rename .inr (𝒯.P β)
    u := fun β => w787979 β 0
    u' := fun β => w787979 β 1
    w353116 := fun β => w787979 β 2
    monic := ⟨(minpoly.monic (integralClosure.isIntegral _)).map _,
      fun _ => (minpoly.monic (integralClosure.isIntegral _)).map _⟩
    w768924 := fun β => (Finset.card_le_univ _).trans (Fintype.card_fin s).le
    w947049 := by simp [𝒯.w822129]
    step := fun β hβ => ?_ }, ⟨w646704 hX h₂ R.small.1, w883505 hX h₂ R.small.2.2.1,
      fun φ => ⟨w883505 hX h₂ (R.small.2.2.2 φ).1, w883505 hX h₂ (R.small.2.2.2 φ).2⟩,
      fun β => w646704 hX h₁ (𝒯.w783438 β).2⟩, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · obtain ⟨e0, e1, -⟩ := 𝒯.edge β hβ
    refine ⟨Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨𝒯.pos β, by simpa using e0, by simp [e1]⟩),
      fun i hi => by rw [w180996, w180996, e1, Function.update_of_ne hi]⟩
    rcases eq_or_ne i (𝒯.pos β) with rfl | h
    · simpa using e0
    · simpa [e1, h] using hi
  · intro A _ T ϑ v a1 a2 a3
    simp only [w302548, w879174, Polynomial.derivative_map, pderiv_rename Sum.inr_injective] at a1 a2 a3 ⊢
    obtain ⟨c1, c2, -⟩ := R.spec A T ϑ v a1 a2 a3
    obtain ⟨Γ, hΓ, hT, w573381⟩ := w836630 R a1 a2 a3
    obtain ⟨w674330, w399631, w514551, w532452⟩ := v546883 𝒯 h0 hΓ hT w573381
    exact ⟨c1, fun φ => ⟨w674330 φ, c2 φ⟩, w399631, w514551, fun β hβ => w532452 β hβ _ rfl fun _ => rfl⟩

end w439130.w966260.w930355
