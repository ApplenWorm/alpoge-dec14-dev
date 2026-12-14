module
public import P.M86687
public import P.M11734

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492

namespace w064093

variable {γ σ S S' : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] [Field S'] {s r : ℕ}
  (𝒮 : w156643 γ s (σ ⊕ Fin r))

omit [Fintype γ] in
theorem w377777 (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (w021680 c x f) = w021680 (φ ∘ c) (φ ∘ x) f := by
  unfold w021680
  rw [MvPolynomial.map_eval₂Hom, show φ.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom S') y f) (funext fun i => by cases i <;> rfl)

omit [Fintype γ] in
theorem w417466 (φ : S →+* S') {ι : Type} (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (w930919 c x Θ a) = w930919 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  unfold w930919
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (w377777 φ c x)

omit [Fintype σ] [DecidableEq σ] in
theorem w467988 (φ : S →+* S') (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.w481404 c t ϑ z l) = 𝒮.w481404 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp only [w156643.w481404, w156643.v739766, map_sub, map_div₀, map_mul, map_sum, w417466, Function.comp_apply]

def w465624 (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  w930919 c t ϑ (f.sum fun n b => Polynomial.monomial n (pderiv k b)) - w930919 c t ϑ (Polynomial.derivative f) *
    w930919 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b)) / w930919 c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype σ] [DecidableEq σ] in
theorem w581578 (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.v739766 c t ϑ z f = ∑ k, z k * w465624 𝒮 c t ϑ k f := by
  simp only [w156643.v739766, w465624, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype σ] [DecidableEq σ] in
theorem w059715 (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ z l = ∑ k, z k * (w465624 𝒮 c t ϑ k (𝒮.A l) / w930919 c t ϑ (𝒮.A l) -
      w465624 𝒮 c t ϑ k 𝒮.B / w930919 c t ϑ 𝒮.B) := by
  simp only [w156643.w481404, w581578, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

omit [Fintype σ] [DecidableEq σ] in
theorem w240158 {β : Type} [Fintype β] (c : γ → S) (t : Fin s → S) (ϑ : S) (a : β → S)
    (w : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (∑ b, a b • w b) l = ∑ b, a b * 𝒮.w481404 c t ϑ (w b) l := by
  simp only [w059715, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

theorem w798712 (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.v703907 c t ϑ)
    (l : σ ⊕ Fin r) :
    D (𝒮.v724479 c t ϑ l) / 𝒮.v724479 c t ϑ l = 𝒮.w481404 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : w930919 c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [w156643.v724479, h0])
  have hA : w930919 c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [w156643.v724479, h0])
  have hxl := hx l
  have key : 𝒮.v724479 c t ϑ l * w930919 c t ϑ 𝒮.B = w930919 c t ϑ (𝒮.A l) := by
    simp [w156643.v724479, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [w156643.w481404, ← w493176 γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

end w064093

theorem w721599 : w758839 := by
  intro dual _ γ σ Ω _ _ _ _ _ _ s r 𝒮 c t ϑ hreg hind
  classical
  set κ := IntermediateField.adjoin ℚ (Set.range c ∪ Set.range t ∪ {ϑ})
  have hc : ∀ k, c k ∈ κ := fun k => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨k, rfl⟩))
  have ht : ∀ j, t j ∈ κ := fun j => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨j, rfl⟩))
  have w370961 : ϑ ∈ κ := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hfg : κ.FG := IntermediateField.fg_adjoin_of_finite
    (((Set.finite_range c).union (Set.finite_range t)).union (Set.finite_singleton ϑ))
  let c' : γ → κ := fun k => ⟨c k, hc k⟩
  let t' : Fin s → κ := fun j => ⟨t j, ht j⟩
  let w769879 : κ := ⟨ϑ, w370961⟩
  let φ : κ →+* Ω := algebraMap κ Ω
  have hφc : φ ∘ c' = c := rfl
  have hφt : φ ∘ t' = t := rfl
  have w062087 : φ w769879 = ϑ := rfl
  have w107972 : ∀ f, φ (w930919 c' t' w769879 f) = w930919 c t ϑ f := fun f => by
    rw [w064093.w417466]; rfl
  have w721131 : ∀ l, φ (𝒮.v724479 c' t' w769879 l) = 𝒮.v724479 c t ϑ l := fun l => by
    simp only [w156643.v724479, map_div₀, w107972]
  obtain ⟨h1, h2, h3⟩ := hreg
  have w537471 : 𝒮.v703907 c' t' w769879 := by
    refine ⟨φ.injective ?_, fun h => h2 ?_, fun l h => h3 l ?_⟩
    · rw [w107972, h1, map_zero]
    · rw [← w107972, h, map_zero]
    · rw [← w721131, h, map_zero]
  let x : σ → κ := fun i => 𝒮.v724479 c' t' w769879 (.inl i)
  have w908527 : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.of_comp κ.val (by convert hind using 1; funext i; exact w721131 (.inl i))
  have w506698 : AlgebraicIndependent (⊥ : IntermediateField ℚ κ) x := w908527.extendScalars _
  obtain ⟨u, hu, hbasis⟩ := exists_isTranscendenceBasis_superset w506698.to_subtype_range
  obtain ⟨δ, -, hδ⟩ := dual κ ⊥ u Subtype.val hbasis
  have hxu : ∀ i, x i ∈ u := fun i => hu ⟨i, rfl⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h => w537471.2.2 (.inl i) h
  let e := Fintype.equivFin σ
  let D : Fin (Fintype.card σ) → Derivation ℚ κ κ := fun b => x (e.symm b) • δ ⟨x (e.symm b), hxu _⟩
  have hD : ∀ b i, D b (x i) = if e.symm b = i then x i else 0 := by
    intro b i
    have := hδ ⟨x (e.symm b), hxu _⟩ ⟨x i, hxu i⟩
    simp only [D, Derivation.smul_apply, smul_eq_mul]
    rw [this]
    by_cases hb : e.symm b = i
    · subst hb; simp
    · have : (⟨x (e.symm b), hxu _⟩ : u) ≠ ⟨x i, hxu i⟩ := fun h => hb (w908527.injective (congrArg Subtype.val h))
      simp [this, hb]
  refine ⟨κ, hc, D, hfg, fun v => ⟨fun j => ∑ b, v (e.symm b) * φ (D b (t' j)), fun b => v (e.symm b),
    fun i => ?_⟩⟩
  have hw : Sum.elim (∑ b, v (e.symm b) • fun k => (D b ⟨c k, hc k⟩ : Ω))
      (fun j => ∑ b, v (e.symm b) * φ (D b (t' j))) =
      ∑ b, v (e.symm b) • (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) := by
    funext k
    cases k <;> simp [Finset.sum_apply, φ, c']
  rw [hw, w064093.w240158]
  have w313712 : ∀ b, 𝒮.w481404 c t ϑ (φ ∘ Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) =
      if e.symm b = i then 1 else 0 := by
    intro b
    rw [← hφc, ← hφt, ← w062087, ← w064093.w467988]
    have h := w064093.w798712 𝒮 ((D b).restrictScalars ℤ) c' t' w769879 w537471 (.inl i)
    change (D b) (x i) / x i = 𝒮.w481404 c' t' w769879 (Sum.elim (D b ∘ c') (D b ∘ t')) (.inl i) at h
    rw [← h, hD]
    split_ifs <;> simp [hx0 i]
  simp only [w313712, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e.symm _ (fun i' => if i' = i then v i' else 0) (fun b => by simp)]
  simp

end w439130.v262029.w988133.v645707
