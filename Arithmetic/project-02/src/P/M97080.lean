module
public import P.M03149

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w501200.v477383
open v651840

section Subfield
variable {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {b : ℕ} (t : Fin b → K)

theorem w441506 (k : Fin b) : t k ∈ w603589 κ t :=
  (le_sup_right : IntermediateField.adjoin ℚ (Set.range t) ≤ κ ⊔ IntermediateField.adjoin ℚ (Set.range t))
    (IntermediateField.subset_adjoin ℚ (Set.range t) (Set.mem_range_self k))

theorem w546484 :
    IntermediateField.adjoin (κ.comap (w603589 κ t).val)
      (Set.range fun k => (⟨t k, w441506 κ t k⟩ : w603589 κ t)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  let κ' := κ.comap (w603589 κ t).val
  let R : Set (w603589 κ t) := Set.range fun k => (⟨t k, w441506 κ t k⟩ : w603589 κ t)
  let S : IntermediateField ℚ K := ((IntermediateField.adjoin κ' R).restrictScalars ℚ).map (w603589 κ t).val
  have hle : w603589 κ t ≤ S := by
    refine sup_le (fun y hy => ?_) ?_
    · refine ⟨⟨y, (le_sup_left : κ ≤ w603589 κ t) hy⟩, ?_, rfl⟩
      exact (IntermediateField.adjoin κ' R).algebraMap_mem (⟨⟨y, (le_sup_left : κ ≤ w603589 κ t) hy⟩, hy⟩ : κ')
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨t k, w441506 κ t k⟩, IntermediateField.subset_adjoin κ' R ⟨k, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have hxy : y = x := Subtype.ext hyx
  exact hxy ▸ hy

theorem w650690 (h : AlgebraicIndependent κ t) :
    AlgebraicIndependent (κ.comap (w603589 κ t).val)
      (fun k => (⟨t k, w441506 κ t k⟩ : w603589 κ t)) := by
  let κ' := κ.comap (w603589 κ t).val
  let e : κ' →+* κ :=
    { toFun := fun c => ⟨c.1.1, c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : Function.Injective e := fun c c' hc => by
    have h' := congrArg Subtype.val hc
    exact Subtype.ext (Subtype.ext h')
  rw [algebraicIndependent_iff] at h ⊢
  have key : ∀ q : MvPolynomial (Fin b) κ', ((MvPolynomial.aeval
      (fun k => (⟨t k, w441506 κ t k⟩ : w603589 κ t)) q : w603589 κ t) : K) =
        MvPolynomial.aeval t (MvPolynomial.map e q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
      rfl
    | add p q hp' hq' => simp only [map_add, IntermediateField.coe_add, hp', hq']
    | mul_X p n hp' => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, IntermediateField.coe_mul, hp']
  intro p hp
  have h0 : MvPolynomial.map e p = 0 := h _ (by rw [← key, hp]; rfl)
  exact MvPolynomial.map_injective e he (by rw [h0, map_zero])

end Subfield

end w439130.V.w564828.w501200.v477383

namespace w439130.V.w564828.w501200
open NumberField Filter v651840 v786994 v477383

theorem w068180 : w560557 := by
  intro w130639 w204647 gate 𝒮 X b t D hind hD 𝒯 w228200 ε hε
  classical
  let A := w603589 X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, w441506 X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := w546484 X.κ t
  have w105903 : AlgebraicIndependent κ' t' := w650690 X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (w105903.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', w363338, w637352⟩ := w130639 A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    w204647 A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨w363338, w637352⟩ hD
  have w463900 : ∀ u : Fin b → A, ((w693344 D' u : A) : X.K) = w693344 D fun k => (u k : X.K) := by
    intro u
    unfold w693344
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  let X' : w156643 𝒮 :=
    { K := A, ι := X.ι.comp (A.val : A →+* X.K), κ := κ'
      mem_iff := fun x => X.mem_iff (x : X.K)
      w069986 := fun y hy => by
        obtain ⟨x, rfl⟩ := X.w069986 y hy
        exact ⟨⟨x, (le_sup_left : X.κ ≤ A) ((X.mem_iff x).2 hy)⟩, rfl⟩
      fg := ⟨(Finset.univ.image t'), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := w363338, dual := w637352 }
  let B := {τ // τ ∈ 𝒯.filter fun τ => w693344 D τ ≠ 0}
  let ξ : B → Fin b → A := fun β k => ⟨β.1 k, w228200 β.1 (Finset.mem_filter.1 β.2).1 k⟩
  have hξ : ∀ β, w693344 X'.D (ξ β) ≠ 0 := by
    intro β h
    have h' : ((w693344 D' (ξ β) : A) : X.K) = 0 := by
      rw [show w693344 D' (ξ β) = 0 from h]
      rfl
    rw [w463900] at h'
    exact (Finset.mem_filter.1 β.2).2 h'
  filter_upwards [gate 𝒮 X' B ξ hξ ε hε] with i hi
  intro τ hτ
  let c : Option Nat.Primes → B := fun w => ⟨τ w, Finset.mem_filter.2 (hτ w)⟩
  have e1 : ∀ w, X'.ι (w693344 X'.D (ξ (c w))) = X.ι (w693344 D (τ w)) := fun w => by
    show X.ι ((w693344 D' (ξ (c w)) : A) : X.K) = _
    rw [w463900]
  have e2 : ∀ w k, X'.ι (ξ (c w) k) = X.ι (τ w k) := fun _ _ => rfl
  have := hi c
  simp only [e1, e2] at this
  exact this

end w439130.V.w564828.w501200
