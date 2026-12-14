import P.M55987
import P.M34263

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial w387988.w430892

noncomputable section

namespace w140342

theorem w191531 {X : Scheme} (x : X) (U : X.Opens) : x ∈ U ↔ ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U := by
  constructor
  · intro h s _
    change (X.fromSpecResidueField x) s ∈ U
    rwa [Scheme.fromSpecResidueField_apply]
  · intro h
    obtain ⟨s⟩ : Nonempty (Spec (X.residueField x)) := inferInstanceAs (Nonempty (PrimeSpectrum _))
    have hs := h (show s ∈ (⊤ : (Spec (X.residueField x)).Opens) from trivial)
    change (X.fromSpecResidueField x) s ∈ U at hs
    rwa [Scheme.fromSpecResidueField_apply] at hs

variable {K : w186652} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : w167906 K}
  {T : w424533 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.w300491 R ≃+ Additive (Over.mk (w756521 (algebraMap K R)) ⟶ G.X)}
  (hψ : w818322 T ψ)

omit hψ in
theorem w723053 (x : G.X.left) : ∃ (L : Type) (_ : Field L) (_ : Algebra K L)
    (f : Spec (.of L) ⟶ G.X.left), f ≫ G.X.hom = w756521 (algebraMap K L) ∧
      ∀ U : G.X.left.Opens, x ∈ U ↔ ⊤ ≤ f ⁻¹ᵁ U :=
  ⟨G.X.left.residueField x, inferInstance,
    RingHom.toAlgebra (Spec.preimage (G.X.left.fromSpecResidueField x ≫ G.X.hom)).hom,
    G.X.left.fromSpecResidueField x, (Spec.map_preimage _).symm, w191531 x⟩

theorem w686422 : ⨆ j : {j // T.w449565 j}, w854628 hψ j.1 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨L, _, _, f, hK, hmem⟩ := w723053 (G := G) x
  have hP := w473900 (ψ := ψ) f hK
  obtain ⟨j, y, hy⟩ := T.cover (w452128 (ψ := ψ) f hK)
  have h := (w993935 hψ _ j).2 ⟨y, hy⟩
  rw [hP] at h
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨j, T.w400542 hy⟩, (hmem _).2 h⟩

variable {j : Fin (r + 1)} (hj : T.w449565 j)

theorem w923811 {i : Fin (r + 1)} (hi : T.w449565 i) :
    w854628 hψ j ⊓ w854628 hψ i = G.X.left.basicOpen (v455516 hψ hj i) := by
  ext x
  obtain ⟨L, _, _, f, hK, hmem⟩ := w723053 (G := G) x
  have hP := w473900 (ψ := ψ) f hK
  rw [SetLike.mem_coe, SetLike.mem_coe, TopologicalSpace.Opens.mem_inf, hmem, hmem, hmem, ← hP]
  constructor
  · rintro ⟨hxj, hxi⟩
    exact (w991366 hxj _).2 ((w058964 hψ hj hi _ hxj).1 hxi)
  · intro hx
    have hxj : ⊤ ≤ _ ⁻¹ᵁ w854628 hψ j := 
      hx.trans (Scheme.Hom.preimage_mono _ (G.X.left.basicOpen_le (v455516 hψ hj i)))
    exact ⟨hxj, (w058964 hψ hj hi _ hxj).2 ((w991366 hxj _).1 hx)⟩

theorem w384512 {i : Fin (r + 1)} (hi : T.w449565 i) {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ G.X.left) (h_i : ⊤ ≤ P ⁻¹ᵁ w854628 hψ i) (w746665 : ⊤ ≤ P ⁻¹ᵁ w854628 hψ j)
    (l : Fin (r + 1)) : v080867 P _ (v455516 hψ hj l) = v080867 P _ (v455516 hψ hj i) * v080867 P _ (v455516 hψ hi l) := by
  letI : Algebra K R := (Spec.preimage (P ≫ G.X.hom)).hom.toAlgebra
  have hK : P ≫ G.X.hom = w756521 (algebraMap K R) := (Spec.map_preimage _).symm
  have hP := w473900 (ψ := ψ) P hK
  have w641600 := w202148 hψ hj (w452128 (ψ := ψ) P hK) (by rw [hP]; exact w746665)
  have w991817 := w202148 hψ hi (w452128 (ψ := ψ) P hK) (by rw [hP]; exact h_i)
  rw [hP] at w641600 w991817
  exact congrFun (T.w928753 w641600 w991817) l

omit hj in
def w961102 : G.w874488 (r + 1) where
  w449565 := T.w449565
  domain j := w854628 hψ j.1
  ratio j := v455516 hψ j.2
  affine j := w030869 j.2 hψ
  cover := w686422 hψ
  w614925 j := w614925 hψ j.2
  inf_eq i j := w923811 hψ j.2 i.2
  ratio_mul _ _ P i j l hi hj := w384512 hψ j.2 i.2 P hi hj l
  generate j s := by
    obtain ⟨p, hp⟩ := w784286 hψ j.2 s
    exact ⟨p, fun R _ e P h => hp R e P.left (Over.w P) h⟩

omit hj in
theorem w539326 (P : T.w300491 v864631) (y : Fin (r + 1) → v864631) :
    T.v753664 P y ↔ (w961102 hψ).w806029 (ψ v864631 P).toMul y := by
  constructor
  · rintro ⟨j, hy, hat⟩
    have hj := T.w400542 hat
    have h := (w993935 hψ P j).2 ⟨_, hat⟩
    refine ⟨⟨j, hj⟩, h, hy, fun i => ?_⟩
    have e := congrFun (T.w928753 hat (w202148 hψ hj P h)) i
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [inv_mul_cancel₀ hy, _root_.one_mul] at e
    change y i = y j * v080867 _ _ (v455516 hψ hj i)
    rw [← e, ← _root_.mul_assoc, mul_inv_cancel₀ hy, _root_.one_mul]
  · rintro ⟨⟨j, hj⟩, h, hy, w573381⟩
    refine ⟨j, hy, ?_⟩
    convert w202148 hψ hj P h using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [w573381 i, ← _root_.mul_assoc, inv_mul_cancel₀ hy, _root_.one_mul]
    rfl

end w140342

open w140342 in
theorem w709959 : w140342 := by
  intro K G r κ ρ T ψ hψ
  exact ⟨⟨w961102 hψ, fun _ => Iff.rfl, w539326 hψ⟩, w456703 hψ⟩

end

end w630365.w167906
