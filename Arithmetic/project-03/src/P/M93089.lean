module
public import P.M48316

public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry Opposite

namespace w864268

variable {F : Type} [Field F]

private def w288685 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (hP : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private lemma w674765 {R : Type} [CommRing R] {Y : Scheme}
    (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (hP : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    w331436 P U s = w288685 P U hP s := by
  simp only [w331436, hP, ↓reduceDIte]
  rfl

private lemma w504374 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U W : Y.Opens} (hWU : W ≤ U) (hW : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    w331436 P W (Y.presheaf.map (homOfLE hWU).op s) = w331436 P U s := by
  rw [w674765 P W hW, w674765 P U (hW.trans
    ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le)]
  have hc : Y.presheaf.map (homOfLE hWU).op ≫ P.appLE W ⊤ hW = P.appLE U ⊤
      (hW.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le) :=
    Scheme.Hom.map_appLE _ _ _
  simp only [w288685, ← hc]
  rfl

private def w462029 (A : w864268 F) (W : A.toOver.left.Opens) (a : F) :
    Γ(A.toOver.left, W) :=
  A.toOver.left.presheaf.map (homOfLE le_top).op
    (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a))

private lemma w324810 (A : w864268 F) (W : A.toOver.left.Opens) [Nonempty W]
    (a : F) : A.toOver.left.germToFunctionField W (w462029 A W a) =
      algebraMap F A.v777681 a := by
  rw [w462029, RingHom.algebraMap_toAlgebra]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma w511413 (A : w864268 F) {σ : F →+* ℂ}
    (P : w189154 σ ⟶ A.toOver) (W : A.toOver.left.Opens) (hW : ⊤ ≤ P.left ⁻¹ᵁ W)
    (a : F) : w331436 P.left W (w462029 A W a) = σ a := by
  rw [w462029, w504374 _ _ hW, w674765 _ ⊤ le_top]
  have hw := Over.w P
  simp only [w288685, CommRingCat.hom_comp, RingHom.comp_apply]
  have key : ∀ e, P.left.appLE ⊤ ⊤ e = P.left.appTop :=
    fun _ => Scheme.Hom.appLE_eq_app _
  have hc : A.toOver.hom.appTop ≫ P.left.appTop =
      (Spec.map (CommRingCat.ofHom σ)).appTop := by
    rw [← Scheme.Hom.comp_appTop, hw]
    rfl
  erw [key]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, hc,
    Scheme.ΓSpecIso_naturality]
  simp

private lemma w701867 {X Y : Scheme} (g : X ⟶ Y) {ι : Type} (s : Finset ι)
    (U : ι → Y.Opens) (h : ∀ i ∈ s, ⊤ ≤ g ⁻¹ᵁ U i) : ⊤ ≤ g ⁻¹ᵁ s.inf U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact le_inf (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma v779677 (A : w864268 F) {U W : A.toOver.left.Opens} [Nonempty U]
    [Nonempty W] (hWU : W ≤ U) (s : Γ(A.toOver.left, U)) :
    A.toOver.left.germToFunctionField W (A.toOver.left.presheaf.map (homOfLE hWU).op s) =
      A.toOver.left.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma w437473 (A : w864268 F) {σ : F →+* ℂ} {m : ℕ}
    (Q : w189154 σ ⟶ A.toOver) {f : A.v777681} {e : Fin m → A.v777681}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.v777681 (a k) * e k)
    {U : A.toOver.left.Opens} [Nonempty U] {s : Γ(A.toOver.left, U)}
    (hs : A.toOver.left.germToFunctionField U s = f) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ U)
    {w032288 : Fin m → A.toOver.left.Opens} [∀ k, Nonempty (w032288 k)] {w833695 : ∀ k, Γ(A.toOver.left, w032288 k)}
    (hss : ∀ k, A.toOver.left.germToFunctionField (w032288 k) (w833695 k) = e k)
    (w305288 : ∀ k, ⊤ ≤ Q.left ⁻¹ᵁ w032288 k) :
    w331436 Q.left U s = ∑ k, σ (a k) * w331436 Q.left (w032288 k) (w833695 k) := by
  let W : A.toOver.left.Opens := U ⊓ Finset.univ.inf w032288
  have hWU : W ≤ U := inf_le_left
  have w284395 : ∀ k, W ≤ w032288 k := fun k => inf_le_right.trans (Finset.inf_le (Finset.mem_univ k))
  have hQW : ⊤ ≤ Q.left ⁻¹ᵁ W :=
    le_inf hQ (w701867 _ _ _ fun k _ => w305288 k)
  obtain ⟨x₀⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have : Nonempty W := ⟨⟨Q.left.base x₀, hQW (by simp)⟩⟩
  have hd : A.toOver.left.presheaf.map (homOfLE hWU).op s -
      ∑ k, w462029 A W (a k) * A.toOver.left.presheaf.map (homOfLE (w284395 k)).op (w833695 k) = 0 := by
    apply A.toOver.left.germToFunctionField_injective W
    rw [map_sub, map_sum, map_zero, v779677, hs, hf, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, w324810, v779677, hss]
  have w573381 := congrArg (w288685 Q.left W hQW) hd
  rw [map_sub, map_sum, map_zero, sub_eq_zero] at w573381
  rw [← w504374 Q.left hWU hQW, w674765 Q.left W hQW, w573381]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← w674765 _ _ hQW, ← w674765 _ _ hQW,
    w504374 _ _ hQW, w511413 _ _ _ hQW]

private lemma w797705 (A : w864268 F) {σ : F →+* ℂ} {n m : ℕ}
    (ψ : (Fin n → ℂ) → A.v566686 σ) {V : Set (Fin n → ℂ)} {f : A.v777681}
    {h : (Fin n → ℂ) → ℂ} {e : Fin m → A.v777681} {he : Fin m → (Fin n → ℂ) → ℂ}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.v777681 (a k) * e k)
    (w810378 : A.w754741 ψ f h V) (w891873 : ∀ k, A.w754741 ψ (e k) (he k) V) :
    ∀ z ∈ V, h z = ∑ k, σ (a k) * he k z := by
  intro z hz
  obtain ⟨U, hU, s, hs, w401429⟩ := w810378
  choose w032288 hUs w833695 hss w044762 using w891873
  rw [(w401429 z hz).2]
  simp only [fun k => (w044762 k z hz).2]
  exact w437473 A (Additive.toMul (ψ z)) a hf hs (w401429 z hz).1 hss
    fun k => (w044762 k z hz).1

end w864268

open w864268

private lemma w058976 (hI : w874101) (F : Type)
    [Field F] (A : w864268 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.v566686 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ) (hM : 0 < M) (hu : w420814 t u)
    (hN : N.det ≠ 0) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.v777681) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.w754741 (A.w679184 u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0 := by
  let := σ.toAlgebra
  intro n
  induction n with
  | zero => intro c f h V _ _ _ _ _ k; exact k.elim0
  | succ n ih =>
    intro c f h V hV w713276 hc hf hsum
    by_cases hfi : LinearIndependent F f
    · exact absurd (hI F A σ U t u N M hM hu hN (n + 1) c f h V hV w713276 hfi hf hsum 0)
        (hc.ne_zero 0)
    obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hfi
    let b : Fin n → F := fun j => -g (i.succAbove j) / g i
    have hfi' : f i = ∑ j, algebraMap F A.v777681 (b j) * f (i.succAbove j) := by
      rw [Fin.sum_univ_succAbove _ i] at hg
      have h1 : g i • f i = -∑ j, g (i.succAbove j) • f (i.succAbove j) :=
        eq_neg_of_add_eq_zero_left hg
      rw [← inv_smul_smul₀ hgi (f i), h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← neg_smul, Algebra.smul_def]
      congr 2
      simp only [b]
      ring
    have hfv := w797705 A _ b hfi' (hf i) fun j => hf (i.succAbove j)
    let c' : Fin n → ℂ := fun j => c (i.succAbove j) + σ (b j) * c i
    have hsum' : ∀ z ∈ V, ∑ j, c' j * h (i.succAbove j) z = 0 := by
      intro z hz
      have h2 := hsum z hz
      rw [Fin.sum_univ_succAbove _ i, hfv z hz, Finset.mul_sum] at h2
      rw [← h2, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c']
      ring
    have hc' : LinearIndependent F c' := by
      refine Fintype.linearIndependent_iff.mpr fun μ hμ j => ?_
      let ν : Fin (n + 1) → F := Fin.insertNth i (∑ j, μ j * b j) μ
      have key : ∑ k, ν k • c k = ∑ j, μ j • c' j := by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [ν, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c',
          Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, mul_add,
          Finset.sum_add_distrib, Finset.sum_mul]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hμ] at key
      have h3 := Fintype.linearIndependent_iff.mp hc ν key (i.succAbove j)
      simpa [ν] using h3
    have ih' := ih c' (fun j => f (i.succAbove j)) (fun j => h (i.succAbove j)) V hV w713276 hc'
      (fun j => hf (i.succAbove j)) hsum'
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rw [hfi']
      simp [ih']
    · exact ih' j

theorem w282992 : w301838 :=
  fun hI F _ A σ U t u N M hM hu hN => w058976 hI F A σ U t u N M hM hu hN

end w439130.w611278
