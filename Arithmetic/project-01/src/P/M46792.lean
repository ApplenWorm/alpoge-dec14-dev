module

public import P.M48316

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry Opposite

namespace w864268

private theorem w485166 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (hV : ⊤ ≤ P ⁻¹ᵁ V) : ⊤ ≤ P ⁻¹ᵁ U :=
  hV.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hVU)).le

private theorem w309795 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (s : Γ(Y, U)) (hV : ⊤ ≤ P ⁻¹ᵁ V) :
    w331436 P V (Y.presheaf.map (homOfLE hVU).op s) = w331436 P U s := by
  simp only [w331436, hV, w485166 P hVU hV, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private theorem w369797 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (hU : ⊤ ≤ P ⁻¹ᵁ U) (a b : Γ(Y, U)) :
    w331436 P U (a - b) = w331436 P U a - w331436 P U b := by
  simp only [w331436, hU, ↓reduceDIte, map_sub]

private theorem w723017 {Y : Scheme} (P : Spec (.of ℂ) ⟶ Y) {U : Y.Opens}
    (s : Γ(Y, U)) (hs : ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s) : w331436 P U s ≠ 0 := by
  rw [← w309795 P (Y.basicOpen_le s) s hs]
  simp only [w331436, hs, ↓reduceDIte]
  exact (((Y.toRingedSpace.isUnit_res_basicOpen s).map (P.appLE _ ⊤ hs).hom).map
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero

end w864268

open w864268 in
public theorem w734659 : w018754 := by
  intro hD F _ A σ U t u N M hM w354342 hN f f' h V hV w536982 hf hf'
  obtain ⟨U₁, hU₁, s₁, rfl, hs₁⟩ := hf
  obtain ⟨U₂, hU₂, s₂, rfl, hs₂⟩ := hf'
  have hx₀ := nonempty_preirreducible_inter U₁.isOpen U₂.isOpen ⟨_, hU₁.some.2⟩
    ⟨_, hU₂.some.2⟩
  have hg : genericPoint A.toOver.left ∈ U₁ ⊓ U₂ :=
    ((genericPoint_spec A.toOver.left).mem_open_set_iff (U₁ ⊓ U₂).isOpen).mpr
      (by simpa using hx₀)
  have e₁ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
    (genericPoint A.toOver.left) hg s₁
  have e₂ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
    (genericPoint A.toOver.left) hg s₂
  by_contra w713276
  set r := A.toOver.left.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁ -
    A.toOver.left.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂ with w125413
  have hr : r ≠ 0 := by
    intro h0
    apply w713276
    change A.toOver.left.presheaf.germ _ _ _ s₁ = A.toOver.left.presheaf.germ _ _ _ s₂
    rw [← e₁, ← e₂, sub_eq_zero.mp h0]
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.ne_bot_iff_nonempty _ |>.mp
    ((basicOpen_eq_bot_iff r).not.mpr hr)
  obtain ⟨z, hzV, hz⟩ := hD F A σ U t u N M hM w354342 hN _ ⟨⟨x, hx⟩⟩ V hV w536982
  have w937041 := w485166 _ (A.toOver.left.basicOpen_le r) hz
  apply w723017 _ r hz
  rw [w125413, w369797 _ w937041, w309795 _ _ _ w937041, w309795 _ _ _ w937041,
    ← (hs₁ z hzV).2, ← (hs₂ z hzV).2, sub_self]

end w439130.w611278
