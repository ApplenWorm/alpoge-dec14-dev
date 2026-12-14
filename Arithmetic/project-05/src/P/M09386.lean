module
public import P.M25134
public import P.M62924

@[expose] public section

namespace w439130.v875870
open AlgebraicGeometry CategoryTheory w439130.V.w052580 w667230

namespace w877947

section Scheme
variable {X : Scheme.{0}} [IsIntegral X] {D : X.IdealSheafData}

omit [IsIntegral X] in
private theorem v049468 (hD : w628910 D) (x : X) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (g : Γ(X, U.1)), D.ideal U = Ideal.span {g} := by
  obtain ⟨-, U, hx, n, f, J, -, w513829⟩ := hD x
  exact ⟨U, hx, _, w513829⟩

private theorem w173319 (hD : w628910 D) : genericPoint X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, w513829⟩ := hD (genericPoint X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (X.presheaf.stalk (genericPoint X)) = 0 :=
      ringKrullDim_eq_zero_of_field X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at w513829
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, w513829]; exact Submodule.mem_top)
    (by rwa [X.basicOpen_of_isUnit isUnit_one])

private theorem w085641 (hD : w628910 D) {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U.1 x hx g) ≠ 0 := by
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  intro h
  rw [Scheme.algebraMap_germ_eq_germToFunctionField] at h
  have hg0 : g = 0 := Scheme.germToFunctionField_injective X U.1 (by rw [h, map_zero])
  apply w173319 hD
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (w972705 hx), Scheme.mem_zeroLocus_iff]
  intro f hf
  rw [SetLike.mem_coe, hg, hg0, Ideal.mem_span_singleton'] at hf
  obtain ⟨c, rfl⟩ := hf
  rw [mul_zero, Scheme.basicOpen_zero]
  exact id

private theorem w826305 {U : X.Opens} (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

omit [IsIntegral X] in
private theorem w645232 {U W : X.affineOpens} {g : Γ(X, U.1)} {h : Γ(X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    ∃ c : X.presheaf.stalk x, X.presheaf.germ U.1 x hxU g = c * X.presheaf.germ W.1 x hxW h := by
  obtain ⟨f, f', hff', hxf⟩ := exists_basicOpen_le_affine_inter U.2 W.2 x ⟨hxU, hxW⟩
  have w873894 : X.affineBasicOpen f ≤ U := X.affineBasicOpen_le f
  have w739831 : X.affineBasicOpen f ≤ W := by
    change X.basicOpen f ≤ W.1
    rw [hff']
    exact X.basicOpen_le f'
  have hU' := D.map_ideal w873894
  have hW' := D.map_ideal w739831
  rw [hg, Ideal.map_span, Set.image_singleton] at hU'
  rw [hh, Ideal.map_span, Set.image_singleton] at hW'
  have hmem := hU'.le.trans hW'.ge (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨X.presheaf.germ (X.affineBasicOpen f).1 x hxf c, ?_⟩
  have := congrArg (X.presheaf.germ (X.affineBasicOpen f).1 x hxf) hc
  simp only [map_mul] at this
  convert this.symm using 2 <;> exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

omit [IsIntegral X] in
private theorem v381804 {U : X.affineOpens} {g : Γ(X, U.1)}
    (hg : D.ideal U = Ideal.span {g}) {x : X} (hx : x ∈ U.1) : x ∈ D.support ↔ ¬ IsUnit (X.presheaf.germ U.1 x hx g) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff, hg,
    ← X.mem_basicOpen g x hx]
  constructor
  · exact fun H => H g (Ideal.mem_span_singleton_self g)
  · intro H f hf hxf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [X.basicOpen_mul] at hxf
    exact H hxf.2

end Scheme

private theorem w986827 {k : Type} [Field k] {V : w667230 k} {D : V.X.IdealSheafData}
    (hD : w628910 D) {U W : V.X.affineOpens} {g : Γ(V.X, U.1)} {h : Γ(V.X, W.1)}
    (hg : D.ideal U = Ideal.span {g}) (hh : D.ideal W = Ideal.span {h}) {x : V.X} (hxU : x ∈ U.1)
    (hxW : x ∈ W.1) :
    w784698 x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU g) /
      algebraMap _ V.K (V.X.presheaf.germ W.1 x hxW h)) := by
  have ha := w085641 hD hg hxU
  have hb := w085641 hD hh hxW
  obtain ⟨c, hc⟩ := w645232 hg hh hxU hxW
  obtain ⟨d, hd⟩ := w645232 hh hg hxW hxU
  refine ⟨div_ne_zero ha hb, ⟨c, ?_⟩, ⟨d, ?_⟩⟩
  · rw [eq_div_iff hb, ← map_mul, ← hc]
  · rw [inv_div, eq_div_iff ha, ← map_mul, ← hd]

end w877947

open w877947 in
theorem w883521 : w877947 := by
  intro w553300 k _ V D hD
  choose U hU g hg using v049468 hD
  let D' : V.v211053 :=
    { eqn := fun x => algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))
      locally := fun x => ⟨(U x).1, hU x, fun y hy => by
        rw [w826305 (g x) (hU x) hy]
        exact w986827 hD (hg x) (hg y) hy (hU y)⟩ }
  refine ⟨D', fun W h x hx hW => w986827 hD hW (hg x) hx (hU x), ?_, ?_⟩
  · refine w553300 k V D' V.X (𝟙 V.X) D (fun y => ⟨y, rfl⟩) hD fun y =>
      ⟨V.X.presheaf.germ (U y).1 y (hU y) (g y), U y, hU y, rfl, ?_⟩
    rw [hg y, Ideal.map_span, Set.image_singleton, Scheme.Hom.stalkMap_id]
    rfl
  · ext x
    change ¬ w784698 x (algebraMap _ V.K (V.X.presheaf.germ (U x).1 x (hU x) (g x))) ↔ _
    rw [w151150, SetLike.mem_coe, v381804 (hg x) (hU x)]

end w439130.v875870
