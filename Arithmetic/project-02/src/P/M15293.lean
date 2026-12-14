import P.M18127
import P.M38855

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w439130.w772194.w631018

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

def w101614 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] {n : ℕ} (am : Fin n → A) (l : Fin n) (W : X'.Opens)
    (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) : Prop :=
  (w837537 π ι W hW).hom (am l) ∈ nonZeroDivisors Γ(X', W) ∧
    ∀ m, (w837537 π ι W hW).hom (am l) ∣ (w837537 π ι W hW).hom (am m)

theorem w710841 {π : X' ⟶ X} {J : X.IdealSheafData} {A : Type} [CommRing A]
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ} {am : Fin n → A}
    (w513829 : w140899 J ι = Ideal.span (Set.range am)) (W₀ : X'.affineOpens)
    (w783065 : W₀.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) (f : Γ(X', W₀)) (hf : f ∈ nonZeroDivisors Γ(X', W₀))
    (w759487 : (J.comap π).ideal W₀ = Ideal.span {f}) (l : Fin n) (v : Γ(X', W₀))
    (w573381 : (w837537 π ι W₀.1 w783065).hom (am l) = v * f) :
    w101614 π ι am l (X'.basicOpen v) ((X'.basicOpen_le v).trans w783065) := by
  set w930615 := w837537 π ι W₀.1 w783065 with hθ₀
  have hres := w742924 π ι (X'.basicOpen_le v) w783065
  set res := X'.presheaf.map (homOfLE (X'.basicOpen_le v)).op with w094253
  have hθ : ∀ a : A, (w837537 π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans w783065)).hom a =
      res.hom (w930615.hom a) := by
    intro a
    rw [hres]
    rfl
  have hu : IsUnit (res.hom v) := X'.toRingedSpace.isUnit_res_basicOpen v
  have w784762 : res.hom f ∈ nonZeroDivisors Γ(X', X'.basicOpen v) := by
    have := W₀.2.isLocalization_basicOpen v
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers v) Γ(X', X'.basicOpen v) hf
  have w571981 : ∀ m, ∃ s : Γ(X', W₀), w930615.hom (am m) = s * f := by
    intro m
    have hmem : w930615.hom (am m) ∈ (J.comap π).ideal W₀ := by
      rw [w005384 J π ι W₀ w783065, w513829]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
    rw [w759487, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  have hl : (w837537 π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans w783065)).hom (am l) =
      res.hom v * res.hom f := by
    rw [hθ, w573381, map_mul]
  refine ⟨?_, fun m => ?_⟩
  · rw [hl]
    exact mul_mem hu.mem_nonZeroDivisors w784762
  · rw [hl, hu.mul_left_dvd]
    obtain ⟨s, hs⟩ := w571981 m
    rw [hθ, hs, map_mul]
    exact dvd_mul_left _ _

theorem w341659 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    {A : Type} [CommRing A] {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ}
    {am : Fin n → A} (w513829 : w140899 J ι = Ideal.span (Set.range am)) {x' : X'}
    (hx : x' ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    ∃ (l : Fin n) (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      x' ∈ W ∧ w101614 π ι am l W hW ∧ am l ≠ 0 := by
  obtain ⟨W₀, f, w272801, w783065, hf, w759487⟩ := w158424 hπ.1 hx
  set w930615 := w837537 π ι W₀.1 w783065 with hθ₀
  have w703215 : ∀ m, w930615.hom (am m) ∈ (J.comap π).ideal W₀ := by
    intro m
    rw [w005384 J π ι W₀ w783065, w513829]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
  have w571981 : ∀ m, ∃ s : Γ(X', W₀), w930615.hom (am m) = s * f := by
    intro m
    have hmem := w703215 m
    rw [w759487, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  choose s hs using w571981
  have hfI : f ∈ (J.comap π).ideal W₀ := by
    rw [w759487]
    exact Ideal.mem_span_singleton_self f
  rw [w005384 J π ι W₀ w783065, w513829, Ideal.map_span, ← Set.range_comp,
    Ideal.mem_span_range_iff_exists_fun] at hfI
  obtain ⟨r, hr⟩ := hfI
  have hsum : (∑ m, r m * s m) * f = 1 * f := by
    rw [one_mul, Finset.sum_mul]
    conv_rhs => rw [← hr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.comp_apply, mul_assoc]
    exact congrArg (r m * ·) (hs m).symm
  have w313712 : ∑ m, r m * s m = 1 :=
    (mem_nonZeroDivisors_iff_right.mp hf) _ (by rw [sub_mul, hsum, sub_self]) |> sub_eq_zero.mp
  have w477261 : Ideal.span (Set.range s) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← w313712]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  have hcov := iSup_basicOpen_of_span_eq_top W₀.1 (Set.range s) w477261
  rw [← hcov] at w272801
  simp only [TopologicalSpace.Opens.mem_iSup, Set.mem_range] at w272801
  obtain ⟨_, ⟨l, rfl⟩, hxl⟩ := w272801
  have hN := w710841 w513829 W₀ w783065 f hf w759487 l (s l) (hs l)
  refine ⟨l, X'.basicOpen (s l), W₀.2.basicOpen (s l), _, hxl, hN, fun h0 => ?_⟩
  have w918091 := hN.1
  rw [h0, map_zero] at w918091
  have hsub : Subsingleton Γ(X', X'.basicOpen (s l)) := by
    refine ⟨fun a b => ?_⟩
    have ha := (mem_nonZeroDivisors_iff_right.mp w918091) a (mul_zero a)
    have hb := (mem_nonZeroDivisors_iff_right.mp w918091) b (mul_zero b)
    rw [ha, hb]
  have w754179 : (1 : Γ(X', X'.basicOpen (s l))) = 0 := Subsingleton.elim _ _
  have := congrArg (X'.presheaf.germ (X'.basicOpen (s l)) x' hxl).hom w754179
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end w439130.w772194.w631018
