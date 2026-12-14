import P.M16726
import P.M28137
import P.M44118

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem w554870 (x : w689164 (w667447 ι V)) :
    x.eval (w124998 p dep N y) ≤ (w465421 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (w124998 p dep N y) ⊔ x'.eval (w124998 p dep N y) ≤ (w465421 p dep N y x ⊓ w465421 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (w124998 p dep N y) ⊓ x'.eval (w124998 p dep N y) ≤ (w465421 p dep N y x ⊔ w465421 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem w286569 (x : w689164 (w667447 ι V)) :
    (w465421 p dep N y x).map (w722469 p dep (w080701.w702044 p) N).subtype ≤
      w749805 p dep (w080701.w702044 p) N (x.eval (w124998 p dep N y)) := by
  have h := w742792.1 (w554870 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (w465421 p dep N y x).dualAnnihilator =
      w181772 p dep (w080701.w702044 p) N ((w465421 p dep N y x).map (w722469 p dep (w080701.w702044 p) N).subtype) := by
    rw [w181772, Submodule.comap_map_eq_of_injective (w722469 p dep (w080701.w702044 p) N).injective_subtype]
  rw [e, w073237]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem w911132 {b : Submodule K (w461399 p dep K N)} {F : v129527 K dep} {z : w300491 p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ w240864 p dep K 1 θ, F * Q ∈ w749805 p dep K N b) :
    (Module.finrank K (w240864 p dep K 1 θ) : ℝ) ≤ w850890 (w181772 p dep K N (w084218 dep K z (w502878 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : w502878 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [w502878]
  have := w222513 (a := w181772 p dep K N (w084218 dep K z (w502878 Finset.univ) θ)) (b := b)
    (M := (w240864 p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [w073237, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : v159054 dep K z Q ∈ w518310 p dep K 1 θ := w397400 hF h2
      have h4 := w987774 (fun _ => zero_le_one) z hQ
      have h5 : v159054 dep K z Q = 0 := by
        by_contra w911673
        obtain ⟨a, ha⟩ := support_nonempty.2 w911673
        exact lt_asymm (w230301.1 h3 a ha) (w516864.1 h4 a ha)
      have h7 := w150186 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, w540329] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [w850890, le_sub_iff_add_le]
  exact_mod_cast this
end

theorem w892466 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) :
    (w689164.atom (w667447.t v Finset.univ θ) : w689164 (w667447 ι V)).eval (w124998 p dep N y) =
      w181772 p dep (w080701.w702044 p) N (w084218 dep (w080701.w702044 p) (w664217 p (w080701.w702044 p) (y v)) (w502878 Finset.univ) (θ * N)) :=
  rfl

theorem w250032 : w713533 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ w240864 p dep (w080701.w702044 p) 1 (θ * N),
      F * Q ∈ w749805 p dep (w080701.w702044 p) N (x'.eval (w124998 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (w722469 p dep (w080701.w702044 p) N).subtype) hA
    exact w286569 x' hm
  have key := w911132 (N := N) (b := x'.eval (w124998 p dep N y)) (θ := θ * N) hF hb
  rw [← w892466 (N := N) (y := y) v θ] at key
  rw [w726233]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end w439130.w949381
