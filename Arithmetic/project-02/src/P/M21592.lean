module
public import P.M13190

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w822190
variable (S : w192698)

theorem w524964 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.v294081 K₀} (w512847 : S.w213036 Z = Set.univ) {ζ : Fin (S.r + 1) → K₀} (hζ : Z.v753664 ζ)
    {T₀ : Finset (Fin (S.r + 1))} (hT : AlgebraicIndependent S.E fun t : T₀ => ζ t) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra S.k K₂) (_ : Algebra S.E K₂) (_ : IsScalarTower S.k S.E K₂)
      (i i' : K₀ →ₐ[S.E] K₂) (s s' : K₂),
      AlgebraicIndependent S.E (Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ : Unit => s)
        (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ : Unit => s')) ∧
      ∀ b b' : Fin (S.r + 1), ζ b ≠ 0 → ζ b' ≠ 0 →
        (∀ j, aeval (fun l => s * (i (ζ l) / i (ζ b))) (S.ρ j) = 0) ∧
        (∀ j, aeval (fun l => s' * (i' (ζ l) / i' (ζ b'))) (S.ρ j) = 0) ∧
        ∀ (p q : S.G.v294081 S.E) (x y : Fin (S.r + 1) → S.E), p.v753664 x → q.v753664 y → x b ≠ 0 → y b' ≠ 0 →
          w309589 S.E (Sum.elim (fun l => s * (i (ζ l) / i (ζ b))) fun l => s' * (i' (ζ l) / i' (ζ b')))
            (Sum.elim x y) := by
  classical
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let w056248 := FractionRing (MvPolynomial Unit S.E)
  let w686601 : w056248 := algebraMap (MvPolynomial Unit S.E) w056248 (X ())
  obtain ⟨L₁, _, _, _, _, i₀, j₀, h₀⟩ := w883088.w384627 S.k S.E K₀ w056248
  obtain ⟨K₂, _, _, _, _, i₁, i₁', h₁⟩ := w883088.w384627 S.k S.E L₁ L₁
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i₁.comp i₀, i₁'.comp i₀, i₁ (j₀ w686601),
    i₁' (j₀ w686601), ?_, fun b b' hb hb' => ?_⟩
  · have hs : AlgebraicIndependent S.E fun _ : Unit => w686601 :=
      (MvPolynomial.algebraicIndependent_X Unit S.E).map'
        (f := IsScalarTower.toAlgHom S.E (MvPolynomial Unit S.E) w056248) (IsFractionRing.injective _ _)
    have h1 := w578328.w027764 i₀ j₀ h₀ hT hs
    have h2 := w578328.w027764 i₁ i₁' h₁ h1 h1
    convert h2 using 1
    funext v
    rcases v with (t | u) | (t | u) <;> rfl
  have w324854 : w686601 ≠ 0 := fun h => X_ne_zero (R := S.E) () (IsFractionRing.injective _ w056248 (h.trans (map_zero _).symm))
  have w619250 : ∀ (f : K₀ →ₐ[S.E] K₂) (c : K₂), c ≠ 0 → ∀ (o : Fin (S.r + 1)), ζ o ≠ 0 →
      ∀ j, aeval (fun l => c * (f (ζ l) / f (ζ o))) (S.ρ j) = 0 := by
    intro f c hc o ho j
    have hm := S.G.w508735 S.homogeneous (f.restrictScalars S.k) hζ
    have hfo : f (ζ o) ≠ 0 := (map_ne_zero f).2 ho
    have h := hm.smul (div_ne_zero hc hfo)
    have e : (fun l => c * (f (ζ l) / f (ζ o))) = (c / f (ζ o)) • fun l => (f.restrictScalars S.k) (ζ l) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, AlgHom.coe_restrictScalars']
      ring
    rw [e]
    exact w473788.v294081.v753664.v754373 S.homogeneous h j
  refine ⟨w619250 _ _ ((map_ne_zero i₁).2 ((map_ne_zero j₀).2 w324854)) b hb,
    w619250 _ _ ((map_ne_zero i₁').2 ((map_ne_zero j₀).2 w324854)) b' hb', fun p q x y hp hq hx hy => ?_⟩
  have w313712 : ∀ (p : S.G.v294081 S.E) (x : Fin (S.r + 1) → S.E) (o : Fin (S.r + 1)), p.v753664 x → x o ≠ 0 → ζ o ≠ 0 →
      w938265 S.E (fun l => i₀ ((ζ o)⁻¹ * ζ l) * j₀ w686601) fun l => (x o)⁻¹ * x l * x o := by
    intro p x o hp hx ho
    have w253622 : Z.w440010 S.E p := w651656.w104839 S w512847 S.E p
    have hξ := hζ.smul (inv_ne_zero ho)
    have hx' := hp.smul (inv_ne_zero hx)
    have hs1 := (w473788.v294081.w486827 (b := o) hξ hx' (by simp [ho]) (by simp [hx])).1 w253622
    have J := (w984983 hs1).v908891 i₀ j₀ h₀ (w947527 (x o))
    have J' := J.aeval (fun l : Fin (S.r + 1) => X (Sum.inl l) * X (Sum.inr ()))
    simpa using J'
  have J := (w313712 p x b hp hx hb).v908891 i₁ i₁' h₁ (w313712 q y b' hq hy hb')
  have e1 : (Sum.elim (fun l => i₁ (j₀ w686601) * ((i₁.comp i₀) (ζ l) / (i₁.comp i₀) (ζ b)))
      fun l => i₁' (j₀ w686601) * ((i₁'.comp i₀) (ζ l) / (i₁'.comp i₀) (ζ b'))) =
      Sum.elim (fun l => i₁ (i₀ ((ζ b)⁻¹ * ζ l) * j₀ w686601)) fun l => i₁' (i₀ ((ζ b')⁻¹ * ζ l) * j₀ w686601) := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr, AlgHom.comp_apply, map_mul, map_inv₀] <;> ring
  have e2 : Sum.elim x y = Sum.elim (fun l => (x b)⁻¹ * x l * x b) fun l => (y b')⁻¹ * y l * y b' := by
    funext v
    rcases v with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> field_simp
  rw [e1, e2]
  exact J.w367744

end w822190
end w387988.w430892
