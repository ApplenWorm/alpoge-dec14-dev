import P.M09421
import P.M29630
import P.M57298

namespace w595962

open w807688 NumberField MvPolynomial w123946 TensorProduct

theorem w766761.v663963 {K : w870640} {A : w589644 K} {ι F Ω : Type} [Field F] [Field Ω] {c : w874488 A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : w766761 c O π (ψ.comp i) T) :
    w766761 c O π i (T.comap ψ) := by
  let c' : v209447 A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, v129616 (T.comap ψ) x 1 ↔ v129616 T (fun k => ψ (x k)) 1 := by simp [v129616]
  have co : ∀ {P : w300491 A i} {x}, c.w375031 P.v207258 x →
      c.w375031 (w300491.map A ψ rfl P).v207258 fun k => ψ (x k) := fun h => v209447.w588642.map c' ψ h
  refine ⟨fun P Q x y hx hy w507285 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx w507285 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 w507285) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.w360555 (P - Q).v207258
    obtain ⟨a, rfl⟩ := (v209447.w588642.smul c' (co hz)).1 (map_sub (w300491.map A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (v209447.w588642.smul c' hz).2 ⟨_, rfl⟩, one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 w507285)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem w150462 : w520252 := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K w340002)).toAlgebra
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := w698701 K F
  have hw : w = w217432.w711555.v113605 (E.e.comp (algebraMap K w340002)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ := w401566 ψ ⟨e, fun _ => rfl⟩ (S := v942309 E.e) hR (Subring.ext fun z =>
    (w217432.w711555.w480797 (E.e.comp (algebraMap K w340002))).symm.trans (hw ▸ .rfl))
  exact .v663963 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end w595962
