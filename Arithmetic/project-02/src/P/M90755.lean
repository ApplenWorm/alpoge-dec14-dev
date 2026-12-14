import P.M07316
import P.M64408

namespace w630365.w167906.w730583

open CategoryTheory AlgebraicGeometry MonObj w387988.w430892 w864268 w932056

theorem w961931 {K : w186652} (G : w167906 K) :
    Function.Surjective (w885907 G v864631) := by
  intro P
  obtain ⟨s, hs, h⟩ := v768555 P
  obtain ⟨f, w596599, hf⟩ : ∃ f ∈ s, f ≠ 0 := by
    by_contra w713276
    push Not at w713276
    rw [Ideal.span_eq_bot.2 w713276] at hs
    exact bot_ne_top hs
  obtain ⟨Q, hQ⟩ := h f w596599
  have hle : Submonoid.powers f ≤ IsUnit.submonoid v864631 :=
    (Submonoid.powers_le (P := IsUnit.submonoid v864631)).2 (IsUnit.mk0 f hf)
  let e : v864631 ≃ₐ[v864631] Localization.Away f := IsLocalization.atUnits _ _ hle
  let g : Localization.Away f →ₐ[K] v864631 := (e.symm : Localization.Away f →ₐ[v864631] v864631).restrictScalars K
  have hg : g.comp (IsScalarTower.toAlgHom K v864631 (Localization.Away f)) = AlgHom.id K v864631 := by
    ext x
    change e.symm (algebraMap v864631 (Localization.Away f) x) = x
    exact e.symm.commutes x
  refine ⟨w189154 g ≫ Q, ?_⟩
  change (w189154 g ≫ Q) ≫ G.proj.hom.hom = P
  have w759487 := w405860 (IsScalarTower.toAlgHom K v864631 (Localization.Away f)) g
  rw [hg, w378795] at w759487
  rw [Category.assoc, hQ, ← Category.assoc]
  exact (congrArg (· ≫ P) w759487).symm.trans (Category.id_comp P)

theorem w806914 {t m : ℕ} (hm : m ≠ 0) (u : Fin t → v864631ˣ) : ∃ v, v ^ m = u := by
  have key (a : v864631ˣ) : ∃ b : v864631ˣ, b ^ m = a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : v864631) (Nat.pos_of_ne_zero hm)
    have w333658 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm] at hz
      exact a.ne_zero hz.symm
    exact ⟨Units.mk0 z w333658, Units.ext (by simpa using hz)⟩
  choose b hb using key
  exact ⟨fun j => b (u j), funext fun j => by simpa using hb (u j)⟩

theorem w133838 (w331879 : w273253) (w290048 : w351732) (presentation : v897773)
    (w634787 : w698173) (w058790 : w366495) (K : w186652) [NumberField K] (G : w167906 K)
    (m : ℕ) (hm : m ≠ 0) (P : G.v294081) : ∃ Q, Q ^ m = P := by
  obtain ⟨x, hx⟩ := w073509 w331879 w290048 presentation w634787 w058790 K G.base m hm
    (w885907 G v864631 P)
  obtain ⟨P₀, rfl⟩ := w961931 G x
  obtain ⟨u, hu⟩ := (G.exact (algebraMap K v864631) (P * (P₀ ^ m)⁻¹)).1 (by
    change w885907 G v864631 (P * (P₀ ^ m)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, hx, mul_inv_cancel])
  obtain ⟨v, rfl⟩ := w806914 hm u
  refine ⟨P₀ * G.w208618 _ v, ?_⟩
  rw [mul_pow, ← map_pow, hu, mul_comm, inv_mul_cancel_right]

end w630365.w167906.w730583
