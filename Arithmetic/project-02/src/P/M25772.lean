import P.M84505
import P.M86093

noncomputable section
namespace w439130.v240138.w692647
open w563048.V Module Polynomial Height
open w285463 w285463.v861911 w285463.v296206 w478512

namespace w417621

theorem mono {K L : Type} [Field K] [Field L] [Algebra K L] {g m N : ℕ} {x : v921748 K L} {y : Fin m → v921748 K L} {τ : L}
    {T : Finset (v930162 K L)} {h h' : ℝ} (H : w651180 g x y τ T N h) (le : h ≤ h') : w651180 g x y τ T N h' := by
  obtain ⟨s, hs⟩ := H
  refine ⟨s, fun E _ _ σ hσ => ?_⟩
  obtain ⟨μ, μ', h₁, h₂, h₃⟩ := hs E σ hσ
  exact ⟨μ, μ', h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))⟩

theorem w810146 {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] (ψ : E →ₐ[F] K) {f : F[X]}
    {n : ℕ} {α : Fin n → E} (h : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (a : K) :
    aeval a f = 0 ↔ ∃ i, a = ψ (α i) := by
  have e : aeval a f = eval₂ (ψ : E →+* K) a (f.map (algebraMap F E)) := by
    rw [eval₂_map, ψ.comp_algebraMap, aeval_def]
  rw [e, h, eval₂_finsetProd, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end w417621
open w417621

theorem w138714 (h : w424773) : w692647.v879065 := by
  intro g m hyp Φ₀ ν ν' s r k w649625 pos w063158
  let Φ : w903946 := ⟨Φ₀, ν, ν', s, r, k, w649625, pos, w063158⟩
  obtain ⟨N, hN⟩ := h.w156516 Φ g m hyp
  obtain ⟨c₁, hc₁⟩ := h.w163805 N N.pos
  obtain ⟨c₂, hc₂⟩ := h.w799835 N N.pos
  refine ⟨2 * Real.log N + max c₁ c₂, fun F _ _ P w hg hw => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨L, _, _, _, ι, x, y, d, S, E, _, _, σ, a, b, w281695, top, low, size, w425014, w744003, e⟩ := h.w612604 Φ m F K P w hw
  obtain ⟨T, good, hT⟩ := hN K L d S x y (w281695.w236986.trans hg) top w281695.w560302 low
  have w117464 : ∀ τ, x.v121985 τ = 1 → ∀ c ≤ max c₁ c₂,
      w651180 g x y τ T N (w + (2 * Real.log N + max c₁ c₂) - c) := fun τ hτ c hc => by
    obtain ⟨l, w702372, hl⟩ := h.w032641 K L Φ d S x τ _ _ hτ (size τ hτ) w425014 w744003
    let : Algebra E K := σ.toAlgebra
    have : Algebra.IsAlgebraic E K := .tower_top (K := ℚ) E
    refine mono (h.w507919 K L E g m _ _ Φ.k N x y τ T a b l pos (w478512.w417621.v164908 w425014.1) (w478512.w417621.v164908 w744003.1) w702372
      fun β hβ => ?_) (by rw [← e]; linarith)
    obtain ⟨Δ, hΔ, wi, w104601⟩ := hT β hβ
    exact ⟨Δ, hΔ, wi, hl _ _ (good Δ hΔ).1.ord w104601⟩
  refine ⟨fun E' _ _ _ u f n α hu hf => ?_, fun j I w586492 hj hI => ?_⟩
  · obtain ⟨z, mem, ord, inj, root⟩ := h.w408672 K L F P ι m x y u f w281695 hu
    obtain rfl : g = 0 := hg.symm.trans z
    have : Algebra.IsAlgebraic F E' := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let ψ : E' →ₐ[F] K := IsAlgClosed.lift
    let : Algebra E' K := ψ.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic E' K := .tower_top (K := ℚ) E'
    have o : x.v121985 (ι u)⁻¹ = 1 := by rw [← zpow_neg_one, x.w674486, ord]; rfl
    have two : ∃ i i', α i ≠ α i' := by
      obtain ⟨i, hi⟩ := (w810146 ψ hf _).1 ((root _).2 ⟨⟨0, by omega⟩, rfl⟩)
      obtain ⟨i', hi'⟩ := (w810146 ψ hf _).1 ((root _).2 ⟨⟨1, by omega⟩, rfl⟩)
      exact ⟨i, i', fun c => zero_ne_one (congrArg Fin.val (inj (hi.trans (c ▸ hi'.symm))))⟩
    have := hc₁ K L E' m n x y (ι u) T _ α mem ord w281695.w560302 two
      (fun i => (root _).1 ((w810146 ψ hf _).2 ⟨i, rfl⟩))
      (fun Δ hΔ => (good Δ hΔ).1) (w117464 _ o c₁ (le_max_left _ _))
    rwa [sub_add_cancel] at this
  · obtain ⟨ψ, τ, ring, deg, w684590⟩ := h.w503288 K L F P ι m x y j I w281695 hj hI
    subst hg
    have := hc₂ K L F _ I ψ _ m x y τ T _ w586492 deg ring w281695.w560302 w684590 good (w117464 τ ring.param c₂ (le_max_right _ _))
    rwa [sub_add_cancel] at this

end w439130.v240138.w692647
