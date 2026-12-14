import P.M82975
import P.M99478
set_option autoImplicit false

namespace w341306
open MvPolynomial NumberField IsDedekindDomain
namespace w881619
variable {n : ℕ}
theorem w105508 {A : Type} [CommRing A] {u : A} (h : IsUnit u) {F : MvPolynomial (Fin n) A} (s : w209013 F) : w209013 (C u * F) :=
  fun k _ φ x a b => by
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, (h.map φ).mul_right_eq_zero] at a b
    exact s k φ x a b
theorem w235474 {A : Type} [CommRing A] (g : Matrix (Fin n) (Fin n) A) (a : A) (F : MvPolynomial (Fin n) A) : subst g (C a * F) = C a * subst g F :=
  (map_mul _ _ _).trans (congrArg (· * subst g F) (aeval_C _ a))
variable (w582664 : w711768) {K : Type} [Field K]
include w582664
theorem v248192 (F : MvPolynomial (Fin n) K) (a α : Kˣ) (g γ : GL (Fin n) K) :
    C (α : K) * subst γ.val F = C ((α * a⁻¹ : Kˣ) : K) * subst (g⁻¹ * γ).val (C (a : K) * subst g.val F) := by
  rw [w235474, (w582664 n K F).2.1, ← Units.val_mul, mul_inv_cancel_left, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel_right]
theorem move (O : ValuationSubring K) {a : K} {m : GL (Fin n) K} {G : MvPolynomial (Fin n) K} (v : O.valuation a = 1)
    (h : ∀ i j, m.val i j ∈ O ∧ (m⁻¹).val i j ∈ O) (g : w966096 O G) : w966096 O (C a * subst m.val G) := by
  obtain ⟨F, rfl, s⟩ := g
  obtain ⟨m₀, e⟩ := w881619.lift O m h
  obtain ⟨a₀, rfl⟩ : ∃ a₀ : O, O.subtype a₀ = a := ⟨⟨a, (O.valuation_le_one_iff a).1 v.le⟩, rfl⟩
  exact ⟨C a₀ * subst m₀.val F, by rw [map_mul, map_C, ((w582664 n O F).2.2.2.2.2.1 K O.subtype).1, e],
    w105508 ((O.valuation_eq_one_iff a₀).2 v) ((w582664 n O F).2.2.2.2.1 m₀ s)⟩
end w881619

theorem w389833 : w629461 → w711768 → w996879 → w625984 → w144199 → w198344 → w249689 → w321121 := by
  classical
  intro el w582664 gi w281353 sh w733344 w845128 n d r d3
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, g1⟩ := w733344 n r
  obtain ⟨c₂, g2⟩ := w733344 1 r
  obtain ⟨c, hc⟩ := w845128 n d r d3
  refine ⟨r * (c * (1 + c₁ + c₂)), fun K _ _ hr S F hF w779923 => ?_⟩
  obtain ⟨P0, D1, w794754⟩ := w881619.w225675 S
  obtain ⟨w674330, w399631⟩ := w281353.2 K
  have d0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨v₀, n0⟩ : ∃ v, v ∉ S := by_contra fun h => by
    obtain ⟨k, q⟩ := (w281353.1 K _ ((∏ w ∈ S, Ideal.absNorm w.asIdeal + 1 : ℕ) : K)⁻¹ P0).1 fun O o => by
      obtain rfl | ⟨v, rfl⟩ := w674330 O
      · exact ValuationSubring.mem_top _
      · exact (w399631 S v (not_not.1 (not_exists.1 h v)) o).elim
    exact P0.ne' (w881619.w033074 q)
  have w350296 : C ((1 : Kˣ) : K) * subst (1 : GL (Fin n) K).val F = F := by rw [Units.val_one, Units.val_one, C_1, one_mul, (w582664 n K F).1]
  have w942729 : ∀ (α : Kˣ) (γ : GL (Fin n) K), w209013 (C (α : K) * subst γ.val F) := fun α γ => by
    obtain ⟨a, g, G, q, s⟩ := w779923 v₀ n0
    rw [w881619.v248192 w582664 F a α g γ, ← q]
    exact w881619.w105508 (Units.isUnit _) ((w582664 n K _).2.2.2.2.1 _ (((w582664 n _ G).2.2.2.2.2.1 K _).2.2.2.2 s))
  obtain ⟨l, w110838⟩ := e.ne K F d0 hF (w350296 ▸ w942729 1 1)
  obtain ⟨S₀, h₀⟩ := w881619.v187697 (insert (val F (e.φ l)) (insert (val F (e.φ l))⁻¹ (insert (d : K)⁻¹ (insert 0 (F.support.image F.coeff)))))
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ (a : Kˣ) (g : GL (Fin n) K), (v ∉ S₀ → a = 1 ∧ g = 1) ∧
      (v ∉ S → w966096 (v.valuation K).valuationSubring (C (a : K) * subst g.val F)) := fun v => by
    by_cases m : v ∈ S₀
    · by_cases m' : v ∈ S
      · exact ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h m').elim⟩
      · obtain ⟨a, g, h⟩ := w779923 v m'
        exact ⟨a, g, fun h => (h m).elim, fun _ => h⟩
    · have k := h₀ v m
      simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k
      refine ⟨1, 1, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
      rw [w350296]
      exact (gi n d e K _ F hF (w881619.v791575 _ d0 (natCast_mem _ d) k.2.2.1)).2 ⟨fun α => (em (α ∈ F.support)).elim (fun h => k.2.2.2.2 h)
        fun h => (notMem_support_iff.1 h).symm ▸ k.2.2.2.1, l, w881619.v791575 _ w110838 k.1 k.2.1⟩
  choose a g w802905 w538570 using ch
  obtain ⟨s, hs⟩ := w881619.w443571 K
  obtain ⟨γ, b, w277002, w283160, hb⟩ := g1 K hr S₀ g fun v m => (w802905 v m).2
  obtain ⟨γ', b', w334803, bl', hb'⟩ := g2 K hr S₀ (fun v => s (a v)) fun v m => (congrArg s (w802905 v m).1).trans (map_one s)
  obtain ⟨α, hα⟩ := hs γ'
  have hG : (C (α : K) * subst γ.val F).IsHomogeneous d := ((w582664 n K F).2.2.1 _ d hF).C_mul _
  obtain ⟨h, hh⟩ := hc K hr (b * b' * ∏ w ∈ S, Ideal.absNorm w.asIdeal) _ (Nat.mul_pos (Nat.mul_pos w277002 w334803) P0) hG fun O o => by
    obtain rfl | ⟨v, rfl⟩ := w674330 O
    · have t : ∀ x : K, x ≠ 0 → (⊤ : ValuationSubring K).valuation x = 1 := fun x z =>
        w881619.v791575 _ z (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      exact (gi n d e K _ _ hG (t _ d0)).2 ⟨fun _ => ValuationSubring.mem_top _, (e.ne K _ d0 hG (w942729 α γ)).imp fun _ => t _⟩
    obtain ⟨u, w991243⟩ := w881619.v236714 _ o
    obtain ⟨u1, w780697⟩ := w881619.v236714 _ u
    have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
    have w := hb' v 0 0
    simp only [(hα (a v)).1, (hα (a v)).2] at w
    rw [w881619.v248192 w582664 F (a v) α (g v) γ]
    refine w881619.move w582664 _ (w881619.v791575 _ (Units.ne_zero _) (mm _ w.1) (w881619.w215329 _ w780697 (mm _ w.2))) (fun i j => ⟨mm _ (hb v i j).1, ?_⟩) (w538570 v fun m => w399631 S v m w991243)
    rw [mul_inv_rev, inv_inv]
    exact w881619.w215329 _ u1 (mm _ (hb v i j).2)
  obtain ⟨H, H1, H2, w478572⟩ := w881619.v952775 c D1 w277002 w334803 P0 w283160 bl'
  refine ⟨α, γ * h, fun β => ?_⟩
  have y := (sh K _).2.1 H H1 ⟨(hh β).1, fun ι => ((hh β).2 ι).trans H2⟩
  rw [w881619.w235474, (w582664 n K F).2.1, hr] at y
  rw [mul_assoc (r : ℝ), ← w794754]
  exact y.trans (mul_le_mul_of_nonneg_left w478572 r.cast_nonneg)

end w341306
