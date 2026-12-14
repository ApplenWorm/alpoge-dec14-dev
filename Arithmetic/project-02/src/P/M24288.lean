import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w267310

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

def w767388 (G : Finset W) (P : W → Prop) (G' : Finset W) (S : Finset K) : Prop :=
  w534867 S ∧ ∀ (V : ValuationSubring K) (γ : V.ValueGroup) (w : W),
    w ∈ v509008 V γ (G' : Set W) ↔ P w ∧ w ∈ v509008 V (γ * v115716 (v510590 K S) V) (G : Set W)

variable [IsAlgClosed K]

theorem v791119 (G : Finset W) (la : W →ₗ[K] K) :
    ∃ (G' : Finset W) (S : Finset K), w767388 G (fun w => la w = 0) G' S := by
  by_cases h : ∀ g ∈ G, la g = 0
  · refine ⟨G, 1, w605692, fun V γ w => ⟨fun hw => ⟨?_, ?_⟩, fun hw => ?_⟩⟩
    · have hle : Submodule.span K (G : Set W) ≤ LinearMap.ker la :=
        Submodule.span_le.mpr fun g hg => h g hg
      exact hle (v361618 hw)
    · rwa [w445680, mul_one]
    · rw [w445680, mul_one] at hw
      exact hw.2
  simp only [not_forall] at h
  obtain ⟨g₁, hg₁, w713276⟩ := h
  have hS : w534867 (G.image la) := ⟨la g₁, Finset.mem_image_of_mem _ hg₁, w713276⟩
  refine ⟨(G ×ˢ G).image (fun p => la p.1 • p.2 - la p.2 • p.1), G.image la, hS,
    fun V γ w => ⟨fun hw => ⟨?_, ?_⟩, ?_⟩⟩
  · have hle : Submodule.span K
        (((G ×ˢ G).image (fun p : W × W => la p.1 • p.2 - la p.2 • p.1) : Finset W) : Set W) ≤
        LinearMap.ker la := by
      refine Submodule.span_le.mpr ?_
      intro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      obtain ⟨p, _, rfl⟩ := hz
      simp [mul_comm]
    exact hle (v361618 hw)
  · refine w909118 (fun z hz => ?_) hw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product] at hz
    obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := hz
    refine sub_mem (w524130 (Finset.mem_coe.mpr h2) ?_) ?_
    · simpa using w356637 (K := K) hS V (Finset.mem_image_of_mem la h1)
    · refine w524130 (Finset.mem_coe.mpr h1) ?_
      simpa using w356637 (K := K) hS V (Finset.mem_image_of_mem la h2)
  · rintro ⟨hla, hw⟩
    obtain ⟨c, hc, rfl⟩ := v674953.mp hw
    obtain ⟨s, hs, w671154⟩ := w859990 (K := K) hS V
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hs
    replace w671154 : V.valuation (la g₀) = v115716 (v510590 K (G.image la)) V := w671154
    have hz := w781220 (v510590 K (G.image la)) V
    have h0 : la g₀ ≠ 0 := fun h0 => hz (by rw [← w671154, h0, map_zero])
    have hsum : ∑ g ∈ G, c g * la g = 0 := by simpa [map_sum] using hla
    have e : ∑ g ∈ G, c g • g = ∑ g ∈ G, (c g / la g₀) • (la g₀ • g - la g • g₀) := by
      simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, div_mul_cancel₀ _ h0,
        ← Finset.sum_smul]
      have h' : ∑ g ∈ G, c g / la g₀ * la g = 0 := by
        simp only [div_mul_eq_mul_div, ← Finset.sum_div, hsum, zero_div]
      rw [h', zero_smul, sub_zero]
    rw [e]
    refine sum_mem fun g hg => w524130 ?_ ?_
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      exact ⟨(g₀, g), ⟨hg₀, hg⟩, rfl⟩
    · rw [map_div₀, w671154, div_eq_mul_inv]
      calc V.valuation (c g) * (v115716 (v510590 K (G.image la)) V)⁻¹
          ≤ γ * v115716 (v510590 K (G.image la)) V * (v115716 (v510590 K (G.image la)) V)⁻¹ :=
            mul_le_mul' (hc g hg) le_rfl
        _ = γ := mul_inv_cancel_right₀ hz γ

theorem v828609 (G : Finset W) (l : List (W →ₗ[K] K)) :
    ∃ (G' : Finset W) (S : Finset K), w767388 G (fun w => ∀ la ∈ l, la w = 0) G' S := by
  induction l with
  | nil => exact ⟨G, 1, w605692, fun V γ w => by simp [w445680 (K := K) (F := K)]⟩
  | cons la l ih =>
    obtain ⟨G₁, S₁, hS₁, h₁⟩ := ih
    obtain ⟨G₂, S₂, hS₂, h₂⟩ := v791119 G₁ la
    refine ⟨G₂, S₂ * S₁, hS₂.mul hS₁, fun V γ w => ?_⟩
    rw [h₂, h₁, w633515 hS₂ hS₁, mul_assoc]
    simp only [List.forall_mem_cons]
    tauto

end w267310

theorem w267310 : w990386 := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ _ G A
  have := hx.closed
  obtain ⟨G', S, hS, h⟩ := w267310.v828609 G
    (List.ofFn fun i => ((Module.finBasis K (W ⧸ A)).coord i).comp A.mkQ)
  have hA : ∀ w, (∀ la ∈ List.ofFn (fun i => ((Module.finBasis K (W ⧸ A)).coord i).comp A.mkQ),
      la w = 0) ↔ w ∈ A := by
    intro w
    simp only [List.forall_mem_ofFn_iff, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Basis.forall_coord_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  exact ⟨G', S, hS, fun V γ w => (h V γ w).trans (and_congr_left fun _ => hA w)⟩

end w439130.w893729.w657597
