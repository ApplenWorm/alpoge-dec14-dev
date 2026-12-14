module
public import P.M95310
public import P.M28082

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open Module NumberField w681870

namespace w892818

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem w744370 (a : K →+* w687479) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* w687479, w475692 a ψ ∧ w041200 (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* w687479 := a.comp e.symm.toRingHom
  have w313463 : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have w774950 : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => w313463 k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap w687479 w687479).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent w687479 (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent w687479 (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    haveI : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero w774950, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [v489398, inv_mul_cancel₀ w774950]

section w664323

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F]
  {a : L →+* w687479} {ψ : K →+* F} {g : ℕ}

theorem w300627 (hL : w282408) (hB : w202453) (hψ : w475692 a ψ) (m : w219925 L K g)
    (σ : w687479 →+* ℂ) : m.w484065 (σ.comp a) = w144350 σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have w713276 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis w713276 σ).symm

theorem w918089 (hL : w282408) (hB : w202453) (hψ : w475692 a ψ) (m : w219925 L K g)
    (hm : m.v703907) : v024771 (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have w713276 : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr w713276, fun σ => ?_⟩
  rw [← w300627 hL hB hψ m σ]
  exact hm _

end w664323

end w892818

public theorem w581250 : w563693 := by
  intro w748681 hAB w686387 hN w898539 w911481 w493937 R C C' w512847 hLog K _ A m hm
  obtain ⟨S, hS⟩ := (w898539 K A).2
  have w974735 := hLog 0 K A S hS m hm
  have hcov : ∃ (F : Type) (_ : Field F) (_ : Algebra w687479 F) (ψ : A.v777681 →+* F),
      w475692 (algebraMap K w687479) ψ ∧ w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rcases Nat.eq_zero_or_pos A.dim with h0 | hg
    · have hs := ((w898539 K A).1 h0).2
      have w713276 : (m.coeff : A.v777681) ≠ 0 := by simpa using m.coeff_ne_zero
      obtain ⟨ψ, hψ, hc⟩ := w892818.w744370 (algebraMap K w687479) hs h0 _
        (fun j => (m.coord j : A.v777681)) w713276
      exact ⟨w687479, inferInstance, inferInstance, ψ, hψ, hc⟩
    · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := w512847 0 K A
      obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, w978001, w032312, w300605, _c, hψ, w217862, -⟩ :=
        hN A.dim μ 2 two_pos K A (algebraMap K w687479) τ u W T hg hμ even_two hτ hW hu hzar
      have hreg := w892818.w918089 w748681 hAB hψ m hm
      obtain ⟨c₁, hc₁⟩ := (w217862.2.2 _ _).1 hreg
      exact ⟨F, inferInstance, inferInstance, ψ, hψ,
        w686387.1 F F (AlgHom.id w687479 F) A.dim φ₀ x₀ _ _ c₁ w217862.2.1 hc₁⟩
  obtain ⟨F, _, _, ψ, hψ, hc⟩ := hcov
  have hbot := w911481 K A.v777681 F (algebraMap K w687479) ψ hψ A.dim m hm hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have htop : m.w309385 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) w974735
  refine ⟨m.w309385.toReal / finrank ℚ K, ?_, fun H hH => ?_⟩
  · have h : (finrank ℚ K : ℝ) * (m.w309385.toReal / finrank ℚ K) = m.w309385.toReal := by
      field_simp
    rw [h, EReal.coe_toReal htop hbot]
  · have hlb := w493937 A.dim K A.v777681 m H
      (fun y hy => w221130 K A y hy.isIntegral) hm hH
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hlb
    rw [div_le_iff₀ hd]
    linarith

end w439130.w611278.Dual
