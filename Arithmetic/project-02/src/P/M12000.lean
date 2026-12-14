import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w272701 : w035547 := by
  intro T w147088 w482950 w744769 L Ω F _ _ _ _ _ _ t hB X b S M hM P hP
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have w384032 := w482950 L Ω F t hB X b S M hM 2
  have w493005 := w744769 L Ω F t hB X b S M hM
  have hl : ∀ β : P, ∃ ξ : F →ₗ[Ω] Ω, ∀ a ∈ M.v129527 β.1, (w360801 M β.1 a ↔ b.1 (ξ a) ≤ 1) := by
    intro β
    obtain ⟨l, -, hl⟩ := w493005 β.1 (hP β.2)
    obtain ⟨c, hc⟩ := hm.group (S.w224517 β.1).1 (M.par β.1)
    obtain ⟨c', w911698, -, hc'⟩ := (hM.par β.1).2.2 (hP β.2)
    have w484628 : M.par β.1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hc'
      exact w911698 ((algebraMap Ω F).injective (hc'.symm.trans (map_zero _).symm))
    have hbc : b.1 c ≠ 0 := by
      rw [← hc]
      exact (Valuation.ne_zero_iff _).mpr w484628
    refine ⟨c⁻¹ • l, fun a ha => ?_⟩
    rw [(hl a ha).2, hc, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hbc), mul_one]
  choose ξ hξ using hl
  set η : P → F →ₗ[Ω] Ω := fun β => (ξ β).comp (LinearMap.mulRight Ω (M.gen X β.1 ^ 2)) with hη
  set ν : F → ℝ≥0 := w460837 X 2 b.1 ⊔ fun v => Finset.univ.sup fun a => b.1 (η a v) with hν
  have w621878 : v885827 b.1 (w460837 X 2 b.1) (X.R 2 0) := by exact_mod_cast w384032.2.1
  have w493687 : v885827 b.1 ν (X.R 2 0) := w147088 Ω F P b.1 (w460837 X 2 b.1) (X.R 2 0) η w621878
  have key : ∀ q ∈ X.R 2 0, (q ∈ w717762 X b.1 M P ↔ ν q ≤ 1) := by
    intro q hq
    rw [w040462, hν, Pi.sup_apply, sup_le_iff, Finset.sup_le_iff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      have hb : q ∈ v142819 X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨h1, fun a _ => ?_⟩
      exact (hξ a _ ((w384032.1 q).mp hb a.1)).mp (h2 a.1 a.2)
    · rintro ⟨h1, h2⟩
      have hb : q ∈ v142819 X b.1 2 := ⟨by exact_mod_cast hq, by exact_mod_cast h1⟩
      refine ⟨hb, fun β hβ => ?_⟩
      exact (hξ ⟨β, hβ⟩ _ ((w384032.1 q).mp hb β)).mpr (h2 ⟨β, hβ⟩ (Finset.mem_univ _))
  obtain ⟨r, e, w477261, w041700⟩ := w493687
  have heR : ∀ i, e i ∈ X.R 2 0 := fun i => w477261 ▸ Submodule.subset_span ⟨i, rfl⟩
  have w703266 : ∀ i, e i ∈ w717762 X b.1 M P := fun i => (key _ (heR i)).mpr (w041700.apply i).le
  have hAint : ∀ q ∈ w717762 X b.1 M P, ∃ a : Fin r → Ω, (∀ i, b.1 (a i) ≤ 1) ∧ q = ∑ i, a i • e i := by
    intro q w004919
    have w255358 : q ∈ X.R 2 0 := w004919.1
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (w477261 ▸ w255358)
    refine ⟨a, fun i => ?_, rfl⟩
    have h1 := (key _ w255358).mp w004919
    rw [w041700 a] at h1
    exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans h1
  have hG : w430315 b.1 (v386819 b.1 (w717762 X b.1 M P)) e :=
    T.gauge Ω F b.1 _ r e w041700.v548843 w703266 hAint
  refine ⟨⟨r, e, w477261, hG⟩, fun q hq => ?_⟩
  have heq : v386819 b.1 (w717762 X b.1 M P) q = ν q := by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (w477261 ▸ hq)
    rw [hG a, w041700 a]
  rw [heq]
  exact (key q hq).symm

end w439130.w893729.Loc
