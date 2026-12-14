import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w417437.w043171
open Submodule Set Filter Pointwise

theorem w473136 {m : ℕ} (h : 1 < m) : ∃ᶠ p in atTop ⊓ principal {p : ℕ | p.Prime}, p % m = 1 :=
  frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one (k := m) (by omega)).mono fun _ a =>
    ⟨a.1, Eq.trans a.2 (Nat.mod_eq_of_lt h)⟩)

variable {Ω R L : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] {n r : ℕ}

theorem v675756 [IsAlgClosed Ω] (a : R) (h : IsAlgebraic Ω a) : a ∈ (⊥ : IntermediateField Ω R) :=
  IntermediateField.mem_bot.2 (minpoly.mem_range_of_degree_eq_one Ω a
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible h.isIntegral)))

theorem w077518 [Algebra R L] [IsScalarTower Ω R L] {M : Submodule Ω L} (h : M.FG) : (span R (M : Set L)).FG := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨s, (span_span_of_tower Ω R _).symm⟩

theorem v072991 {V : Submodule Ω R} (h : V.FG) : ∃ (r : ℕ) (ψ : Fin r → R), LinearIndependent Ω ψ ∧ span Ω (range ψ) = V := by
  have : Module.Finite Ω V := Module.Finite.iff_fg.2 h
  let b := Module.finBasis Ω V
  refine ⟨_, V.subtype ∘ b, b.linearIndependent.map' _ V.ker_subtype, ?_⟩
  rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, range_subtype]

theorem v891008 (f : Fin n → Fin r → L) (c : Fin r → Ω) :
    ∏ i, ∑ j, c j • f i j = ∑ J : Fin n → Fin r, (∏ i, c (J i)) • ∏ i, f i (J i) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]

variable (ψ : Fin r → R) (ι : Fin n → R →ₐ[Ω] L)

theorem v492965 {g : L} (h : g ∈ ∏ i, (span Ω (range ψ)).map (ι i).toLinearMap) :
    ∃ a : (Fin n → Fin r) → Ω, ∑ J, a J • ∏ i, ι i (ψ (J i)) = g := by
  simp only [Submodule.map_span] at h
  rw [Submodule.prod_span] at h
  refine (mem_span_range_iff_exists_fun Ω).1 (span_mono (fun x hx => ?_) h)
  obtain ⟨f, hf, rfl⟩ := (Set.mem_fintype_prod _ _).1 hx
  have : ∀ i, ∃ j, ι i (ψ j) = f i := fun i => by
    obtain ⟨_, ⟨j, rfl⟩, e⟩ := hf i
    exact ⟨j, e⟩
  choose J w513829 using this
  exact ⟨J, Finset.prod_congr rfl fun i _ => w513829 i⟩

theorem v233583 (li : LinearIndependent Ω fun J : Fin n → Fin r => ∏ i, ι i (ψ (J i))) {e : R} (he : e ∈ span Ω (range ψ))
    (e0 : e ≠ 0) (M : Set L) (hM : ∀ g ∈ M, g ∈ ∏ i, (span Ω (range ψ)).map (ι i).toLinearMap) (h : ∏ i, ι i e ∈ span Ω M) :
    ∃ a : (Fin n → Fin r) → Ω, ∑ J, a J • ∏ i, ι i (ψ (J i)) ∈ M ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0 := by
  by_contra no
  have all : ∀ g ∈ span Ω M, ∃ a : (Fin n → Fin r) → Ω, ∑ J, a J • ∏ i, ι i (ψ (J i)) = g ∧ ∑ J, a J • ∏ i, ψ (J i) = 0 := by
    intro g hg
    induction hg using span_induction with
    | mem g hg =>
      obtain ⟨a, rfl⟩ := v492965 ψ ι (hM g hg)
      exact ⟨a, rfl, by_contra fun z => no ⟨a, hg, z⟩⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, a1, a2⟩ := hx
      obtain ⟨b, w747348, w583709⟩ := hy
      refine ⟨a + b, ?_, ?_⟩
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, a1, w747348]
      · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, a2, w583709, add_zero]
    | smul c x _ hx =>
      obtain ⟨a, a1, a2⟩ := hx
      refine ⟨fun J => c * a J, ?_, ?_⟩
      · simp only [mul_smul, ← Finset.smul_sum, a1]
      · simp only [mul_smul, ← Finset.smul_sum, a2, smul_zero]
  obtain ⟨a, a1, a2⟩ := all _ h
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun Ω).1 he
  have e1 : ∏ i, ι i e = ∑ J : Fin n → Fin r, (∏ i, c (J i)) • ∏ i, ι i (ψ (J i)) := by
    rw [← v891008 (fun i j => ι i (ψ j)) c, ← hc]
    simp only [map_sum, map_smul]
  have e2 : ∀ J, a J - ∏ i, c (J i) = 0 := Fintype.linearIndependent_iff.1 li _ (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [a1, e1, sub_self])
  have w694113 : a = fun J => ∏ i, c (J i) := funext fun J => sub_eq_zero.1 (e2 J)
  rw [w694113, ← v891008 (fun _ j => ψ j) c, hc] at a2
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => e0) a2

end w803620.w417437.w043171
