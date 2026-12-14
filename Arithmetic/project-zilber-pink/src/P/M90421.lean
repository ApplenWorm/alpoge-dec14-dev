module
public import P.M92599
public import P.M70893
public import P.M49789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w080701.w063112

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem w154760 {Z : w131897 → Γ} {E : w131897 → Δ} (w512847 : w369767 Z) (hE : w369767 E) (h : w704569 E Z) :
    ∃ (m : ℕ) (Y : w131897 → Fin m), Indep E Y ∧ w704569 (v908891 E Y) Z ∧ w704569 Z (v908891 E Y) := by
  classical
  have hs : Function.Surjective Z := w369767.surjective w512847
  set f : Γ → Δ := fun a => E (Function.surjInv hs a) with hf
  have w754727 : ∀ ω, E ω = f (Z ω) := fun ω => h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary w131897)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary w131897)⟩
  have w423081 : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : v780494 (fun ω => E ω = d) = 1 / Fintype.card Δ := hE.2 d
    have w990265 : (fun ω => E ω = d) = fun ω => f (Z ω) = d := funext fun ω => by rw [w754727 ω]
    rw [w990265, w134808 w512847 (fun a => f a = d), w932335.v780494] at h1
    rw [Fintype.card_subtype]
    have w542817 : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hΓ
    have w939362 : (0 : ℝ) < Fintype.card Δ := by exact_mod_cast hΔ
    rw [div_eq_div_iff w542817.ne' w939362.ne', one_mul] at h1
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left hΔ.ne' (w423081 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : Γ ≃ Δ × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd Δ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  refine ⟨m, fun ω => (Φ (Z ω)).2, ?_, ?_, ?_⟩
  · have hp : v908891 E (fun ω => (Φ (Z ω)).2) = fun ω => Φ (Z ω) := by
      funext ω
      exact Prod.ext (by rw [hΦ]; exact w754727 ω) rfl
    have hu : w369767 (v908891 E fun ω => (Φ (Z ω)).2) := by
      rw [hp]
      exact w063112.w523873 w512847 Φ
    exact (w250976.1 hu).2.2
  · intro ω ω' hω
    have : E ω = E ω' := h _ _ hω
    simp only [v908891, Prod.mk.injEq]
    exact ⟨this, by rw [hω]⟩
  · intro ω ω' hω
    simp only [v908891, Prod.mk.injEq] at hω
    apply Φ.injective
    refine Prod.ext ?_ hω.2
    rw [hΦ, hΦ, ← w754727, ← w754727]
    exact hω.1

end w883580.Cone
