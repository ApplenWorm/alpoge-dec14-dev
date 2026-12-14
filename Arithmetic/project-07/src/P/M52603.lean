module
public import P.M43764

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial IntermediateField

namespace w029952

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem w431974 (w459568 : w030724 k K) {s₁ s₂ : K}
    (hli : LinearIndependent k ![s₁, s₂]) : Transcendental k (s₂ / s₁) := by
  intro halg
  obtain ⟨c, hc⟩ := w459568.2 _ halg
  have hs₁ : s₁ ≠ 0 := hli.ne_zero 0
  have h := (LinearIndependent.pair_iff.mp hli) c (-1) (by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hs₁, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h.2)

theorem w127794 (hsmooth : w394520) (w477261 : w389901) (w459568 : w030724 k K)
    (hg : 2 ≤ w236986 k K) : ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ v024771 k t s ∧ v024771 k t (t * s) := by
  obtain ⟨t₀, ht₀, -⟩ := w459568.1
  obtain ⟨𝓑, w136988, w667559⟩ := hsmooth k K w459568 t₀ ht₀
  obtain ⟨hli, -, -, hcard, w784841⟩ := w477261 k K 𝓑
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by rw [← hcard w667559]; omega)
  have w286148 : LinearIndependent k ![𝓑.s a, 𝓑.s b] := by
    have := hli.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have hs₁ : 𝓑.s a ≠ 0 := w286148.ne_zero 0
  set t := 𝓑.s b / 𝓑.s a with ht
  have w592256 : Transcendental k t := w431974 w459568 w286148
  obtain ⟨𝓒, w816076, w069015⟩ := hsmooth k K w459568 t w592256
  obtain ⟨-, -, -, -, hbij⟩ := w477261 k K 𝓒
  obtain ⟨s, hs⟩ := hbij.2 (𝓑.s a • KaehlerDifferential.D k K t₀)
  simp only [w816076] at hs
  refine ⟨t, s, w592256, ?_, ?_, ?_⟩
  · rintro rfl
    refine hs₁ (w784841.1 ?_)
    simp only [w136988, ← hs, zero_smul]
  · unfold v024771; rw [hs, ← w136988]; exact w667559 a
  · unfold v024771
    rw [mul_smul, hs, smul_smul, ht, div_mul_cancel₀ _ hs₁, ← w136988]
    exact w667559 b

end w029952

open w029952 in
theorem w210538 : w029952 := by
  intro hsmooth w477261 n w679684 k K _ _ _ _ w459568 hg
  obtain ⟨t, s, w592256, hs, hreg, w537471⟩ := w127794 hsmooth w477261 w459568 hg
  obtain ⟨𝓑, w136988, w667559⟩ := hsmooth k K w459568 t w592256
  obtain ⟨hli, -, -, hcard, -⟩ := w477261 k K 𝓑
  let e : Fin (w236986 k K) ≃ 𝓑.v185394 := (Fintype.equivFinOfCardEq (hcard w667559).symm).symm
  obtain ⟨_, G, -, w121828, w795580, -⟩ := w679684 k K w459568 t s w592256 hs hreg w537471 (𝓑.s ∘ e)
    (hli.comp e e.injective) (fun a => w136988 ▸ w667559 (e a))
  exact ⟨G, t, _, w121828, w795580⟩

end w387988.w897473
