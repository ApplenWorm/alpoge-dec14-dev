module
public import P.M90933
import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

theorem w067887 {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {x : ι → F} {m m' : ℕ} (hx : w991101 T ρ x)
    (hρ : ∀ i ∉ T, v992012 m (ρ i)) (hex : w536890 m' fun t : T => x t) :
    ∃ s ∈ T, ∃ ρ' : ι → MvPolynomial ι ℤ, w991101 (T.erase s) ρ' x ∧
      (∀ i ∉ T.erase s, v992012 (w502727 m m') (ρ' i)) ∧ ∀ i ∉ T, ρ' i = ρ i := by
  obtain ⟨H, hH, w954584, w708344⟩ := hex
  have hsize : m' * (m' + 1) ≤ (m' + 1) ^ (m' + 1) := by
    rcases Nat.eq_zero_or_pos m' with rfl | hm
    · simp
    · calc m' * (m' + 1) ≤ (m' + 1) ^ 2 := by nlinarith
        _ ≤ (m' + 1) ^ (m' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨H', s, w605535, h0, h1⟩ := w954584.w180678 hH w708344 hsize
  set P : MvPolynomial ι ℤ := rename Subtype.val H' with hP
  have hPx : aeval x P = 0 := by rw [hP, aeval_rename]; exact h0
  have hPs : aeval x (pderiv (s : ι) P) ≠ 0 := by
    rw [hP, pderiv_rename Subtype.val_injective, aeval_rename]; exact h1
  have hPl : ∀ l ∉ T, pderiv l P = 0 := by
    intro l hl
    refine pderiv_eq_zero_of_notMem_vars fun w573381 => hl ?_
    obtain ⟨t, -, rfl⟩ := mem_vars_rename Subtype.val H' w573381
    exact t.2
  have hPb : v992012 ((m' + 1) ^ (m' + 1)) P := w605535.rename Subtype.val
  have w941848 : (s : ι) ∉ T.erase s := Finset.notMem_erase _ _
  have w837840 : ∀ i ∉ T, Function.update ρ s P i = ρ i := fun i hi =>
    Function.update_of_ne (fun (h : i = s) => hi (h ▸ s.2)) _ _
  have hnotMem : ∀ i ∉ T.erase s, i ≠ (s : ι) → i ∉ T := fun i hi his hT =>
    hi (Finset.mem_erase.mpr ⟨his, hT⟩)
  refine ⟨s, s.2, Function.update ρ s P, ⟨fun i hi => ?_, fun v w573381 w441061 => ?_⟩, fun i hi => ?_,
    w837840⟩
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact hPx
    · rw [w837840 i (hnotMem i hi his)]; exact hx.1 i (hnotMem i hi his)
  · have hs0 : v s = 0 := by
      have h := w441061 s w941848
      rw [Function.update_self, Finset.sum_eq_single (s : ι)] at h
      · exact (mul_eq_zero.mp h).resolve_right hPs
      · intro l _ hl
        by_cases w180663 : l ∈ T
        · rw [w573381 l (Finset.mem_erase.mpr ⟨hl, w180663⟩), zero_mul]
        · rw [hPl l w180663, map_zero, mul_zero]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    refine hx.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hls : l = s
      · rw [hls]; exact hs0
      · exact w573381 l (Finset.mem_erase.mpr ⟨hls, hl⟩)
    · have h := w441061 i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [w837840 i hi] at h
  · by_cases his : i = s
    · rw [his, Function.update_self]; exact v992012.mono (le_max_right _ _) hPb
    · rw [w837840 i (hnotMem i hi his)]
      exact v992012.mono (le_max_left _ _) (hρ i (hnotMem i hi his))

end w618655

end w387988.w607049
