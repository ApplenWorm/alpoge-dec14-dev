import P.M84509

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w270277
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {ι : Type} [Fintype ι] {W : ι → X → ℂ}

theorem w036550 {k : ℕ} (hW : ∀ i, U.w418478 (W i)) (A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ) (j : Fin k) :
    U.w418478 fun x => A (fun i => W i x) j := by
  classical
  refine w087933 (w573108 (s := Finset.univ) fun i _ =>
    w234660 (hW i) (w268897 (A (Pi.single i 1) j))) fun x _ => ?_
  have h : (fun i => W i x) = ∑ i, W i x • (Pi.single i 1 : ι → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem w340495 (sh : w742713) (al : v864631) (hU : U.w712291) (hW : ∀ i, U.w418478 (W i)) {a : ι}
    {b : Fin n → ι} (hi : U.Indep (W ∘ b) (W a)) : ∃ (A : (ι → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ) (C : ℝ),
      U.Indep (fun (j : Fin n) x => A (fun i => W i x) j.succ) (fun x => A (fun i => W i x) 0) ∧
        ∀ x ∈ U.Ω, ‖fun i => W i x‖ ≤ C * ‖A fun i => W i x‖ := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨k, A, C, hA, hC, hk⟩ := w463149 (Z := v439092 U W) ⟨_, x₀, hx₀, 0, rfl⟩
    (w140857 sh hU fun i => (hW i).1)
  have h₁ : n + 1 ≤ k := hk (n + 1) (Fin.cons a b)
    ((w843128 W (LinearMap.funLeft ℂ ℂ (Fin.cons a b : Fin (n + 1) → ι))).2 hi)
  have h₂ : ¬ n + 2 ≤ k := fun hle => by
    have hA' : w702359 (v439092 U W) (LinearMap.funLeft ℂ ℂ (Fin.castLE hle) ∘ₗ A) :=
      hA.comp (Fin.castLE_injective hle)
    exact (al n X U _ hU (w036550 hW _ 0)).1 _ (fun j => w036550 hW _ j.succ)
      ((w843128 W _).1 hA')
  obtain rfl : k = n + 1 := by omega
  exact ⟨A, C, (w843128 W A).1 hA, fun x hx => w360699 hC hx⟩

private theorem w733136 {y : Fin (n + 1) → ℂ} {t : Fin n → ℂ} (h : y 0 ≠ 0)
    (ht : ∀ j, t j = y j.succ / y 0) : ‖y 0‖ ^ 2 * (1 + w142498 t) = w142498 y := by
  have h₀ : ‖y 0‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp only [w142498, Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum, ht, norm_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

private theorem w243402 {κ : Type} [Fintype κ] {v : ι → ℂ} {w : κ → ℂ} {C : ℝ} (h : ‖v‖ ≤ C * ‖w‖) :
    w142498 v ≤ Fintype.card ι * C ^ 2 * w142498 w :=
  calc w142498 v ≤ Fintype.card ι * ‖v‖ ^ 2 := w975710 v
    _ ≤ Fintype.card ι * (C * ‖w‖) ^ 2 := by gcongr
    _ = Fintype.card ι * C ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ Fintype.card ι * C ^ 2 * w142498 w := by gcongr; exact w970712 w

end w270277

theorem w498898 : w743865 := by
  intro sh _ al re n X _ U ι _ W a b hU hW hi
  obtain ⟨A, C, hA, hC⟩ := w270277.w340495 sh al hU hW hi
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨V, J, hV, h⟩ := (re n X U (fun _ => 1) hU (w268897 1) ⟨x₀, hx₀, one_ne_zero⟩).2 _ _
    (fun j => w270277.w036550 hW A j.succ) (w270277.w036550 hW A 0) hA
  refine ⟨V, J, _, Fintype.card ι * C ^ 2 + Fintype.card (Fin (n + 1)) * ‖A.toContinuousLinearMap‖ ^ 2, hV,
    w270277.w036550 hW A 0, fun x hx => ?_⟩
  obtain ⟨-, h₀, hp⟩ := h x hx
  rw [w270277.w733136 h₀ hp]
  have h₁ := w270277.w243402 (hC x (w376503 hV hx))
  have h₂ := w270277.w243402 (A.toContinuousLinearMap.le_opNorm fun i => W i x)
  refine ⟨h₀, h₁.trans ?_, h₂.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (w584610 _)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (w584610 _)

end w439130.w705092.v776857
