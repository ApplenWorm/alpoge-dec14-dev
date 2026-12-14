module
public import P.M87392
public import P.M60463
public import P.M05742

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w658928

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

private theorem w299792 (S : w357961.w560388.w911996 D) (n : ℕ) {a a' : ℕ → ℝ → ℝ≥0}
    (h : ∀ j, ∀ μ ∈ w357961.w560388.v383305 p, a j μ = a' j μ) (E : w131897 → ZMod (p ^ n)) :
    w883580.w255659 S n a E = w883580.w255659 S n a' E := by
  unfold w883580.w255659
  refine w660159 fun j _ => ?_
  congr 1
  funext μ
  by_cases hμ : μ ∈ w357961.w560388.v383305 p
  · simp [w883580.v036057, Set.indicator_of_mem hμ, h j μ hμ, h (j + 1) μ hμ]
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

private theorem w332079 (S : w357961.w560388.w911996 D) (n : ℕ) {σ : Type} [Fintype σ] {a a' : σ → ℕ → ℝ → ℝ≥0}
    (h : ∀ α j, ∀ μ ∈ w357961.w560388.v383305 p, a α j μ = a' α j μ) (E : w131897 → σ → ZMod (p ^ n)) :
    w883580.Cone.v896483 S n a E = w883580.Cone.v896483 S n a' E := by
  unfold w883580.Cone.v896483
  exact w660159 fun α _ => w299792 S n (h α) _

private theorem w642640 (S : w357961.w560388.w911996 D) (n : ℕ) {r : ℕ} {a a' : w228079 r}
    (h : ∀ i j, ∀ μ ∈ w357961.w560388.v383305 p, a i j μ = a' i j μ) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) (v : v617641) :
    w497057 S n a Z v = w497057 S n a' Z v := by
  cases v with
  | none => exact w332079 S n (fun i => h (Fin.rev i)) Z
  | some t => exact w332079 S n h _

private theorem w051699 (ϖ : ℝ≥0) (v : Fin 3) : ϖ * w364621 (v253188 v) = 5 * ϖ * (v599770 v).toNNReal := by
  apply NNReal.eq
  fin_cases v <;> simp [w364621, v253188, v599770, A] <;> norm_num <;> ring

theorem w356171 (w : w883580.w178017) (sc : w816080) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {κ m : ℕ}
    (w780938 : m < (P : ℕ)) {ϖ : ℝ≥0} (hϖ : 1 ≤ ϖ) {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥)
    (w277591 : 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ))) (E : w536022 κ m → w131897 → ZMod ((P : ℕ) ^ sc.n))
    (hE : w369767 fun o α => E α o) :
    dist ((w.core P).v133105 (ϖ⁻¹ • v812354 (P : ℕ) (w747023 P) (fun x => (ϖ * w364621 (v253188 (w812163 P x))) •
        w381257 Finset.univ fun k : Fin κ =>
          w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) •
            w883580.Cone.w398937 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
            (fun o i => E (k, i) o) (v253188 (w812163 P x))) (v617641.v500975 P (some 0))))
      ((w.core P).v133105 (((5 * m : ℕ) : ℝ≥0) • w381257 Finset.univ fun k : Fin κ =>
        w883580.Cone.v896483 (w.sys P h7) sc.n
          (fun _ : Fin (m + 1) => w883580.Cone.w398937 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
          (fun o i => E (k, i) o))) ≤
      Real.sqrt (κ * ((m + 1) * m ^ 2 * sc.n * Real.log P)) / ϖ := by
  have w743437 : w357961.w560388.v383305 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.w012600.1 P
  have w845218 : ϖ ≠ 0 := (lt_of_lt_of_le one_pos hϖ).ne'
  set γ : ℝ → ℝ≥0 := 𝒥.indicator fun _ => (1 : ℝ≥0) with w228540
  set J' : Set ℝ := 𝒥 ∩ w357961.w560388.v383305 (P : ℕ) with hJ'
  set γ' : ℝ → ℝ≥0 := J'.indicator fun _ => (1 : ℝ≥0) with w254170
  have hγ : ∀ μ ∈ w357961.w560388.v383305 (P : ℕ), γ μ = γ' μ := by
    intro μ hμ
    by_cases h : μ ∈ 𝒥
    · rw [w228540, w254170, Set.indicator_of_mem h, Set.indicator_of_mem (show μ ∈ J' from ⟨h, hμ⟩)]
    · rw [w228540, w254170, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show μ ∉ J' from fun h' => h h'.1)]
  have w465220 : ∀ j, ∀ μ ∈ w357961.w560388.v383305 (P : ℕ),
      w883580.Cone.w398937 sc.n γ j μ = w883580.Cone.w398937 sc.n γ' j μ := by
    intro j μ hμ
    unfold w883580.Cone.w398937
    split_ifs
    · exact hγ μ hμ
    · rfl
  have w972371 : MeasurableSet J' := w117811.inter (w743437 ▸ measurableSet_Ioo)
  have hmeas : Measurable γ' := measurable_const.indicator w972371
  have w700477 : ∃ B : ℝ≥0, ∀ μ, γ' μ ≤ B := ⟨1, fun μ => by
    rw [w254170]; unfold Set.indicator; split_ifs <;> simp⟩
  have hst : w883580.w849085 sc.n (w883580.Cone.w398937 sc.n γ') := w883580.Cone.w447364 hmeas w700477 le_rfl
  have hUT : w192414 sc.n (v993865 m sc.n γ') := fun i => by
    unfold v993865
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := hst
    refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨((m - (i : ℕ) : ℕ) : ℝ≥0) * B, fun j μ => ?_⟩,
      fun j μ => ?_, fun j hj => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
    · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]
  set Z : w131897 → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n) := fun ω k i => E (k, i) ω with w508491
  have w512847 : w369767 Z := w357961.w080701.w063112.w523873 hE (Equiv.curry _ _ _)
  have w806963 : ∀ k, w369767 fun ω => Z ω k := w369767.v122109 (E := fun k ω => Z ω k) w512847
  have w337794 : J' ⊆ Set.Ici (2 * (((5 : ℝ≥0) * ϖ : ℝ≥0) : ℝ)) ∩ w357961.w560388.v383305 (P : ℕ) := by
    intro μ hμ
    refine ⟨?_, hμ.2⟩
    have := w277591 hμ.1
    simp only [Set.mem_Ici] at this ⊢
    push_cast
    linarith
  have key := w192633 (w.sys P h7) w.w012600 sc.w098468 h7 w780938 w512847 w972371 w337794
  have hL : (fun x => (ϖ * w364621 (v253188 (w812163 P x))) • w381257 Finset.univ fun k : Fin κ =>
      w497057 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • w883580.Cone.w398937 sc.n γ)
        (fun o i => E (k, i) o) (v253188 (w812163 P x))) =
      fun x => w381257 Finset.univ fun k : Fin κ =>
        w497057 (w.sys P h7) sc.n (((5 : ℝ≥0) * ϖ * (v599770 (w812163 P x)).toNNReal) • v993865 m sc.n γ')
          (fun ω => Z ω k) (v253188 (w812163 P x)) := by
    funext x
    rw [w051699, w024786]
    refine w660159 fun k _ => ?_
    rw [w802653 (w.sys P h7) hUT _ (w806963 k)]
    congr 1
    refine w642640 (w.sys P h7) sc.n (fun i j μ hμ => ?_) _ _
    simp only [v993865, Pi.smul_apply]
    rw [w465220 j μ hμ]
  have w775405 : (w381257 Finset.univ fun k : Fin κ => w883580.Cone.v896483 (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => w883580.Cone.w398937 sc.n γ) (fun o i => E (k, i) o)) =
      w381257 Finset.univ fun k : Fin κ => w883580.Cone.v896483 (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => w883580.Cone.w398937 sc.n γ') fun ω => Z ω k :=
    w660159 fun k _ => w332079 (w.sys P h7) sc.n (fun _ j μ hμ => w465220 j μ hμ) _
  have w907243 : (w381257 Finset.univ fun k : Fin κ => w883580.Cone.v896483 (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • w883580.Cone.w398937 sc.n γ') fun ω => Z ω k) =
      ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • w381257 Finset.univ fun k : Fin κ => w883580.Cone.v896483 (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => w883580.Cone.w398937 sc.n γ') fun ω => Z ω k := by
    rw [w024786]
    exact w660159 fun k _ => w883580.Cone.w273869 (w.sys P h7) (fun _ => hst) _ (w806963 k)
  have hc : ((5 * m : ℕ) : ℝ≥0) = ϖ⁻¹ * ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) := by
    field_simp
    push_cast
    ring
  rw [hL, w775405, hc, ← smul_smul, ← w907243, (w.core P).w188693.dist_eq, w903466.v039638,
    div_eq_inv_mul, NNReal.coe_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end w920300.Filter.w658928
