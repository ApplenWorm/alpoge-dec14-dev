module
public import P.M14122
public import P.M84438
public import P.M23067
public import P.M52599
public import P.M62551
public import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743.w904927
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.w665743

def w384660 : Prop :=
  ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {P : σ → w189047} {q : ℕ} [NeZero q]
    {D R o ε : ℝ}, w648824.w841544 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ ε →
    (∀ b j k, P (d (Sum.inr b)) j k = 0) →
    (∀ b, ∃ ζ : w551197 w sc q ((P (d (Sum.inr b))).w321324 h η), w648824.w464626 ζ) →
    v568754 w sc h η (fun a => P (d (Sum.inl a))) (fun _ => q) D R o ε →
    Nonempty (v568754 w sc h η P (fun _ => q) D R o (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T))

theorem w917963 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w962622 {P : w189047} (hP : ∀ j k, P j k = 0) (n : ℕ) (h η : ℝ) :
    w081091 n (P.w321324 h η) (P.w321324 h η) = 0 := by
  have hs : P.w321324 h η = fun _ _ => 0 := by
    funext j μ
    simp [w189047.w321324, hP]
  simp [hs, w081091]

theorem w347517 {w : w883580.w178017} {sc : w816080} {q : ℕ} [NeZero q] {P : w189047} {h η : ℝ}
    (hP : ∀ j k, P j k = 0) {ζ : w551197 w sc q (P.w321324 h η)} (hζ : w648824.w464626 ζ) (X : w131897 → ZMod q)
    (hX : w369767 X) : w225675 (ζ.Y X) ≤ 1 / Real.sqrt sc.T := by
  have h1 := hζ.w803044 X hX
  rw [w962622 hP, sub_zero] at h1
  have h2 : w225675 (ζ.Y X) ^ 2 ≤ 1 / sc.T := (le_abs_self _).trans h1
  calc w225675 (ζ.Y X) ≤ |w225675 (ζ.Y X)| := le_abs_self _
    _ ≤ Real.sqrt (1 / sc.T) := Real.abs_le_sqrt h2
    _ = 1 / Real.sqrt sc.T := by rw [one_div, Real.sqrt_inv, one_div]

theorem w020395 : w384660 := by
  intro w sc h η σ σ' σ'' _ _ _ _ _ _ d P q _ D R o ε hT hq hε hP0 hcell st
  classical
  choose ζ₂ hζ₂ using hcell
  let C : σ → Type := fun α => w551197 w sc q ((P α).w321324 h η)
  let Z : ∀ s, C (d s) := fun s =>
    match s with
    | .inl a => st.ζ a
    | .inr b => ζ₂ b
  let ζ : ∀ α, C α := Equiv.piCongrLeft C d Z
  have hζ : ∀ s, ζ (d s) = Z s := fun s => Equiv.piCongrLeft_apply_apply C d Z s
  have good : ∀ α, w648824.w464626 (ζ α) := by
    intro α
    obtain ⟨s, rfl⟩ := d.surjective α
    rw [hζ]
    cases s with
    | inl a => exact st.good a
    | inr b => exact hζ₂ b
  refine ⟨{ ζ := ζ, good := good, y := w648824.w130803 d.symm st.y, rat := w272972 _ st.rat, w305471 := ?_ }⟩
  intro X hX
  obtain ⟨w815779, w598021⟩ := (w834876 (E := fun α ω => X ω α)).1 hX
  let x : σ → w.A.M.F := fun α => (ζ α).Y (fun o => X o α)
  have hx : ∀ α, w521195 (x α) ∧ v050344 (fun o => X o α) (x α) :=
    fun α => ⟨w518011 ((ζ α).mean _ (w815779 α)), (ζ α).fix _ (w815779 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := w525773 w598021 hx
  let x0 : σ → w.A.M.F := fun α => Sum.elim (fun _ => x α) (fun _ => 0) (d.symm α)
  have w683052 : ∀ α ∈ Finset.univ, x0 α ∈ K := by
    intro α _
    simp only [x0]
    cases d.symm α with
    | inl _ => exact hxK α
    | inr _ => exact hK.zero
  have e1 : w381257 Finset.univ x0 = w381257 Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    refine hK.w159539 w683052 (fun a _ => hxK _) fun z _ => ?_
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    simp [x0, w087532]
  let X' : w131897 → Box fun _ : σ' => q := fun o => (w648824.w313860 d.symm (fun _ => q) (X o)).1
  have hX' : w369767 X' := w723595 (w648824.w770229 d.symm) X hX
  have w752278 := st.w305471 X' hX'
  have w167635 : (w889322.v361912 fun a => (st.ζ a).tow889322).Y X' = w381257 Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    show w381257 _ _ = _
    refine w660159 fun a _ => ?_
    simp only [x, hζ]
    rfl
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have w740289 : ∀ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b))) ≤ 1 / Real.sqrt sc.T := by
    intro b
    have hb := w347517 (hP0 b) (good (d (Sum.inr b))) _ (w815779 (d (Sum.inr b)))
    simp only [x0, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [dist_comm]
    exact hb
  have hsum : ∑ α, dist (x0 α) (x α) ≤ (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    have hl : ∀ a : σ', dist (x0 (d (Sum.inl a))) (x (d (Sum.inl a))) = 0 := by
      intro a
      simp [x0]
    simp only [hl, Finset.sum_const_zero, zero_add]
    calc ∑ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b)))
        ≤ ∑ _b : σ'', 1 / Real.sqrt sc.T := Finset.sum_le_sum fun b _ => w740289 b
      _ = (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) = Fintype.card σ' + Fintype.card σ'' := by
    rw [← Fintype.card_congr d, Fintype.card_sum]
    push_cast
    ring
  have h1 : ε * Real.sqrt (Fintype.card σ') ≤ ε * Real.sqrt (Fintype.card σ) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε
    rw [hcard]
    linarith [(Nat.cast_nonneg (Fintype.card σ'') : (0 : ℝ) ≤ _)]
  have h2 : (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) ≤
      (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ'') with hb | hb
    · simp [hb]
    · have hn : 1 ≤ Real.sqrt (Fintype.card σ) := by
        rw [Real.one_le_sqrt, hcard]
        have : (1 : ℝ) ≤ Fintype.card σ'' := by exact_mod_cast hb
        linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
      calc (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T)
          = (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * 1 := by ring
        _ ≤ (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
  show dist (st.y.Y X') (w381257 Finset.univ x) ≤ _
  rw [w167635] at w752278
  calc dist (st.y.Y X') (w381257 Finset.univ x)
      ≤ dist (st.y.Y X') (w381257 Finset.univ x0) + dist (w381257 Finset.univ x0) (w381257 Finset.univ x) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ') + (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
        refine add_le_add ?_ ((w917963 _ _ _).trans hsum)
        rw [e1]
        exact w752278
    _ ≤ (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T) * Real.sqrt (Fintype.card σ) := by
        rw [add_mul]
        exact add_le_add h1 h2

end w920300.w665743.w904927
