module
public import P.M63480
public import P.M92488
public import P.M52545
public import P.M03106
public import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w455277
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

variable (D : w656129 w c c₁ k κ w255117 w875734) {X : κ × Fin D.N → w131897 → w778835 w.D w875734}

theorem w458869 (α : κ) : D.M α ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : w255117 α ≠ 0 := NeZero.ne _
  have h2 : w875734 ≠ 0 := NeZero.ne _
  rw [D.w387922 α] at h1
  rw [D.w228705 α] at h2
  simp only [w656129.M, w656129.N₀, ne_eq, mul_eq_zero, not_or] at h1 h2 ⊢
  tauto

theorem w269399 : D.v₁ ≠ 0 := by
  intro h
  have h1 := D.w534654
  rw [h, Nat.cast_zero] at h1
  have : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.w487912]) c
  linarith

open Classical in
theorem w405355 (hX : w369767 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * ∑ i : κ × Fin D.N, D.w392112 i.1 p * Real.log (Nat.card (D.w130799 i.1)) ≤
      w228578 (D.ν X) (w851296 w.W fun o i => w625435 (w255117 i.1) (D.v' i.1) (X i o)) +
        w228578 (D.ν X) (w851296 w.W fun o i => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o)) := by
  haveI : NeZero w.m0 := ⟨w.w949725.w768198.ne'⟩
  haveI : NeZero D.v₁ := ⟨w269399 D⟩
  haveI : ∀ α, NeZero (D.M α) := fun α => ⟨(w458869 D α).1⟩
  haveI : ∀ α, NeZero (D.v' α) := fun α => ⟨(w458869 D α).2⟩
  haveI : ∀ α, NeZero (D.v₁ * D.v' α) := fun α => ⟨mul_ne_zero (w269399 D) (w458869 D α).2⟩
  have w004919 : ∀ α, w255117 α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.w387922 α]; simp only [w656129.M, w656129.N₀]; ring
  have w713750 : ∀ α, w875734 = w255117 α * D.v' α := D.w228705
  have w651203 := w834876.mp hX
  have w441061 : ∀ α (x y : w778835 w.D w875734),
      w521362 w.m0 (D.M α) (D.v₁ * D.v' α) x = w521362 w.m0 (D.M α) (D.v₁ * D.v' α) y →
      w050270 w.m0 (D.M α) D.v₁ (w255117 α) x = w050270 w.m0 (D.M α) D.v₁ (w255117 α) y ∧
        w625435 (w255117 α) (D.v' α) x = w625435 (w255117 α) (D.v' α) y := by
    intro α x y hxy
    have h := w338871 (D := w.D) (w004919 α) (w713750 α)
    have h' : Setoid.ker (fun x : w778835 w.D w875734 =>
        (w050270 w.m0 (D.M α) D.v₁ (w255117 α) x, w625435 (w255117 α) (D.v' α) x)) x y := by
      rw [← h]; exact Setoid.ker_def.mpr hxy
    exact Prod.ext_iff.mp (Setoid.ker_def.mp h')
  have htop : ∀ i : κ × Fin D.N, w369767 fun o => w625435 (w255117 i.1) (D.v' i.1) (X i o) := fun i =>
    w949131 (w790740 (w004919 i.1) (w713750 i.1) (w651203.1 i))
  have w469651 : ∀ i : κ × Fin D.N, w369767 fun o => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o) := fun i =>
    w949131 (w675494 (w004919 i.1) (w713750 i.1) (w651203.1 i))
  have hcard : ∀ α, Real.log (Nat.card (D.w130799 α)) =
      Real.log (Fintype.card (w.D → ZMod (D.v' α))) +
        Real.log (Fintype.card ((w.D → ZMod D.v₁) × w778835 w.D w.m0)) := by
    intro α
    have e : Nat.card (D.w130799 α) = Fintype.card (w.D → ZMod (D.v' α)) *
        Fintype.card ((w.D → ZMod D.v₁) × w778835 w.D w.m0) := by
      rw [Nat.card_eq_fintype_card]
      simp only [w656129.w130799, w778835, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      ring
    rw [e, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have w464261 : ∀ {Γ : κ × Fin D.N → Type} (Z : ∀ i, w131897 → Γ i), w380137 Z → (∀ i, Loc (Z i)) →
      (∀ i, w704569 (D.w170613 X i) (Z i)) → ∀ (t : κ × Fin D.N → ℝ) (p : v921748 L),
      ∑ i, t i * Real.log (Nat.card (D.w130799 i.1)) ≤
        (w.v485645 p).b (w851296 w.W fun o i => w625435 (w255117 i.1) (D.v' i.1) (X i o))
            ((w.v485645 p).v885041 (w392675 w.W Z fun i => (t i).toNNReal)) +
          (w.v485645 p).b (w851296 w.W fun o i => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o))
            ((w.v485645 p).v885041 (w392675 w.W Z fun i => (t i).toNNReal)) := by
    intro Γ Z w512847 hL hR t p
    have hT := w456370.w739750 w.tov166225 Z (fun i => (t i).toNNReal) w512847 hL
      (A := fun i o => w625435 (w255117 i.1) (D.v' i.1) (X i o)) htop
      (fun i o o' h => (w441061 i.1 _ _ (hR i o o' h)).2) p
    have hC := w456370.w739750 w.tov166225 Z (fun i => (t i).toNNReal) w512847 hL
      (A := fun i o => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o)) w469651
      (fun i o o' h => (w441061 i.1 _ _ (hR i o o' h)).1) p
    refine le_trans ?_ (add_le_add hT hC)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcard i.1, ← mul_add]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
        (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)))
  have w286148 : ∀ p ∈ D.Ps ∪ D.P₂, ∑ i : κ × Fin D.N, D.w392112 i.1 p * Real.log (Nat.card (D.w130799 i.1)) ≤
      (w.v485645 p).b (w851296 w.W fun o i => w625435 (w255117 i.1) (D.v' i.1) (X i o)) ((w.v485645 p).v885041 (D.w637167 X p)) +
        (w.v485645 p).b (w851296 w.W fun o i => w050270 w.m0 (D.M i.1) D.v₁ (w255117 i.1) (X i o))
          ((w.v485645 p).v885041 (D.w637167 X p)) := by
    intro p hp
    by_cases hPs : p ∈ D.Ps
    · have w512847 : w380137 (D.w586213 X p) := w883580.w380137.w318014 w651203.2 fun i o o' h => by
        simp only [w656129.w586213, w656129.w027634, w656129.w170613, w178017.w623945, h]
      have hR : ∀ i, w704569 (D.w170613 X i) (D.w586213 X p i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.w637167 X p = w392675 w.W (D.w586213 X p) fun i => (D.w392112 i.1 p).toNNReal := by
        simp only [w656129.w637167, w656129.w392112, hPs, if_true]
      rw [ht]
      exact w464261 _ w512847 w512847.1 hR _ p
    · have hP₂ : p ∈ D.P₂ := by
        rcases Finset.mem_union.mp hp with h | h
        · exact absurd h hPs
        · exact h
      have w512847 : w380137 (D.w488433 X) := w883580.w380137.w318014 w651203.2 fun i o o' h => by
        simp only [w656129.w488433, w656129.w027634, w656129.w170613, w178017.w623945, h]
      have hR : ∀ i, w704569 (D.w170613 X i) (D.w488433 X i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.w637167 X p = w392675 w.W (D.w488433 X) fun i => (D.w392112 i.1 p).toNNReal := by
        have e : (fun i : κ × Fin D.N => (D.w392112 i.1 p).toNNReal) =
            D.a₂.toNNReal • (1 : κ × Fin D.N → ℝ≥0) := by
          funext i
          simp [w656129.w392112, hPs, hP₂]
        rw [e, w883580.w568908, w883580.w231015 w.W w512847 w512847.1]
        simp only [w656129.w637167, hPs, if_false, w656129.w335949]
      rw [ht]
      exact w464261 _ w512847 w512847.1 hR _ p
  have hwt : ∀ p : v921748 L, 0 ≤ w.w866283 p := fun p => by
    unfold Ext.w866283
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hb : ∀ y, w228578 (D.ν X) y =
      ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * (w.v485645 p).b y ((w.v485645 p).v885041 (D.w637167 X p)) := by
    intro y
    unfold w228578
    rw [w656129.ν, w137198]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [w768452 _ hp]
  rw [hb, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (w286148 p hp) (hwt p)

end w883580.Field.v690086.w455277
