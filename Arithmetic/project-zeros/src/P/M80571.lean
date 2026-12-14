module

public import P.M22798
public import P.M74610
public import P.M68041
public import P.M48304

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w665938
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032
open w883580.Field.v690086.w993584.w323032.w426546 w357961.w080701.w063112

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w879550 {w : v690086.w178017 L} {sc : w816080} {g : w566519} {c : ℕ} (w080981 : w.w451918 c sc g) (hc₂ : 2 ≤ c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)] {X : ∀ z, w131897 → w778835 w.D (q z)}
    (hX : w369767 fun o z => X z o) {x y : ι} (hxy : x ≠ y)
    (w240261 : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z) :
    ∀ P ∈ sc.ω.S, ∃ E : (w130799 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.τ / 4) E (fun γ => w.w623945 1 (w097735 X x y γ)) := by
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans w080981.1.2.2.2.1
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.w694196 P hP).2
  have w776178 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ w510497 q x y i := by
    rintro (γ | ⟨⟩)
    · exact w240261 γ.1
    · exact w240261 y
  have hU := w229159 hX hxy
  intro P hP
  have hPs : P ∈ w.w467740 := w080981.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  set B : ℝ := g.β * sc.T with w332491
  have hB : 100 ≤ B := by nlinarith
  set M : ℕ := ⌊B ^ 2⌋₊ with w357003
  have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
  have w931902 : (0 : ℝ) < M := by nlinarith
  have w304493 : 0 < M := by exact_mod_cast w931902
  have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have w773064 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
  obtain ⟨E, hE⟩ := w.w715382 hPs sc.n (q := w510497 q x y) ((P : ℕ) ^ sc.n * M)
    (Nat.le_mul_of_pos_right _ w304493)
    (fun i => by
      have h₁ := w776178 i
      have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _)
          (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) w931902.le (pow_nonneg hY _)
      exact_mod_cast h₂.trans h₁)
    (w097735 X x y) hU
  refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
  have hτ : g.β⁻¹ ≤ sc.τ := w080981.1.1.2
  push_cast
  rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ w773064.ne',
    div_le_div_iff₀ w931902 (by norm_num)]
  have w814361 : 0 < g.β := by linarith
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have hc := (v602443.w451471 w.w949725 1).card_le
    have w005232 : w.w809109 ≤ sc.T := by
      have w754179 := w080981.2.2.2
      have hc1 := (v602443.w451471 w.w949725 1).one_le
      nlinarith [le_self_pow₀ hc1 (show (10 : ℕ) ≠ 0 by norm_num)]
    linarith
  have w036682 : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
    have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
      rw [w332491]; field_simp
    rw [this]
    nlinarith
  calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := w036682
    _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr w814361])

def w780768 (w : v690086.w178017 L) (sc : w816080) (g : w566519) (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 w.D (q z)) (x y : ι) (hxy : x ≠ y) (a : ι → w354910 L)
    (τ : L ≃ₐ[ℚ] L) (w056814 : ℝ) (w080981 : w.w451918 c sc g) (hc₂ : 2 ≤ c)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card ι ≤ sc.T) (w408410 : ∀ z, w354910.w662836 g sc.n (a z))
    (w106705 : g.β ≤ w056814) (w568160 : w056814 ≤ g.β * sc.T ^ 2)
    (hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ)
    (w328243 : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ w056814 * ((a x τ k μ : ℝ) - a y τ k μ) ∧ w056814 * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (hX : w369767 fun o z => X z o)
    (w882551 : (Fintype.card (w378841 w q x y) : ℝ) ≤ Real.exp sc.T)
    (w595072 : (Fintype.card (w778835 w.D (q y)) : ℝ) ≤ Real.exp sc.T)
    (w240261 : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z ∧ (Fintype.card w.D : ℝ) * Real.log (q z) ≤ sc.T)
    (hN : (q y : ℝ) * sc.T ^ c ≤ q x) :
    w646399 w sc g c (w130799 x y) Unit (w378841 w q x y) (w778835 w.D (q y)) (q x) (w510497 q x y) where
  j := ()
  τ := τ
  card := by rw [Fintype.card_congr (w585325 x y hxy)]; exact hcard
  a := fun i => a (w585325 x y hxy i.1) i.2
  w321324 := fun i => (w408410 _ i.2).1
  w877958 := fun i => (w408410 _ i.2).2.1
  le_one := fun i => (w408410 _ i.2).2.2
  w056814 := w056814
  w163821 := w106705
  w288613 := w568160
  int := hint
  w938749 := w328243
  eq := heq
  X := X x
  T₀ := fun o γ => X γ.1 o
  T₁ := X y
  w630560 := w882551
  w590745 := w595072
  w405995 := w263571 hX hxy
  U := w097735 X x y
  w154405 := fun i => w991810 (w229159 hX hxy) i
  w459856 := fun γ _ _ h => congrFun h γ
  w380393 := fun _ _ _ h => h
  w725041 := by
    rintro (γ | ⟨⟩)
    · exact w240261 γ.1
    · exact w240261 y
  w290250 := w879550 w080981 hc₂ hX hxy fun z => (w240261 z).1
  w868008 := ⟨hN, (w240261 x).2⟩

theorem w660154 {d w809109 T β τ Q Υ w732326 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hτ : β⁻¹ ≤ τ) (hd : d ≤ T)
    (w579870 : 0 ≤ d) (w916902 : w809109 ≤ T) (w336675 : 1 ≤ w809109) (hQ : 1 ≤ Q) (w109975 : w732326 ≤ w809109 ^ 3 * T ^ 62 * Q + 1)
    (w053036 : (β * T) ^ 80 ≤ Υ ^ 2) : d * w732326 / (Q * Υ ^ 2) ≤ τ / 4 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w814361 : 0 < β := by linarith
  have w960783 : 0 < Υ ^ 2 := lt_of_lt_of_le (by positivity) w053036
  rw [div_le_iff₀ (by positivity)]
  have hc3 : w809109 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) w916902 3
  have w081660 : 1 ≤ T ^ 65 * Q := by nlinarith [one_le_pow₀ (n := 65) w857782]
  have hB1 : w809109 ^ 3 * T ^ 62 * Q + 1 ≤ 2 * T ^ 65 * Q := by
    have : w809109 ^ 3 * T ^ 62 * Q ≤ T ^ 3 * T ^ 62 * Q := by gcongr
    nlinarith
  have h1 : d * w732326 ≤ 2 * T ^ 66 * Q := by
    calc d * w732326 ≤ d * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_left (w109975.trans hB1) w579870
      _ ≤ T * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 2 * T ^ 66 * Q := by ring
  have w428469 : 8 ≤ T ^ 14 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ w857782 (by norm_num)))
  have w275270 : β ≤ β ^ 80 := le_self_pow₀ hβ (by norm_num)
  have h2 : 2 * T ^ 66 * Q * (4 * β) ≤ Q * (β * T) ^ 80 := by
    have e : (β * T) ^ 80 = β ^ 80 * (T ^ 14 * T ^ 66) := by ring
    rw [e]
    have w024814 : 0 ≤ T ^ 66 := by positivity
    have : 8 * β * T ^ 66 ≤ β ^ 80 * (T ^ 14 * T ^ 66) := by
      have := mul_le_mul w275270 (mul_le_mul_of_nonneg_right w428469 w024814) (by positivity) (by positivity)
      linarith
    nlinarith
  calc d * w732326 ≤ 2 * T ^ 66 * Q := h1
    _ = β⁻¹ / 4 * (2 * T ^ 66 * Q * (4 * β)) := by field_simp
    _ ≤ β⁻¹ / 4 * (Q * (β * T) ^ 80) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ τ / 4 * (Q * Υ ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left w053036 (by linarith)) (by positivity) (by
          have := inv_pos.mpr w814361; linarith)

theorem w456333 {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (a : ι → w354910 L) (hxy : x ≠ y)
    (τ : L ≃ₐ[ℚ] L) (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (p : Option (w130799 x y ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    a (w585325 x y hxy (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).1)
        (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).2 =
      (if w585325 x y hxy p.1 = x then a y else if w585325 x y hxy p.1 = y then a x else a (w585325 x y hxy p.1))
        p.2 := by
  obtain ⟨β, τ'⟩ := p
  have n0 : w585325 x y hxy none = x := rfl
  have ny : w585325 x y hxy (some (.inr ())) = y := rfl
  rcases β with _ | z | ⟨⟩
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny]
    · simp [Equiv.swap_apply_def, n0, hτ, heq τ' hτ]
  · have nz : w585325 x y hxy (some (.inl z)) = z.1 := rfl
    simp [Equiv.swap_apply_def, nz, z.2.1, z.2.2]
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny, hxy.symm]
    · simp [Equiv.swap_apply_def, ny, hτ, hxy.symm, (heq τ' hτ).symm]

end w920300.w665938

end
