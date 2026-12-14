module

public import P.M65889
public import P.M17767

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace v746865
open w901829
variable {A : v746865} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem w332342.v182645 {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y} (h : A.w332342 ι S a 0 X y)
    (e : ι ≃ κ) (hT : v746865.v639631 e S = T) (hb : ∀ i, b (e i) = a i) : A.w332342 κ T b 0 X y := by
  have hab : (fun k => a (e.symm k)) = b := funext fun k => by rw [← hb, e.apply_symm_apply]
  have h' := h.v639631 e
  rwa [hT, hab] at h'

theorem w658451 (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.w752167 (w179921 ι κ) S ≤
      A.w752167 (w179921 (ι ⊕ μ) (κ ⊕ ν)) (v639631 (Equiv.sumSumSumComm ι κ μ ν) (w550236 S (w550236 T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  rw [w771513, w018713, w370578]
  exact le_self_add

theorem w332342.w688011 {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ} {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'} (h' : A.w332342 (κ ⊕ ν) (w550236 (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.w332342 (ι ⊕ μ) (w550236 (w771921 S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.w752167 (w179921 ι κ) S + X ≤ X'' ∧ A.w332342 ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (w550236 S (w550236 T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← w084757 (V := T)] at h'
  rw [← w765108 (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := h'.v239660 h
  refine ⟨X'', le_trans ?_ hX, ?_⟩
  · gcongr
    exact w658451 S T T'
  · rw [Sum.elim_zero_zero] at hc
    refine hc.v182645 (Equiv.sumSumSumComm ι κ μ ν).symm (w810751 rfl) ?_
    rintro ((i | i) | (i | i)) <;> rfl

variable (A) in
def v113175 (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.w332342 ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.w332342 κ T b 0 X' y'

namespace v113175
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ} {d d' : ℝ}

theorem mono (h : A.v113175 S a T b d) (hd : d' ≤ d) : A.v113175 S a T b d' := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  exact ⟨X', y', hX, by linarith, hc'⟩

theorem trans (h : A.v113175 S a T b d) (h' : A.v113175 T b V c d') : A.v113175 S a V c (d + d') := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  obtain ⟨X'', y'', hX', hy', w120835⟩ := h' X' y' hc'
  exact ⟨X'', y'', hX.trans hX', by linarith, w120835⟩

theorem v182645 (e : ι ≃ κ) (hT : v639631 e S = T) (hb : ∀ i, b (e i) = a i) : A.v113175 S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.v182645 e hT hb⟩

theorem v084743 : A.v113175 (w550236 (w550236 S T) V) (Sum.elim (Sum.elim a b) c)
    (w550236 S (w550236 T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  v182645 (Equiv.sumAssoc ι κ μ) w672240 (by rintro ((i | i) | i) <;> rfl)

theorem w722448 : A.v113175 (w550236 S (w550236 T V)) (Sum.elim a (Sum.elim b c))
    (w550236 (w550236 S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  v182645 (Equiv.sumAssoc ι κ μ).symm (w810751 w672240) (by rintro (i | i | i) <;> rfl)

theorem swap : A.v113175 (w550236 S (w550236 T V)) (Sum.elim a (Sum.elim b c))
    (w550236 T (w550236 S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  v182645 (w857302 ι κ μ) w082008 (by rintro (i | i | i) <;> rfl)

theorem left (e : ι ≃ κ) (hT : v639631 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.v113175 (w550236 S V) (Sum.elim a c) (w550236 T V) (Sum.elim b c) 0 :=
  v182645 (e.sumCongr (Equiv.refl μ)) (by rw [w835936, hT, w096767])
    (by rintro (i | i); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : v639631 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.v113175 (w550236 V S) (Sum.elim c a) (w550236 V T) (Sum.elim c b) 0 :=
  v182645 ((Equiv.refl μ).sumCongr e) (by rw [w835936, hT, w096767])
    (by rintro (i | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.v113175 S a S a' (α * w322504.w553964 S) := fun X y hc => by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem v388986 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.v113175 (w550236 (w373349 g S) V) (Sum.elim b c) (w550236 (w550236 S ⊥) V) (Sum.elim (Sum.elim a b) c) (-w522081 g) :=
  fun X y hc => by
    obtain ⟨X', y', hX, hy, hc'⟩ := hc.v388986 hg hab
    exact ⟨X', y', le_self_add.trans hX, by linarith, hc'⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) : A.v113175 (w550236 (flat Q) V) (Sum.elim 0 c) (w550236 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := w332342.w986273 (w550236 (w771921 Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := hc.w688011 h₀
  refine ⟨X', _, (le_self_add.trans le_self_add).trans hX, by simp, hc'.v182645
    ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [w835936, w096767, w513568, w657271, w712731]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl]

theorem w771921 (Q : A.M.Sub (ι ⊕ κ)) : A.v113175 (w550236 (w771921 Q) V) (Sum.elim 0 c) (w550236 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := w332342.w986273 (w550236 (v746865.flat Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := h₀.w688011 hc
  refine ⟨X', _, le_add_self.trans hX, by simp, hc'.v182645
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [w835936, w096767, w712731]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, rfl, i.elim]

end v113175

theorem w035998 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.w509441 (Sum.elim U U') (Sum.elim a a') = A.w509441 U a + A.w509441 U' a' := by
  simp [w509441, Fintype.sum_sum_type]

theorem w823654 (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.w509441 (U ∘ e) (a ∘ e) = A.w509441 U a :=
  e.sum_comp fun j => a j * w322504.w553964 (U j) + Real.binEntropy (w322504.w553964 (U j))

theorem w014384 (a : ι → ℝ) : A.w509441 (fun _ => ⊥) a = 0 := by
  simp [w509441, w322504.w629957]

theorem w299144 [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.w509441 U a = 0 := by
  simp [w509441]

end v746865
end w357961
