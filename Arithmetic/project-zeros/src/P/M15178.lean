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

theorem w332342.v182645 {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y}
    (h : A.w332342 ι S a 0 X y)
    (e : ι ≃ κ) (hT : v746865.v639631 e S = T) (hb : ∀ i, b (e i) = a i) : A.w332342 κ T b 0 X y := by
  obtain rfl : b = fun k => a (e.symm k) := funext fun k => by simpa using hb (e.symm k)
  exact hT ▸ h.v639631 e

theorem w658451 (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.w752167 (w179921 ι κ) S ≤
      A.w752167 (w179921 (ι ⊕ μ) (κ ⊕ ν)) (v639631 (Equiv.sumSumSumComm ι κ μ ν) (w550236 S (w550236 T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  rw [w901829.w771513, w018713, w370578]
  exact le_self_add

theorem w332342.w688011 {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ}
    {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'}
    (h' : A.w332342 (κ ⊕ ν) (w550236 (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.w332342 (ι ⊕ μ) (w550236 (w771921 S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.w752167 (w179921 ι κ) S + X ≤ X'' ∧
      A.w332342 ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (w550236 S (w550236 T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← w901829.w084757 (V := T)] at h'
  rw [← w901829.w765108 (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := w332342.v239660 h' h
  rw [Sum.elim_zero_zero] at hc
  refine ⟨X'', le_trans (by gcongr; exact w658451 S T T') hX,
    hc.v182645 _ (w901829.w810751 rfl) ?_⟩
  rintro ((_ | _) | _ | _) <;> rfl

variable (A) in
def v113175 (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.w332342 ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.w332342 κ T b 0 X' y'

namespace v113175
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ}
  {d d' : ℝ}

theorem mono (h : A.v113175 S a T b d) (hd : d' ≤ d) : A.v113175 S a T b d' := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  exact ⟨X', y', h1, by linarith, h3⟩

theorem trans (h : A.v113175 S a T b d) (h' : A.v113175 T b V c d') : A.v113175 S a V c (d + d') := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := h X y hc
  obtain ⟨X'', y'', w860464, h2', w977972⟩ := h' X' y' h3
  exact ⟨X'', y'', h1.trans w860464, by linarith, w977972⟩

theorem v182645 (e : ι ≃ κ) (hT : v639631 e S = T) (hb : ∀ i, b (e i) = a i) : A.v113175 S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.v182645 e hT hb⟩

theorem v084743 : A.v113175 (w550236 (w550236 S T) V) (Sum.elim (Sum.elim a b) c)
    (w550236 S (w550236 T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  v182645 _ w901829.w672240 (by rintro ((_ | _) | _) <;> rfl)

theorem w722448 : A.v113175 (w550236 S (w550236 T V)) (Sum.elim a (Sum.elim b c))
    (w550236 (w550236 S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  v182645 _ (w901829.w810751 w901829.w672240) (by rintro (_ | _ | _) <;> rfl)

theorem swap : A.v113175 (w550236 S (w550236 T V)) (Sum.elim a (Sum.elim b c))
    (w550236 T (w550236 S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  v182645 _ w901829.w082008 (by rintro (_ | _ | _) <;> rfl)

theorem left (e : ι ≃ κ) (hT : v639631 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.v113175 (w550236 S V) (Sum.elim a c) (w550236 T V) (Sum.elim b c) 0 :=
  v182645 (e.sumCongr (Equiv.refl μ)) (by rw [w901829.w835936, hT, w901829.w096767])
    (by rintro (i | _); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : v639631 e S = T) (hb : ∀ i, b (e i) = a i) :
    A.v113175 (w550236 V S) (Sum.elim c a) (w550236 V T) (Sum.elim c b) 0 :=
  v182645 ((Equiv.refl μ).sumCongr e) (by rw [w901829.w835936, hT, w901829.w096767])
    (by rintro (_ | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.v113175 S a S a' (α * w322504.w553964 S) := by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact fun X y hc => ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem v388986 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.v113175 (w550236 (w373349 g S) V) (Sum.elim b c) (w550236 (w550236 S ⊥) V) (Sum.elim (Sum.elim a b) c)
      (-w522081 g) := by
  intro X y hc
  obtain ⟨X', y', h1, h2, h3⟩ := w332342.v388986 hg hab hc
  exact ⟨X', y', le_self_add.trans h1, by linarith, h3⟩

private theorem w718138 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)) :
    ∃ X, A.w332342 (ι ⊕ κ) S (Sum.elim 0 0) 0 X 0 := by
  obtain ⟨X, h⟩ := w332342.w986273 S 0
  rw [zero_mul] at h
  exact ⟨X, by rw [Sum.elim_zero_zero]; exact h⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) :
    A.v113175 (w550236 (flat Q) V) (Sum.elim 0 c) (w550236 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨w214124, h0⟩ := w718138 (w550236 (w771921 Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := hc.w688011 h0
  refine ⟨X'', _, le_self_add.trans (le_self_add.trans hX), by simp, hn.v182645
    ((Equiv.refl _).sumCongr ((Equiv.sumComm Empty μ).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [w901829.w835936, w901829.w096767, w901829.w513568, w901829.w657271, w901829.w712731]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

theorem w771921 (Q : A.M.Sub (ι ⊕ κ)) :
    A.v113175 (w550236 (w771921 Q) V) (Sum.elim 0 c) (w550236 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨w214124, h0⟩ := w718138 (w550236 (v746865.flat Q) (⊥ : A.M.Sub Empty))
  obtain ⟨X'', hX, hn⟩ := h0.w688011 hc
  refine ⟨X'', _, le_add_self.trans hX, le_rfl, hn.v182645
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [w901829.w835936, w901829.w096767, w901829.w712731]
  · rintro ((_ | _) | (_ | _)) <;> first | rfl | contradiction

end v113175

theorem w035998 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.w509441 (Sum.elim U U') (Sum.elim a a') = A.w509441 U a + A.w509441 U' a' := by
  simp [w509441, Fintype.sum_sum_type]

theorem w823654 (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.w509441 (U ∘ e) (a ∘ e) = A.w509441 U a :=
  e.sum_comp fun i => a i * w322504.w553964 (U i) + Real.binEntropy (w322504.w553964 (U i))

theorem w014384 (a : ι → ℝ) : A.w509441 (fun _ => ⊥) a = 0 := by
  simp [w509441, w322504.w629957]

theorem w299144 [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.w509441 U a = 0 := by
  simp [w509441]

end v746865
end w357961
