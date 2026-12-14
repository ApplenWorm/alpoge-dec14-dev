module

public import P.M15178

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace v746865
open w901829
variable {A : v746865} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def w440473 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.v160903) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.v113175 (w550236 S S') (Sum.elim 0 a') (w550236 (w904492.w264436 U) S') (Sum.elim a₀ a') (A.w509441 U a₀ - B)

namespace w440473
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem v791119 {U : A.M.Sub Unit} (hU : U ∈ A.v160903) : A.w440473 U (A.w509441 (fun _ : Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [w778425, sub_self]
  exact v113175.v182645 (Equiv.refl _) w096767 fun _ => rfl

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.w440473 S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [w299144, sub_self, w791961 (w904492.w264436 _) S]
  exact v113175.v182645 (Equiv.refl _) w096767 fun _ => rfl

theorem w352948 (h : A.w440473 S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.v113175 (w550236 T S') (Sum.elim 0 a') (w550236 S S') (Sum.elim 0 a') 0) : A.w440473 T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩

theorem v639631 (h : A.w440473 S B) (e : ι ≃ κ) : A.w440473 (v639631 e S) B :=
  h.w352948 fun _ _ => v113175.left e.symm (w810751 rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.w440473 Q B) : A.w440473 (flat Q) B := h.w352948 fun _ _ => v113175.flat Q

theorem w771921 {Q : A.M.Sub (ι ⊕ κ)} (h : A.w440473 Q B) : A.w440473 (w771921 Q) B := h.w352948 fun _ _ => v113175.w771921 Q

theorem w550236 (h : A.w440473 S B) (h' : A.w440473 T B') : A.w440473 (w550236 S T) (B + B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [w558624, w035998, ← Sum.elim_zero_zero]
  refine ((((v113175.v084743.trans (h _ _)).trans v113175.swap).trans (h' _ _)).trans v113175.w722448).mono ?_
  linarith

theorem w427422 (h : A.w440473 S B) (n : ℕ) : A.w440473 (w427422 n S) (n * B) := by
  induction n with
  | zero => simpa using empty (v746865.w427422 0 S)
  | succ n ih =>
    rw [← w680397, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.w550236 ih).v639631 _

theorem w373349 (h : A.w440473 S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) : ∃ B', A.w440473 (w373349 g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  let U' : ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a' : ν ⊕ κ → ℝ := Sum.elim (fun j => a j + r) 0
  let d : ℝ := -w522081 g - r * w322504.w553964 S + (A.w509441 U a - B) + r * w322504.w553964 (w904492.w264436 U)
  refine ⟨A.w509441 U' a' - d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.w440099⟩,
    fun V c => ?_⟩
  have gate : A.v113175 (v746865.w550236 (v746865.w373349 g S) V) (Sum.elim 0 c) (v746865.w550236 S (v746865.w550236 ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-w522081 g + 0) :=
    (v113175.v388986 hg fun k i _ => by simpa using hr (k, i)).trans v113175.v084743
  have down : A.v113175 (v746865.w550236 S (v746865.w550236 (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j - r)) _ :=
    v113175.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up : A.v113175 (v746865.w550236 (w904492.w264436 U) (v746865.w550236 (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j - r)) _ (Sum.elim (fun j => a j + r) (Sum.elim 0 c)) _ :=
    v113175.shift r (by rintro (i | i | i) <;> simp)
  rw [w558624, w738055]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans v113175.w722448).mono (le_of_eq ?_)
  simp only [d, w322504.w008455]
  ring

theorem bound (h : A.w440473 S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.v160903) {c : μ → ℝ} {X y}
    (hc : A.w332342 (ι ⊕ μ) (v746865.w550236 S (w904492.w264436 V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.w509441 V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← w558624] at hc'
  obtain ⟨hX', hle⟩ := hc'.w044907 (Sum.forall.2 ⟨hU, hV⟩)
  rw [w035998] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩

theorem w060948 {Q : A.M.Sub (ι ⊕ κ)} (h : A.w440473 Q B) : A.w752167 (w179921 ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := w332342.w986273 (v746865.flat Q) 0
  obtain ⟨X, h₀⟩ := w332342.w986273 (v746865.w771921 Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.v239660 h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.v182645 (T := v746865.w550236 Q (w904492.w264436 (isEmptyElim : Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (w810751 w712731) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)

end w440473

theorem w012476 {S : A.M.Sub ι} (h : A.v968609 S) : ∃ B, A.w440473 S B := by
  refine w977894 (P := fun ι _ S => ∃ B, A.w440473 S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, w440473.v791119 hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.w550236 h'⟩
  · rintro ι κ _ _ e S - ⟨B, h⟩
    exact ⟨_, h.v639631 e⟩
  · rintro ι κ _ _ g S - hg ⟨B, h⟩
    exact h.w373349 hg
  · rintro ι κ _ _ S - ⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.w771921⟩

theorem w033481 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w752167 t S ≤ A.w752167 (w179921 κ ι) (w373349 (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := w919458 ℓ (w179921 κ ι) (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S
  rwa [w056672, w299091 ℓ split, add_zero] at this

end v746865
end w357961
