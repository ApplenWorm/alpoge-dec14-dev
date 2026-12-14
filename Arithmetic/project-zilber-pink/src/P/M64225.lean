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
      A.v113175 (w550236 S S') (Sum.elim 0 a') (w550236 (w904492.w264436 U) S') (Sum.elim a₀ a')
        (A.w509441 U a₀ - B)

namespace w440473
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem v791119 {U : A.M.Sub Unit} (hU : U ∈ A.v160903) :
    A.w440473 U (A.w509441 (fun _ : Unit => U) 0) :=
  ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun _ _ => by
    rw [sub_self, w901829.w778425]
    exact v113175.v182645 (Equiv.refl _) w901829.w096767 fun _ => rfl⟩

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.w440473 S 0 :=
  ⟨ι, inferInstance, fun _ => ⊥, 0, fun _ => A.w440099, fun _ _ => by
    rw [w299144, sub_zero, w901829.w791961 (w904492.w264436 _) S]
    exact v113175.v182645 (Equiv.refl _) w901829.w096767 fun _ => rfl⟩

theorem w352948 (h : A.w440473 S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.v113175 (w550236 T S') (Sum.elim 0 a') (w550236 S S') (Sum.elim 0 a') 0) : A.w440473 T B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' =>
    ((hT S' a').trans (hL S' a')).mono (zero_add _).ge⟩

theorem v639631 (h : A.w440473 S B) (e : ι ≃ κ) : A.w440473 (v639631 e S) B :=
  h.w352948 fun _ _ => v113175.left e.symm (w901829.w810751 rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.w440473 Q B) : A.w440473 (flat Q) B :=
  h.w352948 fun _ _ => v113175.flat Q

theorem w771921 {Q : A.M.Sub (ι ⊕ κ)} (h : A.w440473 Q B) : A.w440473 (w771921 Q) B :=
  h.w352948 fun _ _ => v113175.w771921 Q

theorem w550236 (h : A.w440473 S B) (h' : A.w440473 T B') : A.w440473 (w550236 S T) (B + B') := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨ν', _, U', w519931, hU', hL'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim w519931 a₀, ?_, fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU' j, hU j]
  · rw [w901829.w558624, w035998, ← Sum.elim_zero_zero]
    refine ((((v113175.v084743.trans (hL _ _)).trans v113175.swap).trans (hL' _ _)).trans
      v113175.w722448).mono ?_
    linarith

theorem w427422 (h : A.w440473 S B) (n : ℕ) : A.w440473 (w427422 n S) (n * B) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact empty _
  | succ n ih =>
    rw [← w901829.w680397, Nat.cast_succ, add_one_mul, add_comm (_ * B)]
    exact (h.w550236 ih).v639631 _

theorem w373349 (h : A.w440473 S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ B', A.w440473 (w373349 g S) B' := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  refine ⟨A.w509441 (Sum.elim U fun _ : κ => ⊥) (Sum.elim (fun j => a₀ j + r) 0) -
      (-w522081 g - r * w322504.w553964 S + (A.w509441 U a₀ - B) + r * w322504.w553964 (w904492.w264436 U)),
    ν ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, Sum.elim (fun j => a₀ j + r) 0, ?_,
    fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU j, A.w440099]
  rw [sub_sub_cancel, w901829.w558624, w901829.w738055]
  refine ((((((v113175.v388986 (a := fun _ => r) hg fun k i _ => by simpa using hr (k, i)).trans
    v113175.v084743).trans
    (v113175.shift (-r) (a' := Sum.elim 0 (Sum.elim (fun _ => -r) fun m => a' m - r)) ?_)).trans
    (hL _ _)).trans (v113175.shift r ?_)).trans v113175.w722448).mono (le_of_eq ?_)
  iterate 2 rintro (_ | _ | _) <;> simp [sub_eq_add_neg]
  simp only [w322504.w008455]
  ring

theorem bound (h : A.w440473 S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.v160903) {c : μ → ℝ} {X y}
    (hc : A.w332342 (ι ⊕ μ) (v746865.w550236 S (w904492.w264436 V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.w509441 V c ≤ B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hL (w904492.w264436 V) c X y hc
  rw [← w901829.w558624] at hc'
  obtain ⟨w713276, hle⟩ := hc'.w044907 (by rintro (j | j); exacts [hU j, hV j])
  rw [w035998] at hle
  have := ENNReal.toReal_mono w713276 hX
  exact ⟨ne_top_of_le_ne_top w713276 hX, by linarith⟩

theorem w060948 {Q : A.M.Sub (ι ⊕ κ)} (h : A.w440473 Q B) : A.w752167 (w179921 ι κ) Q ≠ ∞ := by
  obtain ⟨X₁, h₁⟩ := w332342.w986273 (v746865.flat Q) 0
  obtain ⟨X₂, h₂⟩ := w332342.w986273 (v746865.w771921 Q) 0
  obtain ⟨X, hX, hQ⟩ := h₁.v239660 h₂
  rw [Sum.elim_zero_zero] at hQ
  have hc := hQ.v182645 (Equiv.sumEmpty (ι ⊕ κ) Empty).symm
    (w901829.w810751 (w901829.w712731 (S := Q) (T := w904492.w264436 fun _ : Empty => ⊥)))
    (b := Sum.elim 0 0) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound (fun j : Empty => j.elim) hc).1
    ((le_add_self.trans le_self_add).trans hX)

end w440473

theorem w012476 {S : A.M.Sub ι} (h : A.v968609 S) : ∃ B, A.w440473 S B :=
  w977894 (P := fun _ _ S => ∃ B, A.w440473 S B) (fun _ hU => ⟨_, w440473.v791119 hU⟩)
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.w550236 h'⟩) (fun e _ _ ⟨B, h⟩ => ⟨B, h.v639631 e⟩)
    (fun _ _ _ hg ⟨_, h⟩ => h.w373349 hg) (fun _ _ ⟨B, h⟩ => ⟨⟨B, h.flat⟩, ⟨B, h.w771921⟩⟩) h

theorem w033481 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.w752167 t S ≤ A.w752167 (w179921 κ ι) (w373349 (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  have hs : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  have := A.w919458 ℓ (w179921 κ ι) (Matrix.fromRows t 1) S
  rwa [w901829.w056672, A.w299091 ℓ hs, add_zero] at this

end v746865
end w357961
