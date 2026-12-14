module

public import P.M26907
public import P.M64965
public import P.M88122

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w092518.w151183

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w745499 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p ∈ R.w002556, ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
      (R.w120706 p.1).w907786 ((R.w120706 p.1).v885041 (R.w378991 X w698149)) = 0 ∧
        dist ((R.w120706 p.1).v885041 (R.w378991 X w698149)) v887503.o ≤ w231743.a₀ * Real.sqrt w231743.I * w231743.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := w920300.w468437.w715259 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun w402844 w380836 w908345 w066321 c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ w402844 w380836 w908345 w066321 c B
  refine ⟨x₀, fun w231743 R hx p _ X w698149 w073787 => ⟨?_, ?_⟩⟩
  · exact ((R.w120706 p.1).v485645.w453492 (R.w378991 X w698149) (R.w378991 X w698149)).2.1
  · calc dist ((R.w120706 p.1).v885041 (R.w378991 X w698149)) v887503.o
          = dist ((R.w120706 p.1).v485645.v885041 (R.w378991 X w698149)) ((R.w120706 p.1).v485645.v885041 0) :=
            congrArg (dist ((R.w120706 p.1).v485645.v885041 (R.w378991 X w698149))) (R.w120706 p.1).v485645.w016002.symm
      _ ≤ dist (R.w378991 X w698149) 0 :=
          ((R.w120706 p.1).v485645.w453492 _ _).1.trans
            (w560912.w473092 (R.w120706 p.1).v485645.w136977 _ _)
      _ = w225675 (R.w378991 X w698149) := rfl
      _ ≤ w231743.a₀ * Real.sqrt w231743.I * w231743.x ^ 4 := hx₀ w231743 R hx X w698149 w073787

end w920300.w092518.w151183
