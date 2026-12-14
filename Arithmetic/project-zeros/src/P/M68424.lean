module

public import P.M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

namespace w497097

variable (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321) (v : R.supp → Fin w231743.I → w541013.w556548 L)
  (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q')

open Classical in
def w432573 (p : v921748 L) : (R.w120706 p).X :=
  if hp : p ∈ R.supp then
    if K₀ < (p.1.P : ℕ) then (R.w120706 p).v885041 (R.w131330 p hp (v ⟨p, hp⟩) X w698149) else (R.w120706 p).v885041 (R.w378991 X w698149)
  else v887503.o

theorem w676348 (p : v921748 L) : (R.w120706 p).w907786 (R.w432573 v X w698149 p) = 0 := by
  unfold w432573
  split_ifs
  · exact ((R.w120706 p).v485645.w453492 _ (R.w378991 X w698149)).2.1
  · exact ((R.w120706 p).v485645.w453492 _ (R.w378991 X w698149)).2.1
  · exact (R.w120706 p).v485645.w464316

def w641512 : w055296 R.w120706 where
  supp := R.supp
  n := R.w432573 v X w698149
  w907786 := R.w676348 v X w698149

open Classical in
def w195274 : w055296 R.w120706 where
  supp := R.supp
  n := fun p => if K₀ < (p.1.P : ℕ) then v887503.o else R.w432573 v X w698149 p
  w907786 := fun p => by
    split_ifs
    · exact (R.w120706 p).v485645.w464316
    · exact R.w676348 v X w698149 p

theorem w550730 (p : R.supp) (hp : K₀ < (p.1.1.P : ℕ)) :
    R.w432573 v X w698149 p.1 = (R.w120706 p.1).v885041 (R.w131330 p.1 p.2 (v p) X w698149) := by
  unfold w432573
  rw [dif_pos p.2, if_pos hp]

theorem w306748 (p : R.supp) (hp : (p.1.1.P : ℕ) = Q) :
    R.w432573 v X w698149 p.1 = (R.w120706 p.1).v885041 (R.w378991 X w698149) := by
  have hQ := R.w423972
  unfold w432573
  rw [dif_pos p.2, if_neg (by omega)]

theorem w408896 {p : v921748 L} (hp : p ∈ R.w047426) : (R.w195274 v X w698149).n p = v887503.o := by
  have h := (Finset.mem_filter.1 hp).2
  simp only [w195274, if_pos h]

theorem w890586 {p : v921748 L} (hp : p ∈ R.w937470) : (R.w195274 v X w698149).n p = (R.w641512 v X w698149).n p := by
  have h := (Finset.mem_filter.1 hp).2
  have hQ := R.w423972
  simp only [w195274, w641512, if_neg (show ¬ K₀ < (p.1.P : ℕ) by omega)]

open Classical in
theorem w097980 : R.w047426 ∪ R.w937470 = R.supp := by
  ext p
  simp only [w047426, w937470, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hp
    by_cases h : K₀ < (p.1.P : ℕ)
    · exact Or.inl ⟨hp, h⟩
    · right
      refine ⟨hp, ?_⟩
      rcases (R.mem_supp p).1 hp with h' | h'
      · exact absurd h'.1 h
      · exact h'

theorem w291785 : Disjoint R.w047426 R.w937470 := by
  have hQ := R.w423972
  refine Finset.disjoint_filter.2 fun p _ h1 h2 => ?_
  omega

theorem w391366 (f : v921748 L → ℝ) : ∑ p ∈ R.w361913, f p.1 = ∑ p ∈ R.w047426, f p := by
  unfold w361913 w047426
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if K₀ < (p.1.P : ℕ) then f p else 0)

theorem w755381 (f : v921748 L → ℝ) : ∑ p ∈ R.w002556, f p.1 = ∑ p ∈ R.w937470, f p := by
  unfold w002556 w937470
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if (p.1.P : ℕ) = Q then f p else 0)

theorem w711524 {p : R.supp} (hp : p ∈ R.w361913) : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2

theorem w413456 {p : R.supp} (hp : p ∈ R.w002556) : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2

end w497097

end w920300
