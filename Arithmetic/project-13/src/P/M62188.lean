import P.M11504
import P.M76112

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w560388 w903466 w080701

private def w719260 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W}
    {n : ℕ} {η l : ℝ}
    (T : v501792 D n η l) (h : w080701.w478944 p η l) : v298554 W n l η where
  G := T.G
  q := T.q
  f := T.f
  w006941 E _ := T.w006941 E
  w907751 := T.w907751
  w375785 j hj := T.w515524 j j le_rfl hj
  w279611 j hj E hE := by simpa using T.w200134 j hj (-1) E hE
  w145197 j hj E E' _ _ := T.w145197 j hj E E'
  w515524 := T.w862361
  w804817 j hj E hE := ⟨(T.w308441 j hj E hE).2, w502244.w446288 T (by linarith [h.w868376]) hj hE⟩
  w214300 j hj α hα := by
    simpa only [w502244.w602665 _ _ hα.1] using (T.w214300 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  w090835 j hj α hα := by
    simpa only [w502244.w602665 _ _ hα.1] using (T.w214300 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  w793428 _ hj _ hα _ hE := w502244.w793428 T hj h hα hE
  w146884 := T.w146884
  w213170 := T.w213170
  w215372 := T.w215372
  w628497 := T.w628497
  w079639 := T.w310133
  w647571 := T.w647571
  w371964 j hj E₁ E₂ hE := (T.w997410 j hj 1 le_rfl E₁ E₂ hE).2.2.2
  w135095 j hj _ _ _ _ hE hs := w502244.w229237.w669449 (y := w583508.mul (w452652 η l) (T.G j))
      (T.w865438 j hj) hE hs
  w968432 _ hj _ hr _ _ hE := w502244.w968432 T hj hE h.w868376 hr
  w196907 j hj ρ hρ E hE := ⟨(T.w838158 j hj ρ hρ).1.w252960 E hE,
      (T.w838158 j hj ρ hρ).2 E hE⟩
  w557169 j hj ϱ w041845 E E' hE := by
    have line : w080701.v642264 E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [w080701.v642264, Int.cast_natCast]
    exact line ▸ T.w250142 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 w041845) E E' hE
  w903478 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := w502244.w903478 T hj hE hk hc h hα hα₁ s
  w924127 _ hj _ _ s _ _ hk hc hE := w502244.w924127 T hj hE hk hc s

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def w875686 {l : ℝ} (S : w379801 W n l η) : Prop :=
  ∃ (D : v873289 S.W) (L : w057328 D η l), ∀ j, S.T.G j = (L.G j).up n

end w439130.E.w999802
