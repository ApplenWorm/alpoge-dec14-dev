module
public import P.M52367
public import P.M14197

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.w801807
open w883580.w579144

variable {e : ℝ} {n : ℕ}

section w977300

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}

theorem w331967 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.T e (A μ) (P μ) (W μ) i := by
  induction i with
  | zero =>
    simp only [w579144.T, w579144.w853626]
    exact (measurable_const.min ((measurable_const.sub hA).add hP)).min
      (((hW 0).add_const _).sub_const _)
  | succ i ih =>
    simp only [w579144.T]
    exact measurable_const.max ((ih.min (((hW _).add_const _).sub_const _)).min
      (((ih.add (hW i)).add (hW _)).sub_const _))

theorem w265462 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.w927159 e (A μ) (P μ) (W μ) i := by
  have hT : Measurable fun μ => w579144.T e (A μ) (P μ) (W μ) i := w331967 hA hP hW i
  unfold w579144.w927159
  exact Measurable.ite (measurableSet_lt (hA.sub hP) hT) hT (hT.min hP)

theorem w572656 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.q e (A μ) (P μ) (W μ) n i := by
  unfold w579144.q
  exact (w265462 hA hP hW i).add
    (Finset.measurable_sum _ fun l _ => (w331967 hA hP hW l).add (w265462 hA hP hW l))

theorem w953546 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.p e (A μ) (P μ) (W μ) n i := by
  unfold w579144.p w579144.v918804
  exact (w572656 hA hP hW i).add ((w331967 hA hP hW i).sub (w265462 hA hP hW i))

theorem w539042 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.a' e (A μ) (P μ) (W μ) n i := by
  unfold w579144.a'
  exact ((hW i).add_const 1).add (w572656 hA hP hW i)

theorem w083555 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.c' e (A μ) (P μ) (W μ) n i := by
  unfold w579144.c'
  exact (hW i).add (w953546 hA hP hW i)

theorem w854607 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.w436240 e (A μ) (P μ) (W μ) n i := by
  cases i with
  | zero =>
    simp only [w579144.w436240]
    exact w539042 hA hP hW 0
  | succ i =>
    simp only [w579144.w436240, w579144.v463997]
    exact (w539042 hA hP hW _).min (((w539042 hA hP hW _).add (w083555 hA hP hW i)).div_const 2)

theorem w862100 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.w467756 e (A μ) (P μ) (W μ) n i := by
  unfold w579144.w467756 w579144.v463997
  exact (w083555 hA hP hW i).max (((w539042 hA hP hW _).add (w083555 hA hP hW i)).div_const 2)

theorem w150330 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.w034423 e (A μ) (P μ) (W μ) i := by
  unfold w579144.w034423 w825613.w321511 w825613.w742702 w579144.w868153
  exact (((((Measurable.ite (MeasurableSet.const (i = 0))
    ((hW 0).add ((((hA.const_mul 2).sub_const 1).sub (hP.const_mul 2)).max measurable_const))
    (hW (i - 1))).add (hW i)).div_const 2).sub_const e).max measurable_const)

theorem w600490 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.w295574 e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => w579144.w034423 e (A μ) (P μ) (W μ) i := w150330 hA hP hW i
  unfold w579144.w295574
  exact ((w953546 hA hP hW i).add hb).add (w265462 hA hP hW i)

theorem w025527 (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => w579144.w848998 e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => w579144.w397505 e (W μ) i := by
    unfold w579144.w397505 w825613.w136937
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const
  unfold w579144.w848998
  exact ((w572656 hA hP hW i).add hb).sub (w265462 hA hP hW i)

end w977300

end w883580.w801807
