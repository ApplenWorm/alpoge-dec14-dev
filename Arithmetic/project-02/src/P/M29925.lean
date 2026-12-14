module
public import P.M79652
public import P.M78429

@[expose] public section

namespace w439130.v875870
open w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580

structure w997902 : Prop where
  wedge : w486553
  evaluation : w179014
  basis : w281955
  w151690 : w125597
  dual : w850248.w248227
  w810432 : v518328.w585111
  transfer : v518328.w085989
  sections : w805659.w101074
  w617252 : w011933

structure w175802 : Prop where
  w116251 : w210087
  w755118 : w471806
  w521265 : w640785
  w578103 : w631700
  w097375 : w562526
  localFrame : w144540
  centre : w478902
  w718459 : w138085
  w817967 : w686008
  w766003 : w558865
  w248950 : w103097
  parameters : w851153
  rank : w893318
  w800913 : w380311
  w326802 : w286158
  w683356 : w110534
  w629916 : w182755
  w449595 : w293026
  w710643 : w037203
  w132855 : w911961
  w227848 : w474686
  genericPoint : w783363
  w393604 : w961165
  dualBasis : w310896
  w766943 : w378137
  w395759 : w753611
  w925912 : w027631
  w763979 : w677755
  w867677 : w098820
  atlas : w101337
  w379950 : w370858
  w377140 : w538305
  w316021 : w859459
  w122657 : w230808
  w218990 : w117311
  w320193 : w064737
  placesOver : w789753
  w126905 : w066109
  w463516 : w507369

theorem w039100 (k : w997902) (s : w175802) {G : ℕ → ℕ} (h₀ : w767388 G) (w564485 : w855058 G w704523) :
    w096485 (w126701 (w126701 G)) ∧ w935896 (w126701 (w126701 G)) ∧
      (w855058 G v879065.w363823 → w413179 (w126701 (w126701 G))) := by
  have basis := s.w248950 s.w718459
  have frame := s.w800913 (s.localFrame s.w116251 s.w755118 s.w521265
    s.w578103 s.w097375) s.w766003 basis s.parameters s.rank k.wedge
  have cr : w855058 (w126701 G)^[99 ^ 0] w668134 := h₀.w049585 fun _ h =>
    s.w393604 frame s.rank k.evaluation _ _ h (w564485 _ fun _ => le_rfl).w505422.1
  have up : ∀ {P}, w855058 G P → w855058 (w126701 G)^[99 ^ 0] P := fun h _ h' => h _ fun b => (h₀.w464388 b).trans (h' b)
  have w344057 := up w564485
  have h₁ := h₀.w126701
  generalize w126701 G = H at cr up w344057 h₁
  have w727006 : ∀ i, v074912.v602443 H^[99 ^ i] := fun i => (w344057.at h₁ i (Nat.zero_le i)).w505422.1
  have ce := h₁.w858901 0 fun _ h => k.w810432 _ _ h
  have w326395 := h₁.w858901 0 fun _ h => k.transfer _ _ h (w727006 0) (w344057.at h₁ 0).w505422.2.2.2.2.2.2.1
  have hs := h₁.w858901 0 fun _ h =>
    k.sections _ _ h (w727006 0) (w344057.at h₁ 0).w505422.2.2.2.2.2.2.2.1 (w344057.at h₁ 0).w616154
  have gp := h₁.w858901 0 fun _ h => s.genericPoint _ _ h (w727006 0)
  have pt := h₁.w858901 1 fun _ h => s.w629916 s.w683356 _ _ h (w727006 1) (w326395.at h₁ 1)
  have w665339 := h₁.w858901 1 fun _ h => (s.w449595 s.w683356 _ _ h (w727006 1) (ce.at h₁ 1)).2 (w344057.at h₁ 1).w722752
  have fa := h₁.w858901 2 fun _ h => s.w710643 s.w683356 _ _ h (w727006 2) (ce.at h₁ 2) (pt.at h₁ 2)
  have w026888 := h₁.w858901 2 fun _ h => s.w132855 s.w683356 _ _ h (w727006 2) (pt.at h₁ 2)
  have hb := h₁.w858901 2 fun _ h => s.w227848 s.w683356 _ _ h (w727006 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have w910061 := h₁.w858901 2 fun _ h => s.w766943 s.w683356 s.centre _ _ h (w727006 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := s.w395759 s.w683356 (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.w326802 s.w766003 basis k.wedge) _ _ (h₁.w059522 3 (h₁.w111181 (by norm_num))) (w727006 3)
    (gp.at h₁ 3) (w910061.at h₁ 3) (cr.at h₁ 3) (fa.at h₁ 3) (w026888.at h₁ 3) (hb.at h₁ 3)
  refine ⟨w910061 _ (h₁.w111181 (by norm_num)), top.2 (w665339.at h₁ 3), fun w771921 => top.1 ?_⟩
  exact (h₁.w858901 1 fun _ h => (s.w449595 s.w683356 _ _ h (w727006 1) (ce.at h₁ 1)).1 ((up w771921).at h₁ 1)).at h₁ 3

theorem w034730 (k : w997902) (s : w175802) (w : w211980) (e : w313652) : w451509 := by
  have two : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[2] G = f (f G) := fun _ _ => rfl
  have a := w039100 k s w.1 w.2.2
  have b := w039100 k s e.1 fun _ h => (e.2.2 _ h).weak
  unfold w451509 w704379 w958404
  rw [two, two]
  exact ⟨⟨k.w617252 _ (k.w617252 _ e.2.1), b.2.2 fun _ h => (e.2.2 _ h).w722752⟩,
    k.w617252 _ (k.w617252 _ w.2.1), a.2.1, a.1⟩

theorem w238077 (k : w997902) (s : w175802) (h : w451509) :
    w597841 ∧ w970764 ∧ w898902 ∧ w249937 ∧ w816512 := by
  have atlas := s.atlas k.w151690 s.w817967 s.w718459 (s.w248950 s.w718459)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.w377140 s.w683356
  have of := s.w126905 s.w683356 atlas
    (s.w379950 (s.w867677 s.w925912 s.w763979) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.w122657 s.w683356 poly s.w316021) s.w320193 _ h.2.2.2
  have pr := s.w463516 s.w683356 (s.w218990 s.w683356) s.w320193 (s.placesOver s.w683356)
  have w771921 := (of _).1 h.1.2
  have weak := (of _).2 h.2.2.1
  exact ⟨w771921, weak, (pr.1 w771921).1, (pr.1 w771921).2, pr.2 weak⟩

end w439130.v875870
