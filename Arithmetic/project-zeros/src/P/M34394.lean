module

public import P.M69642
public import P.M28661
public import P.M79179
public import P.M27058
public import P.M78089
public import P.M10674
public import P.M62551
public import P.M25209
public import P.M65106
public import P.M12605
public import P.M89781
public import P.M36795
public import P.M26108
public import P.M17797
public import P.M68071

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

theorem w464195 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (u : ℕ → X) :
    ∀ N, w080701.w502595 u N = w903466.w502595 u N
  | 0 => rfl
  | N + 1 => by rw [w080701.w502595, w903466.w502595, w464195 u N]

theorem w347493 {A : v746865} {I I' : Finset v642603} {y : A.M.F} {x : w142571 v642603}
    (hy : w964890 I y) (hx : x.w892331 I') (hxp : x.v818032) (hd : Disjoint I I') : w530770 y (A.F x) = 0 := by
  rw [w044525]
  exact w450247 (W := A.tow058570) hd.symm (w090610 hxp) (w731240 hx) hy

theorem w951235 {A : v746865} (P : Nat.Primes) {I I' : Finset v642603} {y : A.M.F} {x : w142571 v642603}
    (hy : w964890 I y) (hx : x.w892331 I') (hxp : x.v818032) (hd : Disjoint I I') :
    w530770 ((A.res P).F x) (A.w420401 P y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := w235487 hd ∅
  have hfix : ∀ i, σ i • A.w420401 P y = A.w420401 P y := by
    intro i
    rw [← w484024]
    congr 1
    refine hy (σ i) (I' ∪ J i) (w617952.renaming (hc.w800454 i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.w215328 i)).symm
  have hip : ∀ i, w530770 (σ i • (A.res P).F x) (A.w420401 P y) = w530770 ((A.res P).F x) (A.w420401 P y) := by
    intro i
    conv_lhs => rw [← hfix i]
    simp only [w058570.v050755, w058570.w808764]
  have hc' : w986132 ∅ I' σ J :=
    { w306285 := Finset.disjoint_empty_left _
      w800454 := hc.w800454
      w215328 := fun k => by
        rw [Finset.empty_union]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right (hc.w215328 k)
      w821279 := hc.w821279 }
  refine w913720 (D := w225675 ((A.res P).F x) * w225675 (A.w420401 P y)) fun N hN => ?_
  have hsum := w778921 (fun i => σ i • (A.res P).F x) N (A.w420401 P y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [w889522] at hsum
  have hn := w103891 (X := (A.res P).M.F) hc' (w090610 (W := A.res P) hxp)
    (w731240 (W := A.res P) hx) hN
  calc (N : ℝ) * w530770 ((A.res P).F x) (A.w420401 P y)
      ≤ w530770 (w903466.w502595 (fun i => σ i • (A.res P).F x) N) (A.w420401 P y) := hsum
    _ ≤ w225675 (w903466.w502595 (fun i => σ i • (A.res P).F x) N) * w225675 (A.w420401 P y) := (le_abs_self _).trans (w248048 _ _)
    _ ≤ w225675 ((A.res P).F x) * √N * w225675 (A.w420401 P y) := by
      rw [← w464195]
      exact mul_le_mul_of_nonneg_right hn (by unfold w225675; exact dist_nonneg)
    _ = w225675 ((A.res P).F x) * w225675 (A.w420401 P y) * √N := by ring

theorem w695214 {A : v746865} (P : Nat.Primes) {y z : A.M.F} (h0 : w530770 y z = 0)
    (h1 : w530770 (A.w420401 P y) (A.w420401 P z) = 0) : A.w420401 P (y ⊞₂ z) = A.w420401 P y ⊞₂ A.w420401 P z := by
  have hdist : dist (A.w420401 P y) (A.w420401 P z) = dist y z := by
    have h2 : dist (A.w420401 P y) (A.w420401 P z) ^ 2 = dist y z ^ 2 := by
      rw [v758105, v758105, v746865.w466093, v746865.w466093, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  exact w191633 (v746865.w586893 P) (v746865.w817772 P) hdist

theorem w673905 {A : v746865} (P : Nat.Primes) {I I' : Finset v642603} {y : A.M.F} {x : w142571 v642603}
    (hy : w964890 I y) (hc : y.v463997 = 0) (hx : x.w892331 I') (hxp : x.v818032) (hd : Disjoint I I') :
    w530770 (A.w420401 P y) ((A.res P).F x) = 0 ∧ A.w420401 P (y ⊞₂ A.F x) = A.w420401 P y ⊞₂ (A.res P).F x := by
  have h0 : w530770 y (A.F x) = 0 := w347493 hy hx hxp hd
  have hip : w530770 (A.w420401 P y) ((A.res P).F x) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [w044525]
      exact w951235 P hy hx hxp hd
    · have := v746865.w191662 P y (A.F x)
      rwa [h0, v746865.w089514 P hxp] at this
  refine ⟨hip, ?_⟩
  rw [w695214 P h0 (by rwa [v746865.w089514 P hxp]), v746865.w089514 P hxp]

theorem w794591 {A : v746865} (P : Nat.Primes) {Γ Δ : Type} {X : w131897 → Γ} {W : w131897 → Δ} {y : A.M.F}
    (hy : v050344 X y) (hc : y.v463997 = 0) (hind : Indep X W) (hW : Loc W) (c : ℝ≥0) :
    A.w420401 P (y ⊞₂ c • w851296 A.tow058570 W) = A.w420401 P y ⊞₂ c • w851296 (A.res P) W := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := w894829.w731748 hind
  have w503237 : Loc (w205776 g W) := ⟨I', hW'⟩
  have hon : (w142571.F (Setoid.ker (w205776 g W))).w892331 I' := w142571.w861120 (w080701.w736670.1 hW')
  have w243587 : (w142571.F (Setoid.ker (w205776 g W))).v818032 := w437213 w503237
  have w372514 : w964890 I (g • y) := by
    intro h I'' w994600 hdisj
    have w023880 : w205776 (g⁻¹ * h * g) X = X := by
      rw [w046331.w514767, w046331.w514767, w080701.Renaming.w238273 w994600 hdisj.symm hX,
        w046331.w455801]
    have := hy (g⁻¹ * h * g) w023880
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have w850081 : (g • y).v463997 = 0 := by rw [w058570.v050755, w058570.w882102, hc]
  obtain ⟨h0, -⟩ := w673905 P w372514 w850081 hon w243587 hd
  have hq : w530770 (g • y) (A.F (w142571.F (Setoid.ker (w205776 g W)))) = 0 := w347493 w372514 hon w243587 hd
  have key : A.w420401 P (g • y ⊞₂ c • w851296 A.tow058570 (w205776 g W)) =
      A.w420401 P (g • y) ⊞₂ c • w851296 (A.res P) (w205776 g W) := by
    have w418967 : A.w420401 P (c • w851296 A.tow058570 (w205776 g W)) = c • w851296 (A.res P) (w205776 g W) := by
      rw [v746865.w817772, w405871 P w503237]
    rw [w695214 P ?_ ?_, w418967]
    · simp only [w851296, w659468]
      rw [hq, mul_zero]
    · rw [w418967]
      simp only [w851296, w659468]
      rw [h0, mul_zero]
  have w266882 : ∀ {K : Type} [Field K] (V : w058570 K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ c • w851296 V (w205776 g W)) = u ⊞₂ c • w851296 V W := by
    intro K _ V u
    rw [← w700113 g hW, w058570.v050755 V g⁻¹, w058570.w648701, w058570.w527087]
    simp only [← w058570.v050755, inv_smul_smul]
  rw [← w266882 A.tow058570 y, w484024, key, w484024, w266882 (A.res P)]

end w883580
