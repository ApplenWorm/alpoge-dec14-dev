import P.M51156

namespace w439130.w777336
open w439130.V w439130.V.w618655 w439130.V.w052580 w439130.V.w121505 w439130.v875870

structure w486896 : Prop where
  sizes : w534333.w991617
  w574986 : w534333.w726879
  fraction : w534333.v668093
  w308158 : w534333.w930170
  descend : w534333.w353198
  w269525 : w534333.w843843
  w595605 : w534333.v761457
  w541043 : w534333.w458701
  w816557 : w534333.w739132
  w792052 : w329409.w683003 fun _ _ _ _ => True
  w973454 : w604267.w651519
  base : w604267.w090592
  closure : v651840.w995348
  w683356 : w110534
  count : w874488.w919304
  trdeg : w930427
  basis : w394570
  evaluation : w892421
  basic : v074912.w358923
  monic : v074912.w774416
  charpoly : v074912.w373506
  w885781 : v074912.w466299
  w275420 : v074912.w517305
  w522146 : v817492.w575420
  root : w805659.w210951 (v817492.w522146 0)^[9]
  height : w332159 (v817492.w522146 0)^[9]
  sized : w395949
  reg : w311652
  regular : w882758
  transfer : w121505.w819699

structure w836271 : Prop where
  w810432 : w777336.w242247
  w465177 : w777336.w736518
  w912612 : w777336.w269567
  w409981 : w777336.w221525
  w935976 : w777336.w413123
  w351583 : w777336.w881213
  w190447 : w777336.w694430
  w783237 : w777336.w983540
  w422314 : w777336.w283610
  w174270 : w777336.w755470
  w159223 : w777336.w448993
  w440831 : w777336.w841388
  w319589 : w777336.w252277
  w101853 : w777336.w129071
  w805650 : w777336.w125046
  w146133 : w777336.w331877
  w870636 : w777336.w438568
  w308867 : w777336.w695735
  w297602 : w777336.w637777
  w875029 : w777336.w610643
  w949507 : w777336.w464641
  w305235 : w777336.w377592
  w954465 : w777336.w198152
  w730727 : w777336.w655598
  w034643 : w777336.w260776
  w410714 : w777336.w085908
  w406170 : w777336.w057605
  w575564 : w777336.w263985
  w648151 : w777336.w029703
  w617703 : w777336.w651577

theorem w647303 {a : ℕ} {G : ℕ → ℕ} (h : ∀ i, 0 < i → w733139 a G^[i]) {i j : ℕ} (hi : 0 < i) (hij : 99 * i ≤ j) :
    v155653 a G^[i] G^[j] := by
  refine ⟨h i hi, fun b => ?_⟩
  have h₁ := h 1 one_pos
  have le : id ≤ G := fun x => by
    have := (Nat.le_self_pow (n := 4) (by norm_num) (a + x + 2)).trans (h₁.w609506 x)
    simp only [Function.iterate_one] at this
    change x ≤ G x
    omega
  rw [← Function.iterate_mul]
  exact Function.monotone_iterate_of_id_le le (by omega) b

theorem w766251 (k : w486896) (p : w836271) : w535275 :=
  p.w730727 k.w522146 (p.w305235 k.basic k.monic k.charpoly k.w885781 k.w275420) (p.w954465 k.sized) k.root
    k.height

theorem w607812 (k : w486896) (p : w836271) (a : ℕ) : w269328 a (w127987 a)^[99 ^ 2 * (2 * a + 1)] := by
  have w050328 := w766251 k p a
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * a + 1 := ⟨_, rfl⟩
  rw [← hc]
  have st : ∀ i j, 0 < i → 99 * i ≤ j → v155653 a (w127987 a)^[i] (w127987 a)^[j] := fun _ _ => w647303 w050328
  have tm := p.w174270 _ _ (w127987 a)^[99 * c] (w050328 99 (by norm_num))
    (fun b => by rw [← Function.iterate_mul, hc]) (p.w783237 k.w792052 p.w810432 _ _ _ (st 1 99 one_pos le_rfl))
    (p.w422314 p.w810432 _ _ _ (st 1 99 one_pos le_rfl))
  exact p.w159223 k.closure k.w816557 k.w973454 p.w465177 _ _ _
    (st (99 * c) (99 ^ 2 * c) (by omega) (by omega)) tm

theorem w671986 (k : w486896) (p : w836271) (g : ℕ) : Core g (size (depth g)) := by
  have w050328 := w766251 k p (g + 1)
  have bound := p.w034643 g
  have w384715 := w607812 k p (g + 1)
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (g + 1) + 1 := ⟨_, rfl⟩
  rw [← hc] at bound w384715
  have st : ∀ i j, 0 < i → 99 * i ≤ j → v155653 (g + 1) (w127987 (g + 1))^[i] (w127987 (g + 1))^[j] :=
    fun _ _ => w647303 w050328
  have re := fun j hj => p.w912612 _ _ _ (st 1 j one_pos hj)
  have ge := p.w409981 _ _ _ (st 1 99 one_pos le_rfl)
  have w537118 := p.w935976 k.w574986 k.fraction k.w308158 k.descend k.w269525 k.w595605
    k.w541043 _ _ _ (st 99 (99 ^ 2) (by norm_num) (by norm_num)) ge
  have w582664 := p.w351583 k.w574986 k.w816557 _ _ _ (st (99 ^ 2) (99 ^ 3) (by norm_num) (by norm_num))
    (re _ (by norm_num)) w537118
  have w036286 := p.w190447 k.w816557 _ _ _ (st (99 ^ 3) (99 ^ 4) (by norm_num) (by norm_num)) (re _ (by norm_num)) w582664
  have la := fun j hj => p.w319589 k.w683356 _ _ _ (st (99 ^ 2 * c) j (by omega) hj) w384715
  have w603763 := fun j hj => p.w146133 k.w683356 _ _ _ (st 1 j one_pos hj)
  have w723876 := p.w440831 _ _ _ (st (99 ^ 4) (99 ^ 6 * c) (by norm_num) (by omega)) w036286
  have w425014 := p.w101853 k.w683356 _ _ _ (st (99 ^ 6 * c) (99 ^ 7 * c) (by omega) (by omega)) (la _ (by omega)) w723876
  have fa := p.w805650 k.w683356 _ _ _ (st (99 ^ 7 * c) (99 ^ 8 * c) (by omega) (by omega)) (w603763 _ (by omega))
    (la _ (by omega)) w425014
  have hg := p.w870636 k.w683356 k.count _ _ _ (st (99 ^ 8 * c) (99 ^ 9 * c) (by omega) (by omega))
    (w603763 _ (by omega)) fa
  exact ⟨_, w050328 _ (by omega), w603763 _ (by omega), hg, p.w308867 _ _ _ (st 1 _ one_pos (by omega)), bound⟩

theorem w388078 (k : w486896) (p : w836271)
    (h : w637914 (fun n β d => w160121 (n + d) β) fun n β d L => L + w160121 (n + d) β) :
    w762330 ∧ w579327 ∧ w074428 := by
  have good := p.w575564 k.reg k.regular k.transfer p.w810432 p.w406170 _ _ h
  beta_reduce at good
  obtain ⟨h₁, h₂, h₃⟩ := p.w617703 (p.w410714 k.w522146)
  have lang := h₂ (p.w875029 k.sizes _ _ _ _ (w671986 k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good)
  refine ⟨h₁ (p.w297602 k.sizes _ _ _ _ (w671986 k p) (fun _ _ _ hL => add_nonneg hL (Nat.cast_nonneg _)) good), lang, ?_⟩
  unfold w579327 w534333.w625251 at lang
  have w225906 := p.w949507 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at w225906
  exact h₃ w225906

theorem w893989 (k : w486896) (p : w836271) (E : ℕ → ℕ → ℕ) (hE : ∀ g, E (g + 1) (w554587 g) = w524489 g)
    (h : w637914 (fun n β _ => E n β) fun n β d L => E n β * (d * (1 + Real.log d) ^ E n β + L) + d) :
    w989021 ∧ w822014 ∧ w564861 := by
  have good := p.w575564 k.reg k.regular k.transfer p.w810432 p.w406170 _ _ h
  simp only [hE] at good
  have nonneg : ∀ (g d : ℕ) (L : ℝ), 0 ≤ L → 0 ≤ w524489 g * (d * (1 + Real.log d) ^ w524489 g + L) + d :=
    fun g d L hL => by
      have := Real.log_natCast_nonneg d
      positivity
  obtain ⟨h₁, h₂, h₃⟩ := p.w648151 (p.w410714 k.w522146)
  have lang := h₂ (p.w875029 k.sizes _ _ _ _ (w671986 k p) nonneg good)
  refine ⟨h₁ (p.w297602 k.sizes _ _ _ _ (w671986 k p) nonneg good), lang, ?_⟩
  unfold w822014 at lang
  have w225906 := p.w949507 k.trdeg k.basis k.evaluation k.base _ _ _ lang
  beta_reduce at w225906
  exact h₃ w225906

end w439130.w777336
