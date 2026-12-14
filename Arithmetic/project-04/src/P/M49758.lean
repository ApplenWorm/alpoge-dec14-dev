import P.M61470
import P.M85737
import P.M75970
import P.M82055
set_option autoImplicit false
noncomputable section
namespace w258468.w758792.C
open IntermediateField Set Filter
open w803620 (w387038 v021549)
open w258468.W (w873598 w231743 w563048)
open w955610 (Over)
open w740347.w196953.J (w707046)
open w740347.Val (Top)
open w258468.w329800.W (w381701 w911543 w095182 w159780)
open w258468.w949994.W (v784864)
open scoped Classical
section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Fintype σ] [DecidableEq σ] {h : σ → K} {D : σ → Derivation k K K}

theorem w667821 (w147498 : w258468.W.w108480) (w357546 : w387038 h D) (T : Finset K) (t0 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ w873598 k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := w147498
  obtain ⟨y, θ, tb, e⟩ := v418731 w357546
  obtain ⟨s, s1, s2⟩ := ((eventually_ge_atTop (Fintype.card σ + Module.finrank (adjoin k (range y)) K + T.card)).and
    ((eventually_all_finset (insert θ T)).2 fun τ _ => w293545 tb τ)).exists
  obtain ⟨Ξ, -, -, w321856⟩ := hc s _ k K y θ T ⟨by omega, tb, e, by omega, by omega, t0, s2⟩
  obtain ⟨A, β, g, -, m, c⟩ := w321856 O o
  exact ⟨A, β, _, m, w258468.w838288.W.w121142 c (Fintype.equivFin σ)⟩

theorem ext (w342257 : w258468.W.w560818) (w457624 : w258468.W.w296086) (w676138 : w803620.w846000) (fg : v021549 k K) (w357546 : w387038 h D) {T : Set K} {A : Finset K} {β x : K} (c : w873598 k T A β h)
    (hx : (∀ i a, w231743 k A a → w231743 k A (h i * D i a)) → ∀ i, ∃ (r : K) (e : ℕ), w231743 k A r ∧ h i * D i x = r * x ^ e) : w873598 k T (insert x A) β h := by
  obtain ⟨D', f', de⟩ := c.w107538
  obtain rfl : D = D' := (w676138 k K fg σ h w357546.tb).1.unique w357546 f'
  have up : ∀ {O : ValuationSubring K}, (∀ b ∈ insert x A, b ∈ O) → ∀ b ∈ A, b ∈ O := fun m b a => m b (Finset.mem_insert_of_mem a)
  have w005041 : ∀ i, h i ∈ insert x A := fun i => Finset.mem_insert_of_mem (c.mem.2.2 i)
  refine ⟨⟨Finset.mem_insert_of_mem c.mem.1, c.mem.2.1, w005041⟩, fun O o m => c.unit O o (up m), D, w357546, fun i => ⟨fun O o m => (de i).1 O o (up m),
    fun a ha => w342257 k K fg σ h D w357546 _ (v784864 w357546.tb w005041) _ fun O pa => ?_⟩⟩
  have o : Over k O := pa.2.elim fun _ a => a.elim fun _ d => w159780 d.1
  refine (w457624 k K fg σ _ O (h i • D i) pa).1 (Algebra.adjoin k (insert x (w381701 k A : Set K))) (fun b m => Algebra.subset_adjoin ((Finset.mem_insert.1 m).imp id w095182))
    (top_le_iff.1 ((w911543 w357546.tb c.mem.2.2).ge.trans (adjoin.mono _ _ _ fun a m => Algebra.subset_adjoin (.inr m)))) (w006465 _ o fun w m => ?_) a trivial (ha O o pa.1)
  rcases m with e | m
  · obtain ⟨r, n, p, q⟩ := hx (fun i => (de i).2) i
    rw [e, show (h i • D i) x = _ from q]
    exact ⟨pa.1 _ (Finset.mem_insert_self _ _), mul_mem (Algebra.subset_adjoin (.inr p)) (pow_mem (Algebra.subset_adjoin (.inl rfl)) n)⟩
  · exact ⟨m O o (up pa.1), Algebra.subset_adjoin (.inr ((de i).2 w m))⟩
end

theorem w562521 (w147498 : w258468.W.w108480) (w342257 : w258468.W.w560818) (w457624 : w258468.W.w296086) (w758666 : w258468.W.w300620) (w589918 : w803620.w831040) (w170514 : w258468.w786402) (w840570 : w803620.w931621) (w676138 : w803620.w846000) (d2 : w803620.w866873) : w258468.C.w786125 := by
  intro F K _ _ _ _ fg σ _ _ z D w357546 ι κ _ _ Θ b f m m0 w774703 H O o
  refine or_iff_not_imp_left.2 fun w086941 => ?_
  obtain ⟨_, ⟨j₁, rfl⟩, n1⟩ := not_subset.1 w086941
  have : Nonempty κ := ⟨j₁⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (f j)
  have v1 : 1 < O.valuation (f j) := (not_le.1 fun a => n1 ((O.valuation_le_one_iff _).1 a)).trans_le (hj j₁)
  have w085608 : f j ≠ 0 := fun e => by simp [e] at v1
  suffices s : ∃ (ε l : K) (h : σ → K), w707046 D h ≠ 0 ∧ Top O l ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ f j * Θ ^ m / (ε * (w707046 D h / ∏ a, h a)) ^ m ∈ O by
    obtain ⟨ε, l, h, w271445, t, e, g⟩ := s
    obtain ⟨B, hB⟩ := w747704 t (w426023 w271445)
    refine ⟨ε, l, h, B, w271445, t.1, (O.valuation_le_one_iff _).1 t.2.1.le, e, hB, fun a ha => w072617 w085608 ?_ g⟩
    rcases ha with rfl | ⟨i, rfl⟩
    exacts [O.valuation.map_one.trans_le v1.le, hj i]
  obtain ⟨_, -, tb, -⟩ := v418731 w357546
  obtain ⟨a, ta⟩ := w740347.Val.v305056 tb o fun e => n1 (e.ge trivial)
  obtain ⟨O₁, le, ne, w504903⟩ := ta.w387122
  have o₁ : Over F O₁ := fun c => le (o c)
  obtain ⟨y, -, w223984⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  obtain ⟨T, t0, t1, t2, w823203⟩ : ∃ T : Finset K, 0 ∉ T ∧ y ∈ T ∧ f j ∈ T ∧ ∀ i, b i = 0 ∨ b i ∈ T :=
    ⟨(insert y (insert (f j) (finite_range b).toFinset)).erase 0, Finset.notMem_erase _ _, Finset.mem_erase.2 ⟨fun e => w223984 (e ▸ O₁.zero_mem), Finset.mem_insert_self _ _⟩,
      Finset.mem_erase.2 ⟨w085608, by simp⟩, fun i => or_iff_not_imp_left.2 fun n => Finset.mem_erase.2 ⟨n, by simp⟩⟩
  obtain ⟨A, β, h, w636913, c⟩ := w667821 w147498 w357546 T t0 o
  obtain ⟨D', f', -⟩ := c.w107538
  have w271445 := ((w676138 F K fg σ h f'.tb).2 z D w357546).1
  have C := w758666 F K fg σ h D' f' T
  have P : ∀ A, w873598 F (T : Set K) A β h → (f j)⁻¹ ∈ A → ∀ U, w563048 F σ A U → f j * Θ ^ m / (w707046 D h / ∏ a, h a) ^ m ∈ U ∧
      ((∀ i, b i ∈ U) → U.valuation β < 1 → U.valuation (f j * Θ ^ m / (w707046 D h / ∏ a, h a) ^ m) < 1) := fun A c q U pa => by
    obtain ⟨w, i, d, -⟩ := pa.2
    have w726233 := (d2 F K fg σ U w i d).1
    obtain ⟨h1, h2⟩ := H U w726233 j ((w641148 w085608).1 (pa.1 _ q))
    rcases ((U.valuation_le_one_iff _).2 (pa.1 β c.mem.1)).eq_or_lt with e | l
    · exact ⟨flat w271445 (prod_mem fun i _ => pa.1 _ (c.mem.2.2 i)) (((w170514 F K fg σ z D w357546 U h w726233.2 (((C A β c).2 U pa).1 e)).2.1 _ _ _).1 (h2 fun i => (w823203 i).elim
        (fun e => e ▸ U.zero_mem) fun t => (U.valuation_le_one_iff _).1 (c.unit U w726233.2 pa.1 e _ (.inl t)).le)), fun _ l => (l.ne e).elim⟩
    · obtain ⟨π, un, p⟩ := v113605 fg w357546 w840570 w676138 d2 f' d (((C A β c).2 U pa).2 l)
      exact ⟨v036057 un.1 (p m _ (h1 π un)), fun r _ => (p m _ (h2 r)).trans_lt (pow_lt_one₀ zero_le un.2.1 m0.ne')⟩
  have G : ∀ A, w873598 F (T : Set K) A β h → (f j)⁻¹ ∈ A → w231743 F A (f j * Θ ^ m / (w707046 D h / ∏ a, h a) ^ m) := fun A c q =>
    w342257 F K fg σ z D w357546 A (v784864 f'.tb c.mem.2.2) _ fun U pa => (P A c q U pa).1
  have c1 := ext w342257 w457624 w676138 fg f' c (x := (f j)⁻¹) fun _ i => ⟨_, 1, (w381701 F A).neg_mem ((C A β c).1 i _ t2), (w246035 _ _ _).2⟩
  have m1 : ∀ x ∈ insert (f j)⁻¹ A, x ∈ O := Finset.forall_mem_insert _ _ _ |>.2 ⟨(w641148 w085608).2 v1.le, w636913⟩
  have w087246 := Finset.mem_insert_self (f j)⁻¹ A
  generalize insert (f j)⁻¹ A = A at c1 m1 w087246
  by_cases r : ∀ i, b i ∈ O₁
  swap
  · obtain ⟨i, r⟩ := not_forall.1 r
    refine ⟨1, (b i)⁻¹, h, w271445, w504903 _ (inv_ne_zero fun e => r (e ▸ O₁.zero_mem)) ?_, .inr ⟨rfl, i, (inv_inv _).symm⟩, by rw [one_mul]; exact G A c1 w087246 O o m1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun a => r ((O₁.valuation_le_one_iff _).1 a))
  have w586492 := mul_ne_zero w085608 (pow_ne_zero m w774703)
  have l : O₁.valuation (f j * Θ ^ m / (w707046 D h / ∏ a, h a) ^ m) < 1 := not_le.1 fun l => by
    have w400965 := div_ne_zero w586492 (pow_ne_zero m (div_ne_zero w271445 (Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => w426023 w271445 a)))
    have c2 := ext w342257 w457624 w676138 fg f' c1 fun d i => ⟨_, 2, (w381701 F A).neg_mem (d i _ (G A c1 w087246)), (w246035 _ _ _).1⟩
    have w915672 : ∀ S : Finset K, ↑S ⊆ range b → w873598 F (T : Set K) (S ∪ insert (f j * Θ ^ m / (w707046 D h / ∏ a, h a) ^ m)⁻¹ A) β h := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact c2
      | insert x S _ ih =>
        intro s
        rw [Finset.coe_insert, insert_subset_iff] at s
        obtain ⟨⟨i, rfl⟩, s⟩ := s
        rw [Finset.insert_union]
        refine ext w342257 w457624 w676138 fg f' (ih s) fun _ a => (w823203 i).elim (fun e => ⟨0, 0, (w381701 F _).zero_mem, by simp [e]⟩) fun t => ⟨_, 1, (C _ β (ih s)).1 a _ t, ?_⟩
        rw [pow_one, div_mul_cancel₀ _ (ne_of_mem_of_not_mem t t0)]
    have w905775 := w915672 _ (finite_range b).coe_toFinset.le
    have w258653 := Finset.forall_mem_union.2 ⟨fun x (a : x ∈ (finite_range b).toFinset) => ((finite_range b).mem_toFinset.1 a).elim fun i e => e ▸ r i,
      (Finset.forall_mem_insert _ _ (· ∈ O₁)).2 ⟨(w641148 w400965).2 l, fun x a => le (m1 x a)⟩⟩
    have u := (w641148 c.mem.2.1).1 (w342257 F K fg σ z D w357546 _ (v784864 f'.tb w905775.mem.2.2) β⁻¹ (fun U pa => (w641148 c.mem.2.1).2 (not_lt.1 fun v =>
      ((P _ w905775 (Finset.mem_union_right _ (Finset.mem_insert_of_mem w087246)) U pa).2 (fun i => pa.1 _ (Finset.mem_union_left _ ((finite_range b).mem_toFinset.2 ⟨i, rfl⟩))) v).not_ge
        ((w641148 w400965).1 (pa.1 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))))) O₁ o₁ w258653)
    exact w223984 ((O₁.valuation_le_one_iff _).1 (w905775.unit O₁ o₁ w258653 (((O₁.valuation_le_one_iff _).2 (w258653 _ w905775.mem.1)).antisymm u) y (.inl t1)).le)
  obtain ⟨ε, h, w271445, t, e⟩ := w542240 fg w357546 w589918 o le w504903 m0 w586492 (fun w726233 => (H O₁ w726233 j ((w641148 w085608).1 (le (m1 _ w087246)))).2 r) w271445 l
  exact ⟨ε, ε, h, w271445, t, .inl rfl, e⟩
end w258468.w758792.C
