import P.M61470
import P.M75970
import P.M09188
import P.M63506
set_option autoImplicit false

namespace w258468.w575609.C
open w803620 Set IntermediateField Filter
open w258468.w949994.W (v873229 w834566)
open w258468.P (w056814 v904517)
open w740347.w196953.J (w707046)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}

theorem w147498 (w156992 : w258468.W.w108480) (w499190 : w803620.w681056) (w357546 : w387038 z D) (T : Finset K) (t0 : 0 ∉ T) : ∃ Ξ : Finset K, w258468.W.w775528 k σ (T : Set K) Ξ := by
  classical
  obtain ⟨c, -, al⟩ := w156992
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  have f := w347363 w357546 e.symm
  obtain ⟨θ, top⟩ := v418731 f
  have w293545 : ∀ τ, ∀ᶠ s in atTop, w258468.W.w806956 k (z ∘ e.symm) s ![τ] := fun τ => by
    obtain ⟨d, d0, l, h⟩ := w499190 k K _ _ (z ∘ e.symm) ![τ] fun i => f.tb.isAlgebraic_field.1 _
    exact (eventually_ge_atTop l).mono fun s le => ⟨d, d0, fun O o => (h O o).trans (pow_le_pow_right' (w017923 _ O) le)⟩
  obtain ⟨s, ⟨w087246, w105579⟩, w358612, w862949, w343697⟩ := (((eventually_ge_atTop (Fintype.card σ)).and (eventually_ge_atTop (Module.finrank (adjoin k (range (z ∘ e.symm))) K))).and
    ((eventually_ge_atTop T.card).and ((w293545 θ).and ((eventually_all_finset T).2 fun τ _ => w293545 τ)))).exists
  obtain ⟨Ξ, -, -, w321856⟩ := al s _ k K (z ∘ e.symm) θ T ⟨w087246, f.tb, top, w105579, w358612, t0, fun τ m => by
    rcases (by simpa using m : τ = θ ∨ τ ∈ T) with rfl | q
    exacts [w862949, w343697 τ q]⟩
  refine ⟨Ξ, fun O o => ?_⟩
  obtain ⟨A, β, h, a, b, ⟨c1, c2, w915672⟩, u, w475032, w941228, d⟩ := w321856 O o
  exact ⟨A, β, h ∘ e, a, b, ⟨c1, c2, fun i => w915672 _⟩, fun O o m q τ w => u O o m q τ (Or.imp_right (fun ⟨i, y⟩ => ⟨e i, y⟩) w), w475032 ∘ e, w347363 w941228 e, fun i => d _⟩

theorem v233583 (w457624 : w258468.W.w296086) (w758666 : w258468.W.w300620) (w102785 : w803620.w866873) (w840570 : w803620.w931621) (w676138 : w803620.w846000) (w357546 : w387038 z D) {T : Set K} {A A' : Finset K} {β : K} {h : σ → K} (w130284 : w258468.W.w873598 k T A β h)
    (s1' : A ⊆ A') (s2' : ∀ c ∈ A', c ∈ A ∨ c ∈ T ∨ c = 0) {O : ValuationSubring K} (pa : w258468.W.w563048 k σ A' O) {π g : K} (un : w369767 O π) {m : ℕ} :
    (O.valuation β = 1 → w588642 D O m g 1 → g * ((∏ j, h j) / w707046 D h) ^ m ∈ O) ∧
      (O.valuation β < 1 → ∀ r ≤ m, w588642 D O m (g * π ^ (m - r)) 1 → O.valuation (g * ((∏ j, h j) / w707046 D h) ^ m) ≤ O.valuation π ^ r) := by
  obtain ⟨w475032, w941228, w396367⟩ := w130284.w107538
  obtain ⟨w847787, w513829⟩ := (w676138 k K w357546.fg σ h w941228.tb).2 z D w357546
  have st := fun i => w457624 k K w357546.fg σ A' O (h i • w475032 i) pa
  obtain ⟨a1, u, i, du, -⟩ := pa
  obtain ⟨w726233, -, -, w485701, -⟩ := w102785 k K w357546.fg σ O u i du
  obtain ⟨R, r1, r2, w080042⟩ : ∃ R : Subalgebra k K, (∀ b ∈ A', b ∈ R) ∧ adjoin k (R : Set K) = ⊤ ∧ ∀ i, ∀ a ∈ R, a ∈ O ∧ (h i • w475032 i) a ∈ R := by
    have l : ∀ a, w258468.W.w231743 k A a → a ∈ Algebra.adjoin k ({a | w258468.W.w231743 k A a} ∪ (A' : Set K)) := fun a m => Algebra.subset_adjoin (.inl m)
    refine ⟨Algebra.adjoin k ({a | w258468.W.w231743 k A a} ∪ (A' : Set K)), fun b m => Algebra.subset_adjoin (.inr m),
      top_unique ((w329800.W.w911543 w941228.tb w130284.mem.2.2).ge.trans (adjoin.mono k _ _ l)), fun i a m => ?_⟩
    induction m using Algebra.adjoin_induction with
    | mem a m =>
      rcases m with m | m
      · exact ⟨m O w726233.2 fun b q => a1 b (s1' q), l _ ((w396367 i).2 a m)⟩
      refine ⟨a1 a m, ?_⟩
      rcases eq_or_ne a 0 with rfl | a0
      · rw [map_zero]
        exact zero_mem _
      refine (s2' a m).elim (fun q => l _ ((w396367 i).2 a fun O _ w => w a q)) fun q => ?_
      rw [← div_mul_cancel₀ ((h i • w475032 i) a) a0]
      exact mul_mem (l _ ((w758666 k K w357546.fg σ h w475032 w941228 T A β w130284).1 i a (q.resolve_right a0))) (Algebra.subset_adjoin (.inr m))
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact ⟨w726233.2 c, zero_mem _⟩
    | add a b _ _ p q =>
      rw [map_add]
      exact ⟨add_mem p.1 q.1, add_mem p.2 q.2⟩
    | mul a b w845128 w841755 p q =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_mem p.1 q.1, add_mem (mul_mem w845128 q.2) (mul_mem w841755 p.2)⟩
  refine ⟨fun _ ⟨w, w090870, hw⟩ => ?_, fun e r l a => ?_⟩
  · rw [w513829 w475032 w941228 w] at hw
    have := v873229 (N := 1) w847787 one_ne_zero hw (w834566 O _ h (fun _ => 1) i (fun _ => one_mem _) fun a b =>
      ((O.valuation_le_one_iff _).2 ((st a).1 R r1 r2 (w080042 a) _ trivial (w090870 b))).trans_eq (map_one _).symm) (pow_one _).le
    rwa [pow_one, one_pow, div_one] at this
  · have hw := ((w840570 k K w357546.fg σ z D w357546 O w726233).2.1 _ i m _ 1 (w485701 π un) (by rwa [Function.update_self])).1 a
    rw [w513829 w475032 w941228] at hw
    exact v745273 l un.1 (v873229 w847787 un.1 hw ((w834566 O _ h _ i (w102785 k K w357546.fg σ O _ i (w485701 π un)).2.1 fun a b => (st a).2 β w130284.mem.2.1 e
      (fun c q => (w080042 a _ (w080042 a c (r1 c q)).2).1) ((w396367 a).1 O w726233.2 fun b q => a1 b (s1' q)) _).trans_eq (by rw [Function.update_self])) (pow_one _).le)

theorem w654679 (w156992 : w258468.W.w108480) (w342257 : w258468.W.w560818) (w457624 : w258468.W.w296086) (w758666 : w258468.W.w300620) (w725579 : w258468.P.w916509) (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w420516 : w803620.w494866) (w840570 : w803620.w931621) (w499190 : w803620.w681056) :
    w258468.C.w455496 := by
  intro k K _ _ _ _ fg σ _ _ z D w357546 ι _ b μ w ⟨T₀, h₀⟩ hμ
  classical
  have m1 : ∀ O : ValuationSubring K, (∀ i, b i ∈ O) → 0 < μ O ∧ μ O ≤ w := fun O o => by
    have := hμ O
    rwa [ite_eq_left o] at this
  have w066881 : ∀ O : ValuationSubring K, (¬ ∀ i, b i ∈ O) → μ O = 0 := fun O o => by
    have := hμ O
    rwa [ite_eq_right o] at this
  obtain ⟨B, hB⟩ : ∃ B : Finset K, ∀ c, c ∈ B ↔ c ∈ range b := ⟨_, fun c => (finite_range b).mem_toFinset⟩
  obtain ⟨Ξ, w321856⟩ := w147498 w156992 w499190 w357546 ((T₀ ∪ B).erase 0) (Finset.notMem_erase _ _)
  obtain ⟨N, w314287, hN⟩ := w375114 (σ := σ) w676138 w102785 w420516 fg (Ξ ∪ B).finite_toSet
  obtain ⟨W, w213160, w247127, w187560⟩ : ∃ W : Set K, W.Finite ∧ (∀ c ∈ Ξ ∪ B, c ∈ W) ∧ ∀ a ∈ Ξ, ∀ c ∈ Ξ, ∀ p ≤ N * w * N, ∀ q ≤ N * w * N, a ^ p / c ^ q ∈ W :=
    have f := Ξ.finite_toSet.image2 (fun (a : K) (p : ℕ) => a ^ p) (finite_Iic (N * w * N))
    ⟨_, (Ξ ∪ B).finite_toSet.union (f.image2 (· / ·) f), fun c m => .inl m, fun a u c v p l q l' => .inr ⟨_, ⟨a, u, p, l, rfl⟩, _, ⟨c, v, q, l', rfl⟩, rfl⟩⟩
  obtain ⟨x, -, -, ch⟩ := w332925.W.v347419 (Subtype.val : w213160.toFinset → K)
  refine ⟨_, x, {O | ∃ (u : σ → K) (i : σ), w220459 k O u i ∧ ∀ j ≠ i, u j ∈ W}, fun O ⟨u, i, d, q⟩ => (ch O).imp fun c e => ⟨e.1, e.2.1, u, i, d, fun j n =>
    e.2.2 _ ⟨⟨_, w213160.mem_toFinset.2 (q j n)⟩, rfl⟩ ((w102785 k K fg σ O u i d).2.1 j)⟩, (finite_iUnion fun i : {i // b i ≠ 0} => w733844 (σ := σ) w676138 w102785 w420516 fg w213160 (inv_ne_zero i.2)).subset
      fun O o => ?_, fun m g H => Submodule.subset_span fun O w726233 π un => ?_⟩
  · obtain ⟨i, n⟩ := not_forall.1 fun q : ∀ i, b i ∈ O => (m1 O q).1.ne' o.2
    refine mem_iUnion.2 ⟨⟨i, fun q => n (by rw [q]; exact zero_mem _)⟩, ?_, o.1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 n))
  obtain ⟨A, β, h, w852789, w654381, w130284⟩ := w321856 O w726233.2
  replace w852789 := Finset.coe_subset.1 w852789
  obtain ⟨w745446, w564077, hA⟩ := w130284.mem
  obtain ⟨w475032, w941228, -⟩ := w130284.w107538
  have h0 : ∀ j, h j ≠ 0 := w941228.tb.1.ne_zero
  have loc : ∀ A' : Finset K, A ⊆ A' → A' ⊆ A ∪ B → ∀ O', w258468.W.w563048 k σ A' O' → ∃ π', w369767 O' π' ∧ (∀ a ∈ A, a ≠ 0 → O'.valuation π' ^ N ≤ O'.valuation a) ∧
      ((O'.valuation β = 1 ∧ (∀ j, O'.valuation (h j) = 1) ∧ g * ((∏ j, h j) / w707046 D h) ^ m ∈ O') ∨
        O'.valuation β < 1 ∧ O'.valuation (g * ((∏ j, h j) / w707046 D h) ^ m) ≤ O'.valuation π' ^ (m ⌈/⌉ μ O')) := fun A' s1' s2' O' pa => by
    have w219224 := fun π' u => v233583 w457624 w758666 w102785 w840570 w676138 w357546 w130284 s1' (fun c q => (Finset.mem_union.1 (s2' q)).imp_right fun q => or_iff_not_imp_right.2 fun n =>
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_right _ q⟩)) pa (π := π') (g := g) u (m := m)
    obtain ⟨a1, u, i, du, w871664⟩ := pa
    have w917797 := fun j n => Finset.union_subset_union w852789 (Finset.Subset.refl B) (s2' (w871664 j n))
    obtain ⟨w056132, -, ⟨π', w316179⟩, -⟩ := w102785 k K fg σ O' u i du
    have am := H O' ⟨u, i, du, fun j n => w247127 _ (w917797 j n)⟩ π' w316179
    refine ⟨π', w316179, fun a q a0 => hN a (Finset.mem_coe.2 (Finset.mem_union_left _ (w852789 q))) a0 O' u i π' du w917797 w316179,
      ((O'.valuation_le_one_iff β).2 (a1 β (s1' w745446))).eq_or_lt.imp (fun e => ?_) fun e => ⟨e, (w219224 π' w316179).2 e _ (w001413.P.w189195 _ _) am⟩⟩
    have w951289 := w130284.unit O' w056132.2 (fun c q => a1 c (s1' q)) e
    rw [h₀ O' w056132 fun t q => (eq_or_ne t 0).elim (fun n => by rw [n]; exact zero_mem _) fun n => (O'.valuation_le_one_iff t).1
      (w951289 t (.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_left _ q⟩)))).le, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at am
    exact ⟨e, fun j => w951289 _ (.inr ⟨j, rfl⟩), (w219224 π' w316179).1 e am⟩
  obtain ⟨l1, w079641⟩ := w725579 k K fg σ z D w357546 μ O h w475032 m g 1 w726233 w941228 (fun j => w654381 _ (hA j)) one_ne_zero
  rw [div_one, map_one] at l1 w079641
  generalize g * ((∏ j, h j) / w707046 D h) ^ m = G at loc l1 w079641
  have w167957 : G ∈ O := w342257 k K fg σ z D w357546 A (w949994.W.v784864 w941228.tb hA) G (fun O' pa => (loc A subset_rfl Finset.subset_union_left O' pa).elim fun π' q => q.2.2.elim (fun e => e.2.2)
    fun e => (O'.valuation_le_one_iff G).1 (e.2.trans (pow_le_one₀ zero_le q.1.2.1.le))) O w726233.2 w654381
  refine (Classical.em (v904517 k O h)).elim (fun lp => ?_) fun n => l1 n w167957 π un
  refine (Classical.em (∀ i, b i ∈ O)).elim (fun w635820 => ?_) fun n => (w079641 lp).2.2 ⟨w167957, fun _ => by rw [w066881 O n, ceilDiv_zero]; exact Nat.zero_le _⟩ π un
  have w983981 : ∀ O', w258468.W.w563048 k σ (A ∪ B) O' → G ^ (N * w) / β ^ m ∈ O' ∧ ∀ j, β ^ N / h j ∈ O' := fun O' pa => by
    obtain ⟨π', w316179, w557745, q⟩ := loc _ Finset.subset_union_left subset_rfl O' pa
    have mm := m1 O' fun i => pa.1 _ (Finset.mem_union_right _ ((hB _).2 ⟨i, rfl⟩))
    simp only [w949994.W.w269440 (pow_ne_zero m w564077), w949994.W.w269440 (h0 _), map_pow]
    rcases q with ⟨e, e', e''⟩ | ⟨e, e'⟩
    · exact ⟨(pow_le_one₀ zero_le ((O'.valuation_le_one_iff G).2 e'')).trans_eq (by rw [e, one_pow]), fun j => le_of_eq (by rw [e, e', one_pow])⟩
    · exact ⟨((pow_le_pow_left₀ zero_le e' _).trans_eq (pow_mul _ _ _).symm).trans ((pow_le_pow_of_le_one zero_le w316179.2.1.le (w364621 mm.1 mm.2 N)).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ zero_le (w557745 β w745446 w564077) m))), fun j => (pow_le_pow_left₀ zero_le (w316179.2.2 β e) N).trans (w557745 _ (hA j) (h0 j))⟩
  have I := fun a q => w342257 k K fg σ z D w357546 (A ∪ B) (w949994.W.v784864 w941228.tb fun j => Finset.mem_coe.2 (Finset.mem_union_left _ (hA j))) a q O w726233.2 fun c q =>
    (Finset.mem_union.1 q).elim (w654381 c) fun q => ((hB c).1 q).elim fun i e => e ▸ w635820 i
  have w674330 := (w949994.W.w269440 (pow_ne_zero m w564077)).1 (I _ fun O' pa => (w983981 O' pa).1)
  have w399631 := fun j => (w949994.W.w269440 (h0 j)).1 (I _ fun O' pa => (w983981 O' pa).2 j)
  simp only [map_pow] at w674330 w399631
  rcases le_total (O.valuation β) (O.valuation π ^ (N * w)) with q | q
  · refine (w079641 lp).2.2 ⟨w167957, fun w400965 => (w001413.P.w189195 _ _).trans ((w414643 w726233.1 un w167957 w400965 m).1 (le_of_pow_le_pow_left₀
      (mul_ne_zero w314287 ((m1 O w635820).1.trans_le (m1 O w635820).2).ne') zero_le ?_))⟩ π un
    exact w674330.trans ((pow_le_pow_left₀ zero_le q m).trans_eq (pow_right_comm _ _ _))
  obtain ⟨i, y, w738747, -, r⟩ := lp
  have ol := fun j => (w414643 w726233.1 un (w654381 _ (hA j)) (h0 j) (N * w * N)).2 ((pow_mul _ _ _).trans_le ((pow_le_pow_left₀ zero_le q N).trans (w399631 j)))
  exact H O ⟨y, i, w738747, fun j n => Set.mem_of_eq_of_mem (r j n) (w187560 _ (w852789 (hA j)) _ (w852789 (hA i)) _ (ol i) _ (ol j))⟩ π un

end w258468.w575609.C
