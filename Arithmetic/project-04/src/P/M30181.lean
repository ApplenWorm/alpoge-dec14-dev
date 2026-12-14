import P.M33989
import P.M50957
set_option autoImplicit false
namespace w258468.w949994.W
open w258468.W w803620 Set
open w740347.w196953.J (w707046)

theorem w191708 (w342257 : w258468.W.w560818) (w758666 : w258468.W.w300620) (w059429 : w258468.W.w943397) (log : w258468.W.w938007) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (w840570 : w803620.w931621) (w676138 : w803620.w846000) : w258468.W.w342439 := by
  intro k K _ _ _ _ fg σ _ _ z D w357546 ι _ ξ top s m g one rel w321856 H
  refine w106561.2 fun O hO => ?_
  have s0 : s ≠ 0 := v585129 (rel 1 (by omega) ![1] fun i => by rw [Matrix.cons_val_fin_one]; exact Submodule.subset_span one)
  have w314287 : s * s ≠ 0 := mul_ne_zero s0 s0
  obtain ⟨A, β, h, w397484, w654381, w130284⟩ := w321856 O hO.2
  obtain ⟨w745446, w564077, hA⟩ := w130284.mem
  obtain ⟨w475032, w941228, -⟩ := w130284.w107538
  obtain ⟨w847787, w513829⟩ := (w676138 k K fg σ h w941228.tb).2 z D w357546
  have h0 : ∀ j, h j ≠ 0 := w941228.tb.1.ne_zero
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have key : ∀ O', w563048 k σ A O' → (g * ((∏ j, h j) / w707046 D h) ^ m) ^ (s * s) / β ^ m ∈ O' ∧ ∀ j, β ^ (s * s) / h j ∈ O' := fun O' pa => by
    obtain ⟨c1, c2⟩ := (w758666 k K fg σ h w475032 w941228 ∅ A β w130284).2 O' pa
    obtain ⟨a1, u, i, du, w871664⟩ := pa
    obtain ⟨w726233, w736026, ⟨π, un⟩, w485701, -⟩ := w102785 k K fg σ O' u i du
    rcases ((O'.valuation_le_one_iff β).2 (a1 β w745446)).eq_or_lt with e | e
    · obtain ⟨w, w090870, hw⟩ := H O' u h i du (.inl ⟨fun j n => w397484 (w871664 j n), range_subset_iff.2 fun j => w397484 (hA j), c1 e⟩)
      obtain ⟨-, D', f', w374330⟩ := c1 e
      rw [w513829 D' f' w] at hw
      refine ⟨v873229 (t := 1) w847787 w564077 hw ((O'.valuation_le_one_iff _).2 (mul_mem (prod_mem fun j _ => a1 _ (hA j)) ((O'.valuation_le_one_iff _).1
        ((w803168 O' _ (fun _ => 1) fun a b => (O'.valuation_le_one_iff _).2 (w374330 a _ trivial (w090870 b))).trans_eq Finset.prod_const_one)))) (by rw [one_pow, e]), fun j => ?_⟩
      rw [w269440 (h0 j), map_pow, e, one_pow, w130284.unit O' w726233.2 a1 e _ (.inr ⟨j, rfl⟩)]
    · have w738747 : w220459 k O' (Function.update u i β) i := w215508 w726233.2 du.1 w736026 du.2.2 w564077 e
      have w040313 : ∀ j, Function.update u i β j ∈ range ξ := fun j => by
        by_cases q : j = i
        · rw [q, Function.update_self]
          exact w397484 w745446
        · rw [Function.update_of_ne q]
          exact w397484 (w871664 j q)
      have w557745 : ∀ a ∈ A, a ≠ 0 → O'.valuation π ^ (s * s) ≤ O'.valuation a := fun a m a0 => by
        obtain ⟨l, rfl⟩ := w397484 m
        exact ((w059429 k K fg σ z D w357546 ι ξ top s _ i one rel (range_subset_iff.2 w040313)).2 O' π w738747 un).2.1 l a0
      have w809962 := H O' _ h i w738747 (.inr fun j => by
        obtain ⟨a, w986238⟩ := w040313 j
        exact ⟨a, a, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, w986238]⟩)
      have hw := ((w840570 k K fg σ z D w357546 O' w726233).2.1 _ i m g 1 (w485701 π un) (by rwa [Function.update_self])).1 w809962
      rw [w513829 w475032 w941228] at hw
      refine ⟨v873229 w847787 w564077 hw ((w834566 O' _ h _ i (w102785 k K fg σ O' _ i (w485701 π un)).2.1 fun a b => c2 e a _).trans_eq (by rw [Function.update_self])) (w557745 β w745446 w564077), fun j => ?_⟩
      rw [w269440 (h0 j), map_pow]
      exact (pow_le_pow_left₀ zero_le (un.2.2 β e) _).trans (w557745 _ (hA j) (h0 j))
  have w674330 := w342257 k K fg σ z D w357546 A (v784864 w941228.tb hA) _ (fun O' pa => (key O' pa).1) O hO.2 w654381
  have w399631 := fun j => (w269440 (h0 j)).1 (w342257 k K fg σ z D w357546 A (v784864 w941228.tb hA) _ (fun O' pa => (key O' pa).2 j) O hO.2 w654381)
  have w747348 := (O.valuation_le_one_iff β).2 (w654381 β w745446)
  rcases w824676 k K fg σ z D w357546 O hO with a | ⟨v, i, w118471, un⟩
  · obtain ⟨w, w090870, hw⟩ := a (w707046 D h / ∏ j, h j)
    refine ⟨w, w090870, v310244 (t := 1) w847787 P0 w564077 w314287 w674330 (by rwa [one_pow]) ?_⟩
    rwa [one_mul, pow_one, map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 P0), ← map_mul, ← mul_one (O.valuation (w707046 D h))] at hw
  obtain ⟨-, w370381, -, -, w531433, -⟩ := w102785 k K fg σ O v i w118471
  rcases le_total (O.valuation β) (O.valuation (v i) ^ (s * s)) with q | q
  · obtain ⟨⟨w385141, w600593, -⟩, r⟩ := w676138 k K fg σ v w118471.1
    refine ⟨v, w370381, v310244 w847787 P0 w564077 w314287 w674330 q ?_⟩
    rw [(r z D w357546).2 w385141 w600593 h, map_mul, map_mul, mul_assoc, ← map_mul, map_prod]
    exact mul_le_mul_right (w531433 w385141 w600593 h).1 _
  rcases log k K fg σ z D w357546 O v h i (s ^ 4) w118471 un (fun j => ⟨w654381 _ (hA j), by
    rw [show s ^ 4 = s * s * (s * s) by ring, pow_mul]
    exact (pow_le_pow_left₀ zero_le q _).trans ((map_pow _ _ _).ge.trans (w399631 j))⟩) with a | ⟨i₀, y, w738747, e, r⟩
  · exact ⟨v, w370381, v310244 (t := 1) w847787 P0 w564077 w314287 w674330 (by rwa [one_pow]) (by rwa [mul_one])⟩
  refine H O y h i₀ w738747 (.inr fun j => ?_)
  obtain ⟨a, w986238⟩ := w397484 (hA j)
  obtain ⟨b, w779527⟩ := w397484 (hA i₀)
  by_cases c : j = i₀
  · exact ⟨b, b, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, w779527, c, e]⟩
  · exact ⟨a, b, by rw [w986238, w779527]; exact r j c⟩

end w258468.w949994.W
