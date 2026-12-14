import P.M14349

namespace w439130.w559789
open w439130.w469703 Classical

theorem w339646 : w943127 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hM K F _ _ _ _ _ D u s - B hB C ⟨-, ty⟩ ⟨x0, h0⟩ k hk hd
  have := C.finite
  have sub : ∀ δ q, w982453 D δ u ⊆ w606219 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, w198150 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.w928708 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, w702175 (C.S x).w579066 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (w957148 _).1 (C.S x).w121116 h.1
  choose q0 hq using hq
  have low := fun x => (w361507 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.v680926 s hB x).some).1
  have out := C.w946033 (fun x => ¬ w381277 D (C.S x).w579066 u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have z : w381277 D ((C.S e.1).w e.2) u :=
      ⟨i, (w811939 s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (w593884 s.ne _ e'.2 _ hi)⟩
    by_cases o : w831674 (C.S e.1).w579066 u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1 _ z
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1 _ z) h0
  obtain ⟨x, m, least⟩ := Set.exists_min_image {x | w492574 u (C.S x)} C.height (Set.toFinite _) (C.w727026 s hB)
  obtain ⟨n, w271445, hn, mv⟩ := id m
  set S := C.S x
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have no : ¬ w831674 S.w579066 u := fun o => mv (-1) <| by
    rw [show u w271445 / u n - algebraMap K F (-1) = (u w271445 + u n) / u n by simp; field_simp [s.ne n], map_div₀,
      div_lt_one₀ (pos _ (s.ne n)), hn]
    exact o _ _
  have eq := ((hO K F D u s _ _ _ (bs x) (hq x) (C.frob x) (low x) (out x) no).2 (ty x).1).2 m
  obtain ⟨d0⟩ := C.v680926 s hB x
  set b := u 0 + u 3
  have w277002 : b ≠ 0 := s.off 0 3 (by decide)
  have w779527 : ∀ i j, i ≠ j → S.w579066 (u i + u j) = S.w579066 b := fun i j h =>
    le_antisymm (v895175.w758913 S d0 (eq d0 i j 0 3 h (by decide)).le) (v895175.w758913 S d0 (eq d0 i j 0 3 h (by decide)).ge)
  have w263080 : ∀ i, S.w579066 (u i + u i) < S.w579066 (u n) := fun i => by
    rw [← two_mul, map_mul]
    exact (mul_lt_of_lt_one_left (pos _ (s.ne i)) (w957148 S).1).trans_le (w312799.1 hn i)
  have nb : S.w579066 (u n) = S.w579066 b := by
    refine le_antisymm ?_ (S.w579066.map_add_le (w312799.1 hn 0) (w312799.1 hn 3))
    by_contra c
    refine no fun i j => hn ▸ ?_
    rcases eq_or_ne i j with rfl | h
    exacts [w263080 i, w779527 i j h ▸ not_le.1 c]
  have w891295 : ∀ a, S.w579066 (a / b) < 1 ↔ S.w579066 a < S.w579066 b := fun a => by rw [map_div₀, div_lt_one₀ (pos _ w277002)]
  have w389279 : ∀ i, S.w579066 (u i / b) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (pos _ w277002), ← nb]; exact w312799.1 hn i
  have hc : ∀ i, ∃ c : K, S.w579066 ((u i + u 3) / b - algebraMap K F c) < 1 := fun i => by
    rcases eq_or_ne i 3 with rfl | h
    · exact ⟨0, by rw [map_zero, sub_zero, w891295, ← nb]; exact w263080 3⟩
    · exact S.regular _ fun d => by rw [map_div₀, eq d i 3 0 3 h (by decide), div_self (pos _ w277002).ne']
  choose c hc using hc
  have hc' : ∀ i, S.w579066 (u 3 / b - algebraMap K F (c i) - -(u i / b)) < 1 := fun i => by
    convert hc i using 2; ring
  have w597550 : ∀ a : K, ¬ S.w579066 (u 3 / b - algebraMap K F a) < 1 := fun a ha => by
    have v : ∀ i, S.w579066 (u i / b - algebraMap K F (c i - a)) < 1 := fun i => by
      convert S.w579066.map_sub_lt (hc' i) ha using 2; rw [map_sub]; ring
    have un : S.w579066 (u n / b) = 1 := by rw [map_div₀, nb, div_self (pos _ w277002).ne']
    have cn : S.w579066 (algebraMap K F (c n - a)) = 1 := by
      rw [← un]; exact S.w579066.map_eq_of_sub_lt (by rw [un, Valuation.map_sub_swap]; exact v n)
    have c0 : algebraMap K F (c n - a) ≠ 0 := fun z => by simp [z] at cn
    refine mv ((c w271445 - a) / (c n - a)) ?_
    have e : u w271445 / u n - algebraMap K F ((c w271445 - a) / (c n - a)) = ((u w271445 / b - algebraMap K F (c w271445 - a)) * (u n / b) -
        (u n / b - algebraMap K F (c n - a)) * (u w271445 / b)) / (u n / b * algebraMap K F (c n - a)) := by
      rw [map_div₀]; field_simp [s.ne n]; ring
    rw [e, map_div₀, map_mul, un, cn, mul_one, div_one]
    refine S.w579066.map_sub_lt ?_ ?_ <;> rw [map_mul] <;> exact (mul_le_of_le_one_right' (w389279 _)).trans_lt (v _)
  have c1 : ∀ i, S.w579066 (algebraMap K F (c i)) ≤ 1 := fun i => by
    have := S.w579066.map_sub_le (S.w579066.map_add_le (w389279 i) (w389279 3)) (hc i).le
    rwa [← add_div, sub_sub_cancel] at this
  have key := hM K F D u s S (C.w336717 x) (u 3 / b) 4 c k 1 (C.w928708 x)
    (le_antisymm (w389279 3) (by simpa using w597550 0)) w597550 hk.1 odd_one (fun i => ⟨c1 i, fun j h => ?_⟩) (by norm_num)
    (fun d hd' => ⟨fun _ => by simp, fun i hi => ?_⟩)
  · have := hk.2.1; norm_num at key this; linarith
  · have one : S.w579066 ((u i + u j) / b) = 1 := by rw [map_div₀, w779527 i j h, div_self (pos _ w277002).ne']
    rw [← one]
    refine S.w579066.map_eq_of_sub_lt ?_
    rw [one]
    convert S.w579066.map_sub_lt (S.w579066.map_sub_lt (hc j) (hc i)) ((w891295 _).2 (nb ▸ w263080 j)) using 2
    simp; ring
  · have one : S.w579066 (u 3 / b - algebraMap K F (c i)) = 1 :=
      le_antisymm (S.w579066.map_sub_le (w389279 3) (c1 i)) (not_lt.1 (w597550 _))
    have e1 : S.w d (u i / b) = S.w d (u 3 / b - algebraMap K F (c i)) := by
      rw [← Valuation.map_neg]
      exact (S.w d).map_eq_of_sub_lt (v895175.w101069 S d (by rw [one, Valuation.map_sub_swap]; exact hc' i))
    have w942729 : S.w d (u i) < S.w d b := by
      rw [← div_lt_one₀ (pos _ w277002), ← map_div₀, w589295 (pos _ (div_ne_zero (s.ne i) w277002)).ne' one_ne_zero, e1, S.size, one,
        w291038]
      exact .inr ⟨rfl, hi⟩
    have w163234 : ∀ j, j ≠ i → S.w d (u j) = S.w d b := fun j h => by
      rw [← eq d j i 0 3 h (by decide)] at w942729 ⊢
      exact (S.w d).map_eq_of_sub_lt (by simpa using w942729)
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← e1, map_div₀, ← w163234 j hj, ← map_div₀]
    have m := fun δ a => w026877 (M := 200) (by norm_num) (w439672 one_pos (w009693 D δ u a))
    refine C.v375454 (u i / u j) (fun δ q => sub δ q (w467370 (by norm_num) (w009693 D δ u i) (w009693 D δ u j)
      (s.ne j))) _ (fun e => (C.S e.1).w e.2 (u j) = n746359 ((C.S e.1).w e.2) u ∧ C.height e.1 ≤ C.height x)
      (fun e e' he lt p a => ?_) (fun e p => (C.kinds e.1 e.2).imp_right ?_) x d hd' ⟨w312799.2 fun a => ?_, le_rfl⟩
    · obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      exact ⟨w612662 s.ne _ (fun mm => absurd (least _ mm) (not_le.2 (lt.trans_le p.2))) (w312799.2 fun r => v895175.w758913 _ e'.2
        ((w479188 (fun g hg => (t g (sub _ _ hg)).2.2) (m _ r) (m _ j)).1 (w312799.1 p.1 r))) a, lt.le.trans p.2⟩
    · rw [w752792 (s.ne i) (s.ne j)]
      rintro (h | h)
      · simp [w415002 h (hB (.inl ⟨i, rfl⟩)), w415002 h (hB (.inl ⟨j, rfl⟩))]
      · rw [p.1]; exact hd e.1 e.2 h i
    · rcases eq_or_ne a i with rfl | h
      exacts [(w942729.trans_eq (w163234 j hj).symm).le, ((w163234 a h).trans (w163234 j hj).symm).le]

end w439130.w559789
