import P.M23639
import P.M02490

noncomputable section
namespace w439130.w165290.w013338
open Classical w439130.w469703 w439130.w057554 w439130.w559789 Equiv

section
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
  {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {L Θ : Γ} {d : S.Dir} {q : F → F} {T : Set F}
  {v : Valuation F Γ}
local notation "ι" => algebraMap K F

theorem w076362 (hY : w938812) (s : w559789.w897359 D u) (hC : w030724 K F) (hA : w985607 K u fun _ e => e = 0 ∨ 7 ≤ e)
    (hn : w582286 u S L Θ) (E : w222322 S q T d v) (hx : v013067 D (S.δ d) u ⊆ T) (w975152 : ∀ i j, u i / u j ∈ T) :
    (∀ m c, (S.w d (v157470 u m 0) = S.w d (v157470 u m 1) → v ((w802905 D (v157470 u m) + ι c) ^ 7) ≤ 1) ∧
      (w915899 (S.w d) (v157470 u m) → v (w255345 D (v157470 u m) (ι c)) ≤ 1) ∧ (S.w d (v157470 u m 0) < S.w d (v157470 u m 1) →
        v (v071449 D (v157470 u m) (ι c)) ≤ 1 ∧ (v (v071449 D (v157470 u m) (ι c)) = 1 → ∀ i, v121985 v u i = 0 ∨ v121985 v u i = 8) ∧
        (w875373 (S.w d (v157470 u m 0 / v157470 u m 1)) = 8 → lam D (v157470 u m) ∈ T →
          v (w065886 D (v157470 u m) 1 - w485201 D (v157470 u m) (ι c) - w214124 D (v157470 u m)) < v (w214124 D (v157470 u m))))) ∧
    ((¬ ∃ m, S.w d (v157470 u m 0) < S.w d (v157470 u m 1)) → v (w284578 D u) ≤ 1 ∧ ∀ i, v121985 v u i = 0) := by
  obtain ⟨w573381, ⟨t, ht⟩, h3, h4, w345994⟩ := E
  have hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring := fun g hg => by simpa using w846310 w573381 h3 1 g hg
  have w445233 := hY K F D u s S L Θ hn hA d q ⟨v, w573381, ⟨t, ht⟩, h3, h4, fun g hg => w345994 g (hx hg)⟩
  have O := hn.2.2.2.2.2.2 d
  have z := w826661 s O.2.1
  have un : ∀ i j, w875373 (S.w d (u i / u j)) = 0 → v (u i / u j) = 1 := fun i j h =>
    w827733 w573381 (div_ne_zero (s.ne i) (s.ne j)) ((w345994 _ (w975152 i j)).1.symm.trans h)
  have w316179 : ∀ i j, S.w d (u i) = S.w d (u j) → v (u i / u j) = 1 := fun i j h =>
    un i j (by rw [w177947 (s.ne j) h, w291038])
  have w628036 : ∀ p, (∀ i, v (u i / u p) ≤ 1) → ∀ i, v121985 v u i = w875373 (v (u i / u p)) := fun p h i => by
    rw [w559789.v121985, ← w312799.2 fun j => (div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 (s.ne p)))).1 (map_div₀ v _ _ ▸ h j),
      w752792 (s.ne i) (s.ne p)]
  have w613618 : ∀ p, S.w d (u p) = n746359 (S.w d) u → ∀ i, v121985 v u i = w875373 (v (u i / u p)) := fun p h =>
    w628036 p fun i => (w345994 _ (w975152 i p)).2 (w337596 (h ▸ z.le i))
  refine ⟨fun m c => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · exact (pow_mem (add_mem (w560195 hE (w316179 _ _ h)) (w558340 w573381 c)) 7 : _ ∈ v.valuationSubring)
  · obtain ⟨-, e2, w694113⟩ := (z.v157470 m).small (h.1.trans_le ((z.v157470 m).le 3))
    exact w004624 w573381 ht hE (w018493 s m).1 (w558340 w573381 c) (w316179 _ _ (e2.trans w694113.symm)) fun i => by
      have := hA v w573381 ⟨t, ht⟩ (w899098 m i)
      rwa [w613618 _ w694113] at this
  · obtain ⟨-, e2, w694113⟩ := (z.v157470 m).v383748 h
    obtain ⟨m1, -, w066881, -⟩ := w704313 s O h
    have n := (w018493 s m).1
    have h1 : v (v157470 u m 1 / v157470 u m 3) = 1 := un _ _ (w445233 _ m1).1
    have h2 : v (v157470 u m 2 / v157470 u m 3) = 1 := w316179 _ _ (e2.trans w694113.symm)
    have o : ∀ j, v121985 v u (w899098 m j) = w875373 (v (v157470 u m j / v157470 u m 3)) := fun j => w613618 _ w694113 _
    have w012489 : v121985 v u (w899098 m 0) = w875373 (v (v157470 u m 0 / v157470 u m 1)) := by
      rw [o, ← div_mul_div_cancel₀ (n 1), map_mul, h1, mul_one]
    obtain ⟨a1, a2, a3⟩ := w815438 w573381 ht hE n (w558340 w573381 c) h1 h2 (w012489 ▸ hA v w573381 ⟨t, ht⟩ (w899098 m 0))
    refine ⟨a1, fun y i => ?_, fun y hl => a3 ((w345994 _ (w975152 _ _)).1.symm.trans y) ?_ ?_⟩
    · obtain ⟨j, rfl⟩ := w078474 m i
      fin_cases j
      · exact w012489.symm ▸ a2 y
      · exact .inl ((o 1).trans (by rw [h1, w291038]))
      · exact .inl ((o 2).trans (by rw [h2, w291038]))
      · exact .inl ((o 3).trans (by rw [div_self (n 3), map_one, w291038]))
    · exact w827733 w573381 (fun e => hn.1 (by rw [← w066881, e, map_zero])) (by rw [← (w345994 _ hl).1, w066881, hn.2.1])
    · exact w208215.w205218.w674535 hC w573381 (fun e => by simp [e, w802239] at ht)
        (v798554 (E := D) (m := 1) w573381 ht hE (fun e => by simp [e, w802239] at ht) ht).1 h1.le
  · obtain ⟨a, e0, e2⟩ := w594551 h
    have h1 : v (u 1 / u 3) = 1 := un _ _ (w445233 u (by simp [a])).1
    have h0 := w316179 _ _ e0
    have h2 := w316179 _ _ e2
    have al : ∀ i, v (u i / u 3) = 1 := fun i => by
      fin_cases i
      exacts [(by rw [← div_mul_div_cancel₀ (s.ne 1), map_mul, h0, h1, mul_one] : v (u 0 / u 3) = 1), h1, h2,
        w316179 3 3 rfl]
    refine ⟨(v675756 hE (w560195 hE h1) (w560195 hE h0) (zero_mem _) (by simpa using w522294 w573381 7) ?_).1,
      fun i => by rw [w628036 3 fun j => (al j).le, al, w291038]⟩
    show v _ ≤ 1
    rw [wt, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow, h0, h1, h2]; simp
end

theorem _root_.w439130.w165290.w610319 : w631531 := by
  intro hY K F _ _ _ _ _ D u s hC hA k
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let κ := fun m => algebraMap K F (v458770 k m)
  refine ⟨{2, w284578 D u} ∪ Set.range (fun p : Fin 4 × Fin 4 => u p.1 / u p.2) ∪ ⋃ m, {g | g ∈ w344057 D (v157470 u m) (κ m)},
    ((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_iUnion fun m => List.finite_toSet _), ?_⟩
  rintro B T C L Θ hB hT hN ⟨x0, d0, v0, w465394, z0, w450000⟩
  have w566471 : ∀ e, w284578 D u ∈ w193074 C e := fun e => (hT _ _).2 (.inl (.inl (.inr rfl)))
  have w975152 : ∀ e i j, u i / u j ∈ w193074 C e := fun e i j => (hT _ _).2 (.inl (.inr ⟨(i, j), rfl⟩))
  have w177507 : ∀ e m (j : Fin 6), (w344057 D (v157470 u m) (κ m)).get j ∈ w193074 C e := fun e m j =>
    (hT _ _).2 (.inr (Set.mem_iUnion.2 ⟨m, List.get_mem _ _⟩))
  have w918499 : ∀ i, u i ∈ B := fun i => hB (.inl (.inl ⟨i, rfl⟩))
  have dir := C.v680926 s fun g hg => hB (.inl hg)
  obtain ⟨w763331, w736987, w774703, w014808, w208138, -⟩ := (hN x0).1
  have w835098 := fun x => (hN x).1.2.2.2.2.2.1
  have w254642 := fun e : w927134 C => (hN e.1).1.2.2.2.2.2.2 e.2
  have w617143 := fun x => w826661 s (w835098 x).2.1
  have w020316 := fun e => w826661 s (w254642 e).2.1
  have n := fun m => (w018493 s m).1
  obtain ⟨τ, c0, c1⟩ : ∃ τ, (∀ x, (C.S x).w579066 2 = τ) ∧ ∀ e, W C e 2 = τ := by
    have a := w595864 C 2 (fun e => by rw [map_ofNat]; exact (hT _ _).2 (.inl (.inl (.inl rfl)))) x0
    have b := fun e : w927134 C => w044847 (C.S e.1) e.2 2
    simp only [map_ofNat] at a b
    exact ⟨_, a, fun e => (b e).trans (a _)⟩
  have w565506 : τ < 1 := c0 x0 ▸ (w957148 (C.S x0)).1
  have w416359 : τ ≠ 0 := c0 x0 ▸ (Valuation.ne_zero_iff _).2 two_ne_zero
  have w728977 : w875373 τ = 0 := c0 x0 ▸ (C.S x0).w342915 2
  have w279962 : ∀ a b c : ℕ, τ ^ a * Θ ^ b * L ^ c ≠ 0 := fun a b c => by simp [w416359, w774703, w763331]
  have w538570 : ∀ a b : ℕ, w875373 (τ ^ a * Θ ^ b) = 0 := fun a b => by
    rw [w295601 (pow_ne_zero _ w416359) (pow_ne_zero _ w774703), w650837 w416359, w650837 w774703, w728977, w014808]; simp
  have w448801 : ∀ a b c : ℕ, w875373 (τ ^ a * Θ ^ b * L ^ c) = 0 := fun a b c => by
    rw [w295601 (by simp [w416359, w774703]) (pow_ne_zero _ w763331), w650837 w763331, w538570, w736987]; simp
  have cross : ∀ e e', C.Edge e e' → ∀ i j, W C e' (u i) < W C e' (u j) ↔ W C e (u i) < W C e (u j) :=
    fun e e' he i j => by rw [← not_le, ← not_le, w541793 C he (s.ne i) (w975152 e j i)]
  have w244251 : ∀ e e', C.Edge e e' → ∀ m, w915899 (W C e') (v157470 u m) ↔ w915899 (W C e) (v157470 u m) :=
    fun e e' he m => and_congr (cross e e' he _ _) (cross e e' he _ _)
  have en := fun (e : w927134 C) v (E : w222322 (C.S e.1) (C.q e.1 e.2) (w193074 C e) e.2 v) =>
    w076362 hY s hC hA (hN e.1).1 E (hT _ _).1 (w975152 e)
  have w768082 : ∀ (e : w927134 C) m g, g ∈ w193074 C e → (∀ R : Subalgebra K F, (w802905 D (v157470 u m) + κ m) ^ 7 ∈ R ∧
      w255345 D (v157470 u m) (κ m) ∈ R ∧ w284578 D (v157470 u m) ∈ R ∧ v071449 D (v157470 u m) (κ m) ∈ R → g ∈ R) →
      (∀ v, w222322 (C.S e.1) (C.q e.1 e.2) (w193074 C e) e.2 v → v g ≤ 1) → (∃ e', C.Edge e e') ∨ 0 ≤ w875373 (W C e g) := by
    intro e m g hg hf he
    rcases C.kinds e.1 e.2 with h | ⟨R, r1, r2⟩ | ⟨v, E⟩
    · exact .inl h
    · exact .inr (r2 g (hf R (v456095 (fun g h => (r2 g h).1) (fun i => r1 _ (w918499 _)) (R.algebraMap_mem _)))).2.2.2
    · exact .inr (((w714754 E.1).1 (he v E)).trans_eq (E.2.2.2.2 g hg).1.symm)
  have w219048 : ∀ x d m, w915899 ((C.S x).w d) (v157470 u m) → (∀ d', w915899 ((C.S x).w d') (v157470 u m)) ∨
      ∀ i, (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u := fun x d m h => by
    refine (Classical.em (w915899 (C.S x).w579066 (v157470 u m))).imp (fun a d' => ⟨v895175.w101069 _ d' a.1, v895175.w101069 _ d' a.2⟩) fun a i => ?_
    obtain ⟨j, rfl⟩ := w078474 m i
    refine ((w617143 x).v157470 m).all a (((w617143 x).v157470 m).ex.elim (fun e => le_antisymm (((w617143 x).v157470 m).le 3) ?_) id) j
    exact e ▸ v895175.w758913 _ d h.2.le
  have g1 : w802905 D (v157470 u 2) + κ 2 - (w802905 D (v157470 u 1) + κ 1) = w868153 D u := by
    show v407895 D (u 2 / u 3) + κ 1 - (v407895 D (u 1 / u 0) + κ 1) = _
    rw [w868153, w902724 (s.ne 1) (s.ne 0), w902724 (s.ne 0) (s.ne 1)]; ring
  have w723285 : ∀ x, (∀ i, (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u) →
      (C.S x).w579066 (1 * w868153 D u ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧ (C.S x).w579066 (1 * (-w868153 D u) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 :=
    fun x h => by
      rw [one_mul, one_mul, map_pow, map_pow, Valuation.map_neg, and_self, ← c0 x]
      refine (hN x).2 ?_
      rw [v081207, h, h, h, h, max_self, min_self, div_self (h 0 ▸ (Valuation.ne_zero_iff _).2 (s.ne 0))]
  have w160042 : W C ⟨x0, d0⟩ (u 0) < n746359 (W C ⟨x0, d0⟩) u := ((w020316 ⟨x0, d0⟩).le 0).lt_of_ne fun e => z0.ne (w312799.2 fun j =>
    (div_le_one₀ (zero_lt_iff.2 (v0.ne_zero_iff.2 (s.ne 0)))).1 (map_div₀ v0 _ _ ▸
      (w465394.2.2.2.2 _ (w975152 ⟨x0, d0⟩ j 0)).2 (w337596 (((w020316 ⟨x0, d0⟩).le j).trans e.ge))))
  obtain ⟨A1, A2, w800264⟩ := (w020316 ⟨x0, d0⟩).small w160042
  have w029086 : ¬ w915899 (W C ⟨x0, d0⟩) (v157470 u 2) := fun h => h.1.not_ge (A1.le.trans A2.ge)
  have I : ∀ e, W C e (if w915899 (W C e) (v157470 u 2) then (w802905 D (v157470 u 1) + κ 1) ^ 7 else (w802905 D (v157470 u 2) + κ 2) ^ 7) ≤
      τ ^ 7 * Θ ^ 4 * L ^ 7 := by
    refine (w416507 C _ (w279962 _ _ _) (w448801 _ _ _) (fun e => .inr ?_) (fun e e' he => if_congr (w244251 e e' he 2) rfl rfl)
      (fun x d d' h => ?_) fun e => ?_).resolve_right fun h => ?_
    · split_ifs
      exacts [w177507 e 1 2, w177507 e 2 2]
    · by_cases a : w915899 (W C ⟨x, d⟩) (v157470 u 2) <;> by_cases b : w915899 (W C ⟨x, d'⟩) (v157470 u 2) <;>
        simp only [a, b, if_true, if_false] at h ⊢
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
      · have := (w723285 x ((w219048 x d 2 a).resolve_left fun y => b (y d'))).1
        rw [← g1] at this
        have := w748425 (C.S x).w579066 (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · have := (w723285 x ((w219048 x d' 2 b).resolve_left fun y => a (y d))).2
        rw [← g1, neg_sub] at this
        have := w748425 (C.S x).w579066 (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
    · split_ifs with a
      · have := ((w020316 e).v157470 2).small (a.1.trans_le ((w020316 e).le 1))
        exact w768082 e 1 _ (w177507 e 1 2) (fun _ h => h.1) fun v E => ((en e v E).1 1 _).1 (this.2.2.trans this.2.1.symm)
      · refine w768082 e 2 _ (w177507 e 2 2) (fun _ h => h.1) fun v E => ((en e v E).1 2 _).1 ?_
        have := (w020316 e).ex.elim (fun y => ((w020316 e).v157470 2).all a y 1) id
        exact ((w020316 e).t2.2 this).trans this.symm
    · obtain ⟨h1, h2⟩ := h ⟨x0, d0⟩
      simp only [if_neg w029086] at h1 h2
      have w253539 : (w802905 D (v157470 u 2) + κ 2) ^ 7 ≠ 0 := fun e => by rw [e, map_zero] at h1; exact not_lt_zero' h1
      have w223984 := w827733 w465394.1 w253539 ((w465394.2.2.2.2 _ (w177507 ⟨x0, d0⟩ 2 2)).1.symm.trans h2)
      have y2 := w827733 w465394.1 (div_ne_zero (s.ne 2) (s.ne 3)) ((w465394.2.2.2.2 _ (w975152 ⟨x0, d0⟩ 2 3)).1.symm.trans
        (by rw [w177947 (s.ne 3) (A2.trans w800264.symm), w291038]))
      rw [map_div₀, div_eq_one_iff_eq (v0.ne_zero_iff.2 (s.ne 3))] at y2
      have w501625 := w450000 y2
      rw [sub_eq_add_neg, ← map_neg] at w501625
      rw [map_pow] at w223984
      exact (pow_lt_one₀ zero_le' w501625 (by norm_num)).ne w223984
  have U : ∀ x, (∀ i, (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u) → ∀ m,
      (C.S x).w579066 (w802905 D (v157470 u m) + κ m) ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun x h => by
    obtain ⟨d⟩ := dir x
    have a := w692547 (C.S x) d (w448801 _ _ _) (I ⟨x, d⟩)
    have b : (C.S x).w579066 (1 * (w802905 D (v157470 u 1) + κ 1) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧
        (C.S x).w579066 (1 * (w802905 D (v157470 u 2) + κ 2) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := by
      split_ifs at a <;> rw [← one_mul (_ ^ 7 : F)] at a
      · exact ⟨a, by rw [sub_eq_iff_eq_add.1 g1]; exact (w765890 _ _ _ _ 7).trans (max_le (w723285 x h).1 a)⟩
      · refine ⟨?_, a⟩
        rw [show w802905 D (v157470 u 1) + κ 1 = -w868153 D u + (w802905 D (v157470 u 2) + κ 2) by rw [← g1]; ring]
        exact (w765890 _ _ _ _ 7).trans (max_le (w723285 x h).2 a)
    rw [one_mul, one_mul, map_pow, map_pow] at b
    have r : ∀ i j, v407895 D (u i / u j) + algebraMap K F k = -(v407895 D (u j / u i) + algebraMap K F (-k)) := fun i j => by
      rw [w902724 (s.ne i) (s.ne j), w902724 (s.ne j) (s.ne i), map_neg]; ring
    intro m
    fin_cases m
    exacts [(congrArg (· ^ 7) ((congrArg _ (r 0 1)).trans (Valuation.map_neg _ _))).trans_le b.1, b.1, b.2,
      (congrArg (· ^ 7) ((congrArg _ (r 3 2)).trans (Valuation.map_neg _ _))).trans_le b.2]
  have II : ∀ m e, w915899 (W C e) (v157470 u m) → W C e (w255345 D (v157470 u m) (κ m)) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun m => by
    rcases w416507 C (fun e => if w915899 (W C e) (v157470 u m) then w255345 D (v157470 u m) (κ m) else 0) (w279962 7 4 7) (w448801 _ _ _)
      (fun e => by split_ifs; exacts [.inr (w177507 e m 3), .inl rfl]) (fun e e' he => if_congr (w244251 e e' he m) rfl rfl)
      (fun x d d' h => by
        have a : w915899 ((C.S x).w d) (v157470 u m) := by_contra fun a => by
          rw [if_neg a, map_zero] at h; exact not_lt_zero' h
        rw [if_pos a] at h ⊢
        rcases w219048 x d m a with y | y
        · rw [if_pos (y d'), sub_self, map_zero]; exact zero_le'.trans_lt h
        · have e : ∀ i, (C.S x).w579066 (v157470 u m i / v157470 u m 3) = 1 := fun i => w177947 (n m 3) ((y _).trans (y _).symm)
          rw [w255345, map_mul, map_div₀ _ (_ * _), map_mul, map_pow, e, e, e, mul_one, div_one, one_mul] at h
          exact absurd h (U x y m).not_gt)
      (fun e => by
        split_ifs with a
        · exact w768082 e m _ (w177507 e m 3) (fun _ h => h.2.1) fun v E => ((en e v E).1 m _).2.1 a
        · exact .inr (by rw [map_zero, w802239])) with h | h
    · exact fun e a => by simpa only [if_pos a] using h e
    have a : ∀ x d, (C.S x).w d (v157470 u m 2) = n746359 ((C.S x).w d) u ∧ (C.S x).w d (v157470 u m 3) = n746359 ((C.S x).w d) u :=
      fun x d => (((w020316 ⟨x, d⟩).v157470 m).small (LT.lt.trans_le (by_contra fun a => by
        have := (h ⟨x, d⟩).1
        rw [if_neg fun y : w915899 _ _ => a y.1, map_zero] at this
        exact not_lt_zero' this) (((w020316 ⟨x, d⟩).v157470 m).le 3))).2
    obtain ⟨i, j, hm⟩ := s.w727026
    obtain ⟨i, rfl⟩ := w078474 m i
    obtain ⟨j, rfl⟩ := w078474 m j
    rcases v481252 (n m) ⟨i, j, hm⟩ with y | y | y <;> obtain ⟨x, d, y⟩ := C.full _ (w918499 _) _ (w918499 _) y
    exacts [absurd y (((w020316 ⟨x, d⟩).le _).trans (a x d).1.ge).not_gt,
      absurd y (((w020316 ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt, absurd y (((w020316 ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt]
  have w429742 : ∀ m e, W C e (κ m) ≤ L := by
    have w702372 : ∀ {g}, W C ⟨x0, d0⟩ g = L → g ≠ 0 := fun h e => w763331 (by rw [← h, e, map_zero])
    have t1 := (c1 ⟨x0, d0⟩).trans_lt w565506
    have a : W C ⟨x0, d0⟩ (v407895 D (u 2 / u 3)) ≤ L := by
      by_cases y : W C ⟨x0, d0⟩ (u 1) < W C ⟨x0, d0⟩ (u 0)
      · obtain ⟨-, -, w066881, w894543⟩ := w704313 s (w254642 ⟨x0, d0⟩) (m := 1) y
        exact (w856438 (n 1) (w018493 s 1).2.1 t1 ((w020316 ⟨x0, d0⟩).v157470 1) y.le w800264 (w702372 w066881) w208138.le w894543).trans_eq w066881
      · obtain ⟨w066881, -, w894543, -⟩ := w254642 ⟨x0, d0⟩
        rw [show w859662 ((C.S x0).w d0) u = u by
          unfold w859662; rw [if_neg y, if_neg (A2.trans w800264.symm).not_gt]; rfl] at w066881 w894543
        exact (w856438 s.ne (w018493 s 0).2.1 t1 (w020316 ⟨x0, d0⟩) (not_lt.1 y) w800264 (w702372 w066881) w208138.le w894543).trans_eq w066881
    have b := I ⟨x0, d0⟩
    rw [if_neg w029086, map_pow] at b
    have c := (W C ⟨x0, d0⟩).map_sub_le (w178372 (b.trans (drop (mul_comm _ _) (mul_le_one'
      (pow_le_one₀ zero_le' w565506.le) (pow_le_one₀ zero_le' w208138.le))))) a
    rw [show w802905 D (v157470 u 2) + κ 2 - v407895 D (u 2 / u 3) = κ 2 from add_sub_cancel_left _ _] at c
    intro m e
    have f : W C e (κ 2) ≤ L := ((w044847 _ e.2 _).trans ((w595864 C _ (fun e => w177507 e 2 0) x0 e.1).trans
      (w044847 _ d0 _).symm)).trans_le c
    have f' : W C e (algebraMap K F k) ≤ L := by rw [← Valuation.map_neg, ← map_neg]; exact f
    fin_cases m
    exacts [f', f, f, f']
  obtain ⟨f, f1, f2⟩ : ∃ f : w927134 C → F, (∀ e m, W C e (v157470 u m 0) < W C e (v157470 u m 1) → f e = v071449 D (v157470 u m) (κ m)) ∧
      ∀ e, (¬ ∃ m, W C e (v157470 u m 0) < W C e (v157470 u m 1)) → f e = w284578 D u :=
    ⟨fun e => if h : ∃ m, W C e (v157470 u m 0) < W C e (v157470 u m 1) then v071449 D (v157470 u h.choose) (κ h.choose) else w284578 D u,
      fun e m h => by
        have y : ∃ m, W C e (v157470 u m 0) < W C e (v157470 u m 1) := ⟨m, h⟩
        simp only [dif_pos y, (w020316 e).v584265 y.choose_spec h], fun e h => dif_neg h⟩
  have mid : ∀ x d, (¬ ∃ m, (C.S x).w579066 (v157470 u m 0) < (C.S x).w579066 (v157470 u m 1)) → ∃ a y r, f ⟨x, d⟩ = a * y ^ 4 ∧
      w284578 D u = a * (y + r) ^ 4 ∧ (C.S x).w579066 (a * r ^ 4) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := fun x d h => by
    by_cases y : ∃ m, (C.S x).w d (v157470 u m 0) < (C.S x).w d (v157470 u m 1)
    swap
    · exact ⟨_, _, 0, f2 ⟨x, d⟩ y, by rw [add_zero]; rfl, by simp⟩
    obtain ⟨m, y⟩ := y
    obtain ⟨e1, e2, w694113⟩ := ((w020316 ⟨x, d⟩).v157470 m).v383748 y
    obtain ⟨-, -, w066881, w894543⟩ := w704313 s (w254642 ⟨x, d⟩) y
    refine ⟨_, _, w485201 D (v157470 u m) (κ m), f1 ⟨x, d⟩ m y, by rw [sub_add_cancel]; exact (w018493 s m).2.2.symm, ?_⟩
    rw [← c0 x]
    exact w841343 (n m) (w957148 _).1 ((v895175.w758913 _ d y.le).eq_of_not_lt fun a => h ⟨m, a⟩)
      (le_antisymm (v895175.w758913 _ d (e2.trans w694113.symm).le) (v895175.w758913 _ d (e2.trans w694113.symm).ge)) w774703 w208138.le
      (w016844 _ d w014808 (w894543 (w694113.trans ((w020316 ⟨x, d⟩).v157470 m).w173738.symm)).1) (w692547 _ d w736987 w066881.le)
      (by rw [c0 x]; exact w692547 _ d (w448801 _ _ _) (II m ⟨x, d⟩ ⟨(y.trans e1).trans_eq w694113.symm, e1.trans_eq w694113.symm⟩))
  have w298886 : ∀ e, f e ∈ w193074 C e := fun e => (Classical.em _).elim (fun ⟨m, y⟩ => f1 e m y ▸ w177507 e m 4) fun y => f2 e y ▸ w566471 e
  refine (w416507 C f (w279962 12 2 12) (w448801 _ _ _) (fun e => .inr (w298886 e)) (fun e e' he => ?_) (fun x d d' h => ?_)
    fun e => ?_).symm.imp (fun h x d v E => ?_) fun h x => ?_
  · exact (Classical.em _).elim (fun ⟨m, y⟩ => (f1 e' m ((cross e e' he _ _).2 y)).trans (f1 e m y).symm) fun y =>
      (f2 e' fun ⟨m, a⟩ => y ⟨m, (cross e e' he _ _).1 a⟩).trans (f2 e y).symm
  · by_cases y : ∃ m, (C.S x).w579066 (v157470 u m 0) < (C.S x).w579066 (v157470 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 ⟨x, d'⟩ m (v895175.w101069 _ d' y), ← f1 ⟨x, d⟩ m (v895175.w101069 _ d y), sub_self, map_zero]
      exact zero_le'.trans_lt h
    obtain ⟨a, z, r, e1, e2, w694113⟩ := mid x d y
    obtain ⟨a', z', r', w033666, w574061, w727708⟩ := mid x d' y
    have w747348 := w748425 (C.S x).w579066 (a := a) (x := z) (y := z + r) (n := 4)
      (by rw [add_sub_cancel_left, ← e1]; exact w694113.trans_lt h)
    rw [← e1, ← e2] at w747348
    have w583709 := Valuation.map_eq_of_sub_lt _ w747348
    have w462446 := w748425 (C.S x).w579066 (a := a') (x := z' + r') (y := z') (n := 4)
      (by rw [sub_add_cancel_left, Even.neg_pow (by decide), ← w574061, w583709]; exact w727708.trans_lt h)
    rw [← w033666, ← w574061, w583709] at w462446
    rw [← sub_add_sub_cancel _ (w284578 D u)]
    exact Valuation.map_add_lt _ w462446 w747348
  · by_cases y : ∃ m, W C e (v157470 u m 0) < W C e (v157470 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 e m y]
      exact w768082 e m _ (w177507 e m 4) (fun _ h => h.2.2.2) fun v E => (((en e v E).1 m _).2.2 y).1
    · rw [f2 e y]
      exact w768082 e 0 _ (w566471 e) (fun _ h => (w018493 s 0).2.2 ▸ h.2.2.1) fun v E => ((en e v E).2 y).1
  · by_cases y : ∃ m, (C.S x).w d (v157470 u m 0) < (C.S x).w d (v157470 u m 1)
    · obtain ⟨m, y⟩ := y
      refine (((en ⟨x, d⟩ v E).1 m _).2.2 y).2.1 (f1 ⟨x, d⟩ m y ▸ w827733 E.1 (fun e => ?_)
        ((E.2.2.2.2 _ (w298886 ⟨x, d⟩)).1.symm.trans (h ⟨x, d⟩).2))
      have := (h ⟨x, d⟩).1
      rw [e, map_zero] at this
      exact not_lt_zero' this
    · exact fun i => .inl (((en ⟨x, d⟩ v E).2 y).2 i)
  have st : ∀ d m, (C.S x).w d (v157470 u m 0) < (C.S x).w d (v157470 u m 1) → w574720 D ((C.S x).w d) (v157470 u m) ≤ τ ^ 4 * Θ ^ 2 :=
    fun d m y => by
      obtain ⟨-, -, w066881, w894543⟩ := w704313 s (w254642 ⟨x, d⟩) y
      rw [← c1 ⟨x, d⟩]
      exact w430473 (n m) ((w957148 _).2 d) ((w020316 ⟨x, d⟩).v157470 m) y w763331 w066881 w208138.le w894543 (w429742 m ⟨x, d⟩)
        (by rw [c1 ⟨x, d⟩, ← f1 ⟨x, d⟩ m y]; exact h ⟨x, d⟩)
  have w109547 : ∀ w δ, One D w δ u L Θ → (¬ ∃ m, w (v157470 u m 0) < w (v157470 u m 1)) → w (w284578 D u) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 →
      w476996 D w u ≤ τ ^ 4 * Θ ^ 2 := fun w δ o y b => by
    obtain ⟨a, e0, e2⟩ := w594551 y
    have l := o.1
    rw [a] at l
    have e := w774054 (w := w) s.ne fun e => w763331 (by rw [← l, e, map_zero])
    rw [if_neg e0.not_lt, l] at e
    rw [w476996, if_pos e2, a]
    exact (v193183 (pow_ne_zero 12 w763331) (e.trans_le b)).trans
      (mul_le_mul' (pow_le_pow_of_le_one zero_le' w565506.le (by norm_num)) le_rfl)
  refine ⟨⟨?_, fun d => ?_⟩, fun d => (C.kinds x d).imp_right fun w451517 b hb w648305 => ?_⟩
  · obtain ⟨d⟩ := dir x
    rw [c0 x]
    by_cases y : ∃ m, (C.S x).w579066 (v157470 u m 0) < (C.S x).w579066 (v157470 u m 1)
    · obtain ⟨m, y⟩ := y
      have a := st d m (v895175.w101069 _ d y)
      rw [w574720, if_pos (v895175.w101069 _ d y)] at a
      rw [(w704313 s (w835098 x) y).2.1, w574720, if_pos y]
      exact w692547 _ d (w538570 _ _) a
    · obtain ⟨a, z, r, e1, e2, w694113⟩ := mid x d y
      exact w109547 _ _ (w835098 x) y (e2 ▸ (w765890 _ _ _ _ 4).trans (max_le (e1 ▸ w692547 _ d (w448801 _ _ _) (h ⟨x, d⟩)) w694113))
  · rw [c0 x]
    by_cases y : ∃ m, (C.S x).w d (v157470 u m 0) < (C.S x).w d (v157470 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [(w704313 s (w254642 ⟨x, d⟩) y).2.1]
      exact st d m y
    · exact w109547 _ _ (w254642 ⟨x, d⟩) y (f2 ⟨x, d⟩ y ▸ h ⟨x, d⟩)
  obtain ⟨m, y, rfl⟩ := (w020316 ⟨x, d⟩).v037707 hb fun e => by
    by_cases w277002 : b 1 = 0
    · simp [w277002, w802239] at w648305
    · rw [w177947 w277002 e, w291038] at w648305; omega
  rcases w451517 with w451517 | ⟨v, E⟩
  · rw [w752792 (n m 0) (n m 1), w415002 w451517 (a := v157470 u m 0) (w918499 _), w415002 w451517 (a := v157470 u m 1) (w918499 _)] at w648305
    omega
  have a := (((en ⟨x, d⟩ v E).1 m (v458770 k m)).2.2 y).2.2 w648305 (w177507 ⟨x, d⟩ m 1)
  have b : (C.S x).w d (w065886 D (v157470 u m) 1 - w485201 D (v157470 u m) (κ m)) = (C.S x).w d (w214124 D (v157470 u m)) := by
    by_cases e : w065886 D (v157470 u m) 1 - w485201 D (v157470 u m) (κ m) - w214124 D (v157470 u m) = 0
    · rw [sub_eq_zero.1 e]
    refine Valuation.map_eq_of_sub_lt _ (not_le.1 fun c => a.not_ge ?_)
    have : v (_ / _) ≤ 1 := (E.2.2.2.2 _ (w177507 ⟨x, d⟩ m 5)).2 (w337596 c)
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 e))] at this
  obtain ⟨-, e2, w694113⟩ := ((w020316 ⟨x, d⟩).v157470 m).v383748 y
  have w066881 := (w704313 s (w254642 ⟨x, d⟩) y).2.2.1
  have w702372 : lam D (v157470 u m) ≠ 0 := fun e => w763331 (by rw [← w066881, e, map_zero])
  have c := h ⟨x, d⟩
  have n1 := n m 1
  have w570428 := n m 2
  have w074350 := n m 3
  rw [f1 ⟨x, d⟩ m y, v071449, map_mul, map_pow, b, ← map_pow, ← map_mul, show wt (v157470 u m) * w214124 D (v157470 u m) ^ 4 =
    v157470 u m 0 * v157470 u m 1 * (w563421 D (v157470 u m) ^ 2 / 8) ^ 4 / v157470 u m 3 ^ 2 * lam D (v157470 u m) ^ 12 /
      (7 ^ 4 * (v157470 u m 2 / v157470 u m 3) ^ 3) by rw [wt, w214124, w563421, w802905]; field_simp; ring, map_div₀ _ (_ * _ ^ 12),
    map_mul, map_mul, map_pow, map_pow, map_pow, w066881, (w372568 ((w957148 _).2 d)).1, w177947 w074350 (e2.trans w694113.symm),
    one_pow, one_pow, mul_one, div_one] at c
  rw [show (8 : F) = 2 ^ 3 by norm_num] at c ⊢
  rw [map_pow (C.S x).w579066, c0 x, ← pow_mul]
  exact v193183 (pow_ne_zero 12 w763331) c

end w439130.w165290.w013338
