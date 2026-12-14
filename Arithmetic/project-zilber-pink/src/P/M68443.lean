module
public import P.M42445
import P.M82397

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.v517067
open v556251
variable {T : v556251} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def w982453 (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.w857491 (-a) (T.o.pow ι)) ((fun b => T.w857491 (-b) (A b)) '' Set.Iic c)

theorem w639113 {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (w982453 A a c) ↔ T.w857491 (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.w857491 (-b) (A b) ≤ U := by
  simp [w982453, upperBounds_insert, mem_upperBounds]

theorem w673199 (hA : ∀ b, T.v229830 (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.w857491 (-d) (T.o.pow ι) ∈ upperBounds (w982453 A a c) :=
  w639113.2 ⟨w884251 (neg_le_neg ha) w909028, fun b hb =>
    ((w369498 _ (hA b).1 w909028).2 (hA b).2.1).trans (w884251 (neg_le_neg (hb.trans hc)) w909028)⟩

theorem w881005 (hA : ∀ b, T.v229830 (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (w982453 A a c) N := by
  refine v482028 (φ := -a) ?_ (Set.mem_insert _ _) (w366062 _ (T.w217317 ι))
    (w673199 hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [w388190 _, T.w647272 _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem v253344 (hN : ∀ c, IsLUB (w982453 A a c) (N c)) : Monotone N := fun _ _ h =>
  (hN _).mono (hN _) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem w582841 (hA : ∀ b, T.v229830 (A b)) (hN : ∀ c, IsLUB (w982453 A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.v857391 (A y)) ≤ T.rel (N y) (N x) := by
  have e : T.w857491 (-x) (T.o.pow ι) = T.w857491 (-y) (T.w857491 (y - x) (T.o.pow ι)) := by rw [w025931]; ring_nf
  calc ENNReal.ofReal ((y - x) * T.v857391 (A y)) = T.rel (T.w857491 (-y) (A y)) (T.w857491 (-x) (T.o.pow ι)) := by
        rw [e, w530617 _ (hA y).1 (w388190 _), w158477 (hA y) (sub_nonneg.2 h),
          w407204 (hA y) (sub_nonneg.2 h)]
    _ ≤ T.rel (N y) (N x) := (T.w473026 ((hN y).1 (Set.mem_insert_of_mem _ ⟨y, le_rfl, rfl⟩)) _).trans
        (T.w895721 _ ((hN x).2 (w673199 hA hx le_rfl)))

theorem w073070 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (w982453 A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.v857391 (A x)) := by
  have term : ∀ b ≤ x, T.w857491 (-b) (A b) ≤ N x := fun b hb => (hN x).1 (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
  have up : N y ≤ N x ⊔ T.w857491 (-y) (A x) := (hN y).2 <| w639113.2
    ⟨((hN x).1 (Set.mem_insert _ _)).trans le_sup_left, fun b hb => (le_or_gt b x).elim
      (fun hbx => (term b hbx).trans le_sup_left) fun hxb => le_sup_of_le_right <|
        ((w369498 _ (hA b).1 (hA x).1).2 (anti hxb.le)).trans (w884251 (neg_le_neg hb) (hA x).1)⟩
  have e : T.w857491 (-x) (A x) = T.w857491 (-y) (T.w857491 (y - x) (A x)) := by rw [← w571527 _ _ (hA x).1]; ring_nf
  calc T.rel (N y) (N x) ≤ T.rel (N x ⊔ T.w857491 (-y) (A x)) (N x) := T.w473026 up _
    _ = T.rel (T.w857491 (-y) (A x)) (N x) := T.w190774 _ _
    _ ≤ T.rel (T.w857491 (-y) (A x)) (T.w857491 (-x) (A x)) := T.w895721 _ (term x le_rfl)
    _ = _ := by rw [e, w530617 _ (hA x).1 (T.w647272 _ _ (hA x).1), w407204 (hA x) (sub_nonneg.2 h)]

theorem w901977 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A) : Antitone fun b => T.v857391 (A b) := fun b _ h =>
  ENNReal.toReal_mono (w440189 (hA b).2.1 zero_le_one) (T.w473026 (anti h) _)

theorem w196572 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (w982453 A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.tow738040.w907786 (N c) = a * Fintype.card ι + ∫ b in a..c, T.v857391 (A b) := by
  have w984532 : N a = T.w857491 (-a) (T.o.pow ι) :=
    (hN a).unique (IsGreatest.isLUB ⟨Set.mem_insert _ _, w673199 hA le_rfl le_rfl⟩)
  have key : T.tow738040.w907786 (N c) - T.tow738040.w907786 (N a) = _ :=
    w658641 (w901977 hA anti) hc fun x y hx h => by
      have l₁ := w582841 hA hN hx h
      have l₂ := w073070 hA anti hN h
      rw [w623840 (hL y) (hL x) (v253344 hN h)] at l₁ l₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (w775045 (hL y) (hL x) (v253344 hN h)))).1 l₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 l₂⟩
  rw [w984532, w823448 _ (T.w217317 ι), w738040.w464316] at key
  linarith
end Window

theorem w266065 {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ b in (0 : ℝ)..c, 0 :=
    intervalIntegral.integral_congr fun x hx => by simp [(Set.uIcc_of_le hc ▸ hx).1]
  rw [← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable, h₁,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => m) measurableSet_Ioo fun x hx => by simp [hx.2]]
  simp [ha]

theorem w891668 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.w857491 (-a) (T.o.pow ι)) (Set.range fun b => T.w857491 (-b) (A b))) M ∧
      T.tow738040.w907786 M = ∫ b in Set.Ioi a, (T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using w881005 hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun b b' h => by
    dsimp only; split_ifs <;> first | exact le_rfl | positivity | linarith
  obtain ⟨M, hM, lub, w907786⟩ := w460113 (fun n : ℕ => hL n) (fun _ _ h => v253344 hN (Nat.cast_le.2 h))
    ((intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop).congr fun n => by
      rw [intervalIntegral.integral_sub (w901977 hA anti).intervalIntegrable step.intervalIntegrable,
        w266065 ha n.cast_nonneg step, w196572 hA anti hL hN (ha.trans n.cast_nonneg)]
      ring)
  have ub : upperBounds (Set.range fun n : ℕ => N n) =
      upperBounds (insert (T.w857491 (-a) (T.o.pow ι)) (Set.range fun b => T.w857491 (-b) (A b))) := by
    ext U; refine ⟨fun hU => ?_, fun hU => ?_⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      exacts [((hN 0).1 (Set.mem_insert _ _)).trans (by simpa using hU (Set.mem_range_self 0)),
        ((hN _).1 (Set.mem_insert_of_mem _ ⟨b, Nat.le_ceil b, rfl⟩)).trans (hU (Set.mem_range_self _))]
    · rintro _ ⟨n, rfl⟩
      exact (hN n).2 fun x hx => hU (Set.insert_subset_insert (Set.image_subset_range _ _) hx)
  exact ⟨M, hM, by unfold IsLUB; rw [← ub]; exact lub, w907786⟩

theorem w817543 (hA : ∀ b, T.v229830 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.w171192 (Set.range fun b => T.w857491 (-b) (A b)) n ∧
      T.tow738040.w907786 n = ∫ b, (T.v857391 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hM lub w907786 using fun k : ℕ => w891668 hA anti int (neg_nonpos.2 k.cast_nonneg)
  have w638776 : Antitone M := fun k k' h => (lub k').2 <| by
    rintro _ (rfl | hx)
    exacts [(w884251 (by simpa using h) w909028).trans ((lub k).1 (Set.mem_insert _ _)),
      (lub k).1 (Set.mem_insert_of_mem _ hx)]
  have U : (⋃ k : ℕ, Set.Ioi (-(k : ℝ))) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x => (exists_nat_gt (-x)).imp fun n hn => by simp; linarith
  have lim := tendsto_setIntegral_of_monotone (s := fun k : ℕ => Set.Ioi (-(k : ℝ))) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Set.Ioi_subset_Ioi (by simpa using h)) int.integrableOn
  rw [U, setIntegral_univ] at lim
  obtain ⟨n, hn, w700060, w697009⟩ := w272480 hM w638776 (lim.congr fun k => (w907786 k).symm)
  refine ⟨n, hn, ⟨T.w455080 ι hn, ?_, fun B hB ub => w733473 (T.w455080 ι hn) hB fun k => ?_⟩, w697009⟩
  · rintro _ ⟨b, rfl⟩
    exact w700060.2 (by rintro _ ⟨k, rfl⟩; exact (lub k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  refine (w700060.1 ⟨k, rfl⟩).trans ((lub k).2 ?_)
  rintro _ (rfl | hx)
  exacts [by rw [neg_neg]; exact le_sup_right, (ub _ hx).trans le_sup_left]

end w357961.v517067
