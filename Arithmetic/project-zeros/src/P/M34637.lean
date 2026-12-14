module

public import P.M39422
public import P.M04624
public import P.M49459

@[expose] public section

namespace w920300.w124839

open MeasureTheory w920300.w124839.w298202 w920300.w124839.w850225

variable {G : Type*} [Group G] [Fintype G]

theorem w544590 {κ : Type*} [Fintype κ] (sh : G → ℕ → ℝ) (K0 : ℕ)
    (T η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (w501155 : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ)
    (w : κ → ℕ → ℝ) (a : κ → ℝ) (err : κ → ℕ → ℝ) (R : ℝ)
    (hw0 : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s ∈ S i, w i s ≤ 1)
    (w018247 : ∀ τ b n k, 0 ≤ φ τ b n k)
    (hsupp : ∀ i, ∀ s ∈ S i, ∀ u, w697876 η (φ (w501155 i) ⌊(s : ℝ) * η⌋₊ (num i)) s u ≠ 0 →
      a i ≤ u ∧ u < a i + 1 / 2)
    (hQ : ∀ (J : Finset κ) (st : κ → ℕ), (∀ i ∈ J, st i ∈ S i) →
      w417772 sh K0 T (w577524 η φ (fun i : J => w501155 i) (fun i : J => num i)
          (fun i : J => st i)) ≤
        w917169 T (w577524 η φ (fun i : J => w501155 i) (fun i : J => num i) (fun i : J => st i)) *
            v296260 T (w577524 η φ (fun i : J => w501155 i) (fun i : J => num i)
              (fun i : J => st i)) / Fintype.card G +
          ∑ i ∈ J, err i (st i) +
          R * (1 + w917169 T (w577524 η φ (fun i : J => w501155 i) (fun i : J => num i)
            (fun i : J => st i)))) :
    w417772 sh K0 T (w318390 η φ w501155 num S w) ≤
      w917169 T (w318390 η φ w501155 num S w) * v296260 T (w318390 η φ w501155 num S w) /
          Fintype.card G +
        ∑ i, ∑ s ∈ S i, w i s * (err i s +
          w917169 T (w873002 η φ (w501155 i) (num i) s) *
            v296260 T (w873002 η φ (w501155 i) (num i) s) / Fintype.card G) +
        R * (1 + w917169 T (w318390 η φ w501155 num S w)) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : κ → Finset (Option ℕ), ∀ i, t i = Finset.insertNone (S i) :=
    ⟨fun i => Finset.insertNone (S i), fun _ => rfl⟩
  obtain ⟨p, hpn, hps⟩ : ∃ p : κ → Option ℕ → ℝ, (∀ i, p i none = 1 - ∑ s ∈ S i, w i s) ∧
      ∀ i s, p i (some s) = w i s :=
    ⟨fun i o => Option.elim o (1 - ∑ s ∈ S i, w i s) (w i), fun _ => rfl, fun _ _ => rfl⟩
  have hp1 : ∀ i, ∑ o ∈ t i, p i o = 1 := fun i => by
    rw [ht i, Finset.sum_insertNone, hpn]
    simp only [hps]
    ring
  have hp0 : ∀ i, ∀ o ∈ t i, 0 ≤ p i o := by
    intro i o _
    cases o with
    | none => rw [hpn]; linarith [hw1 i]
    | some s => rw [hps]; exact hw0 i s
  have hP0 : ∀ c ∈ Fintype.piFinset t, 0 ≤ ∏ k, p k (c k) := fun c hc =>
    Finset.prod_nonneg fun k _ => hp0 k (c k) (Fintype.mem_piFinset.mp hc k)
  obtain ⟨X, w876650, hXs⟩ : ∃ X : κ → Option ℕ → G → ℝ → ℝ, (∀ i τ u, X i none τ u = 0) ∧
      ∀ i s τ u, X i (some s) τ u = w873002 η φ (w501155 i) (num i) s τ u :=
    ⟨fun i o => Option.elim o 0 (fun s => w873002 η φ (w501155 i) (num i) s),
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hXm : ∀ i o τ, Measurable (X i o τ) := by
    intro i o τ
    cases o with
    | none =>
      rw [show X i none τ = fun _ => 0 from funext (w876650 i τ)]
      exact measurable_const
    | some s =>
      rw [show X i (some s) τ = w873002 η φ (w501155 i) (num i) s τ from funext (hXs i s τ)]
      exact w799861 _ _ _ _ _ _
  have w755456 : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |X i o τ u| ≤ C := by
    intro i o τ
    cases o with
    | none => exact ⟨0, fun u _ => by rw [w876650, abs_zero]⟩
    | some s =>
      obtain ⟨C, hC⟩ := w380649 η φ (w501155 i) (num i) s τ |T|
      exact ⟨C, fun u hu => by rw [hXs]; exact hC u hu⟩
  have w966046 : ∀ i o τ u, 0 ≤ X i o τ u := by
    intro i o τ u
    cases o with
    | none => simp [w876650]
    | some s =>
      rw [hXs]
      unfold w873002
      split_ifs
      · exact w333318 (fun k => w018247 _ _ _ k) _ _
      · exact le_rfl
  have w878539 : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |p i o * X i o τ u| ≤ C := fun i o τ => by
    obtain ⟨D, hD⟩ := w755456 i o τ
    exact ⟨|p i o| * D, fun u hu => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD u hu) (abs_nonneg _)⟩
  have w099323 : ∀ i τ, ∃ C : ℝ, ∀ u ≤ |T|, |∑ o ∈ t i, p i o * X i o τ u| ≤ C := fun i τ =>
    w057106 (t i) (fun o u => p i o * X i o τ u) |T| fun o _ => w878539 i o τ
  have w556062 : ∀ i τ, Measurable (fun u => ∑ o ∈ t i, p i o * X i o τ u) := fun i τ =>
    Finset.measurable_sum _ fun o _ => (hXm i o τ).const_mul _
  have w972619 : ∀ i s τ v, w873002 η φ (w501155 i) (num i) s τ v ≠ 0 →
      w501155 i = τ ∧ w697876 η (φ (w501155 i) ⌊(s : ℝ) * η⌋₊ (num i)) s v ≠ 0 := by
    intro i s τ v h
    by_cases hτ : w501155 i = τ
    · subst hτ
      simpa [w873002] using h
    · simp [w873002, hτ] at h
  have w307406 : ∀ i, ∀ o ∈ t i, ∀ o' ∈ t i, ∀ d : ℝ, 1 / 2 < d → ∀ τ σ u,
      X i o τ (u - d) * X i o' σ u = 0 := by
    intro i o ho o' ho' d hd τ σ u
    cases o with
    | none => rw [w876650, zero_mul]
    | some s =>
      cases o' with
      | none => rw [w876650, mul_zero]
      | some s' =>
        rw [ht i] at ho ho'
        have hs : s ∈ S i := Finset.some_mem_insertNone.mp ho
        have hs' : s' ∈ S i := Finset.some_mem_insertNone.mp ho'
        rw [hXs, hXs]
        by_contra w713276
        have h1 := (w972619 i s τ (u - d) (left_ne_zero_of_mul w713276)).2
        have h2 := (w972619 i s' σ u (right_ne_zero_of_mul w713276)).2
        have w350689 := (hsupp i s hs (u - d) h1).1
        have hb2 := (hsupp i s' hs' u h2).2
        linarith
  have w463900 : ∀ q : ℕ, q.Prime → ∀ j : ℕ, 1 ≤ j → 1 / 2 < (j : ℝ) * Real.log q := by
    intro q hq j hj
    have h2 : Real.log 2 ≤ Real.log q :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq.two_le)
    have h3 := Real.log_two_gt_d9
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  obtain ⟨F, hF⟩ : ∃ F : (κ → Option ℕ) → G → ℝ → ℝ, ∀ c τ u, F c τ u = ∑ i, X i (c i) τ u :=
    ⟨fun c τ u => ∑ i, X i (c i) τ u, fun _ _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : G → ℝ → ℝ, ∀ τ u, M τ u = ∑ i, ∑ o ∈ t i, p i o * X i o τ u :=
    ⟨fun τ u => ∑ i, ∑ o ∈ t i, p i o * X i o τ u, fun _ _ => rfl⟩
  have w115941 : ∀ c τ, Measurable (F c τ) := fun c τ => by
    rw [show F c τ = fun u => ∑ i, X i (c i) τ u from funext (hF c τ)]
    exact Finset.measurable_sum _ fun i _ => hXm i (c i) τ
  have w172889 : ∀ c τ, ∃ C : ℝ, ∀ u ≤ |T|, |F c τ u| ≤ C := fun c τ => by
    obtain ⟨C, hC⟩ := w057106 Finset.univ (fun i u => X i (c i) τ u) |T| fun i _ => w755456 i (c i) τ
    exact ⟨C, fun u hu => by rw [hF]; exact hC u hu⟩
  have w850081 : w318390 η φ w501155 num S w = M := by
    funext τ u
    rw [hM]
    unfold w318390
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp only [w876650, hXs, hps, mul_zero, zero_add]
    by_cases h : w501155 i = τ
    · subst h
      simp [w873002]
    · simp [w873002, h]
  have w894379 : ∀ c ∈ Fintype.piFinset t, w417772 sh K0 T (F c) ≤
      w917169 T (F c) * v296260 T (F c) / Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) +
        R * (1 + w917169 T (F c)) := by
    intro c hc
    have hmem : ∀ i, c i ∈ Finset.insertNone (S i) := fun i => by
      rw [← ht i]; exact Fintype.mem_piFinset.mp hc i
    have w513829 : ∀ i ∈ Finset.univ.filter (fun i => (c i).isSome), (c i).getD 0 ∈ S i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hi
      have h := hmem i
      rw [hs] at h ⊢
      exact Finset.some_mem_insertNone.mp h
    have h := hQ (Finset.univ.filter (fun i => (c i).isSome)) (fun i => (c i).getD 0) w513829
    have hcol : w577524 η φ (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => w501155 i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => num i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => (c i).getD 0) = F c := by
      funext τ u
      rw [hF]
      unfold w577524
      rw [Finset.sum_filter, Finset.sum_coe_sort (Finset.univ.filter (fun i => (c i).isSome))
        (fun i => if w501155 i = τ then
          w697876 η (φ τ ⌊(((c i).getD 0 : ℕ) : ℝ) * η⌋₊ (num i)) ((c i).getD 0) u else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hci : c i with _ | s
      · simp [w876650]
      · simp [hXs, w873002]
    have w032394 : ∑ i ∈ Finset.univ.filter (fun i => (c i).isSome), err i ((c i).getD 0) =
        ∑ i, Option.elim (c i) 0 (err i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases c i with _ | s <;> simp
    rw [hcol, w032394] at h
    exact h
  have w887421 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * w417772 sh K0 T (F c) =
      w417772 sh K0 T M := by
    unfold w417772
    conv_lhs => rw [w603847]
    refine Finset.sum_congr rfl fun q hq => ?_
    conv_lhs => rw [w603847]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hd : 1 / 2 < (j : ℝ) * Real.log q :=
      w463900 q (Finset.mem_filter.mp hq).2.1 j (Finset.mem_Icc.mp hj).1
    have w579870 : 0 ≤ (j : ℝ) * Real.log q := by linarith
    conv_lhs => rw [w661390]
    congr 1
    conv_lhs => rw [w603847]
    refine Finset.sum_congr rfl fun g _ => ?_
    conv_lhs => rw [w661390]
    congr 1
    conv_lhs => rw [w603847]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_congr rfl fun c _ => (intervalIntegral.integral_const_mul (∏ k, p k (c k)) _).symm,
      ← intervalIntegral.integral_finsetSum fun c _ => by
        obtain ⟨C, hC⟩ := w172889 c τ
        obtain ⟨D, hD⟩ := w172889 c (g ^ j * τ)
        exact (w168034 (w115941 c τ) (w115941 c _) w579870 hC hD).const_mul _]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have w922698 : ∑ i, (∑ o ∈ t i, p i o * X i o τ (u - j * Real.log q)) *
        (∑ o ∈ t i, p i o * X i o (g ^ j * τ) u) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun o ho => Finset.sum_eq_zero fun o' ho' => ?_
      have h0 := w307406 i o ho o' ho' _ hd τ (g ^ j * τ) u
      calc p i o * X i o τ (u - j * Real.log q) * (p i o' * X i o' (g ^ j * τ) u)
          = p i o * p i o' * (X i o τ (u - j * Real.log q) * X i o' (g ^ j * τ) u) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hz2 : ∑ i, ∑ o ∈ t i, p i o * (X i o τ (u - j * Real.log q) * X i o (g ^ j * τ) u) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun o ho => by
        rw [w307406 i o ho o ho _ hd τ (g ^ j * τ) u, mul_zero]
    calc ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) *
          (F c τ (u - j * Real.log q) * F c (g ^ j * τ) u * Real.exp (-u))
        = (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) *
            ((∑ i, X i (c i) τ (u - j * Real.log q)) * ∑ l, X l (c l) (g ^ j * τ) u)) *
              Real.exp (-u) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hF, hF]
          ring
      _ = M τ (u - j * Real.log q) * M (g ^ j * τ) u * Real.exp (-u) := by
          rw [w669420 t p hp1 (fun i o => X i o τ (u - j * Real.log q))
            (fun i o => X i o (g ^ j * τ) u), w922698, hz2, hM, hM]
          ring
  have w802460 : ∀ c, w917169 T (F c) = ∑ i, w917169 T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact w737217 _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => w755456 i (c i) τ)
  have w091560 : ∀ c, v296260 T (F c) = ∑ i, v296260 T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact w876153 _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => w755456 i (c i) τ)
  have w400271 : M = fun τ u => ∑ i, ∑ o ∈ t i, p i o * X i o τ u := funext fun τ => funext (hM τ)
  have w938519 : w917169 T M = ∑ i, ∑ o ∈ t i, p i o * w917169 T (X i o) := by
    rw [w400271, w737217 Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => w556062 i τ) (fun i _ τ => w099323 i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w737217 (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => w878539 i o τ)]
    exact Finset.sum_congr rfl fun o _ => w244093 T (p i o) (X i o)
  have w231732 : v296260 T M = ∑ i, ∑ o ∈ t i, p i o * v296260 T (X i o) := by
    rw [w400271, w876153 Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => w556062 i τ) (fun i _ τ => w099323 i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w876153 (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => w878539 i o τ)]
    exact Finset.sum_congr rfl fun o _ => w159767 T (p i o) (X i o)
  have w076856 : ∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k) = 1 := w793750 t p hp1
  have w400209 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * w917169 T (F c) = w917169 T M := by
    simp_rw [w802460]
    rw [w416813 t p hp1 (fun i o => w917169 T (X i o)), w938519]
  have w238992 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (w917169 T (F c) * v296260 T (F c)) =
      w917169 T M * v296260 T M -
        ∑ i, (∑ o ∈ t i, p i o * w917169 T (X i o)) * (∑ o ∈ t i, p i o * v296260 T (X i o)) +
        ∑ i, ∑ o ∈ t i, p i o * (w917169 T (X i o) * v296260 T (X i o)) := by
    simp_rw [w802460, w091560]
    rw [w669420 t p hp1 (fun i o => w917169 T (X i o)) (fun i o => v296260 T (X i o)),
      w938519, w231732]
  have w303042 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i) =
      ∑ i, ∑ s ∈ S i, w i s * err i s := by
    rw [w416813 t p hp1 (fun i o => Option.elim o 0 (err i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp [hps]
  have hAB : ∀ i, 0 ≤ (∑ o ∈ t i, p i o * w917169 T (X i o)) * (∑ o ∈ t i, p i o * v296260 T (X i o)) := by
    intro i
    rcases le_total 0 T with hT | hT
    · exact mul_nonneg
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((w910610 T (X i o) (w966046 i o)).2.1 hT).1)
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((w910610 T (X i o) (w966046 i o)).2.1 hT).2)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((w910610 T (X i o) (w966046 i o)).2.2 hT).1)
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((w910610 T (X i o) (w966046 i o)).2.2 hT).2)
  have hW : ∑ i, ∑ o ∈ t i, p i o * (w917169 T (X i o) * v296260 T (X i o)) =
      ∑ i, ∑ s ∈ S i, w i s * (w917169 T (w873002 η φ (w501155 i) (num i) s) *
        v296260 T (w873002 η φ (w501155 i) (num i) s)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : X i none = fun _ _ => 0 := funext fun τ => funext (w876650 i τ)
    have hs : ∀ s, X i (some s) = w873002 η φ (w501155 i) (num i) s := fun s =>
      funext fun τ => funext (hXs i s τ)
    rw [ht i, Finset.sum_insertNone, hn]
    simp [hs, hps, w917169]
  have hN : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have w980654 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * w417772 sh K0 T (F c) ≤
      ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (w917169 T (F c) * v296260 T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + w917169 T (F c))) :=
    Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (w894379 c hc) (hP0 c hc)
  have hsplit : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (w917169 T (F c) * v296260 T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + w917169 T (F c))) =
      (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (w917169 T (F c) * v296260 T (F c))) /
          Fintype.card G +
        (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i)) +
        R * (∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k)) +
        R * (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * w917169 T (F c)) := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have w060296 : ∑ i, ∑ s ∈ S i, w i s * (err i s +
        w917169 T (w873002 η φ (w501155 i) (num i) s) *
          v296260 T (w873002 η φ (w501155 i) (num i) s) / Fintype.card G) =
      ∑ i, ∑ s ∈ S i, w i s * err i s +
        (∑ i, ∑ s ∈ S i, w i s * (w917169 T (w873002 η φ (w501155 i) (num i) s) *
          v296260 T (w873002 η φ (w501155 i) (num i) s))) / Fintype.card G := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have w592988 : 0 ≤ (∑ i, (∑ o ∈ t i, p i o * w917169 T (X i o)) *
      (∑ o ∈ t i, p i o * v296260 T (X i o))) / Fintype.card G :=
    div_nonneg (Finset.sum_nonneg fun i _ => hAB i) hN
  rw [w850081, w060296, ← w887421]
  refine w980654.trans (le_of_eq_of_le hsplit ?_)
  have e : ∀ x y z n e r m : ℝ, (x - y + z) / n + e + r * 1 + r * m =
      x / n + (e + z / n) + r * (1 + m) - y / n := by
    intros; ring
  rw [w076856, w400209, w238992, w303042, hW, e]
  linarith

end w920300.w124839
