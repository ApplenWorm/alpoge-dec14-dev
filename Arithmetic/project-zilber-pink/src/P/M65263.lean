module
public import P.M04735
public import P.M91621

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112 w883580.w768344

theorem w840425 {q b k q₀ q' : ℕ} [NeZero q] [NeZero q₀] [NeZero q'] (hb : 2 ≤ b) (hbq : b ^ 4 ≤ q)
    (hq₀ : q₀ = Nat.sqrt q * b) (hq' : q' = q / Nat.sqrt q) {L : w131897 → ZMod q} (hL : w369767 L) :
    ∃ (X : w131897 → ZMod q₀) (Y : w131897 → ZMod q'), w369767 (v908891 X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ b → ∃ E E₀ : w131897 → ZMod m,
        w369767 (v908891 E E₀) ∧ Indep E₀ (v908891 (w136914 L) E) ∧
        v780494 (fun ω => E ω ≠ w398963 m (w136914 L) ω) ≤ (m : ℝ) / q ∧
        v780494 (fun ω => E₀ ω ≠ w398963 m (w136914 Y) ω) ≤ 3 * (m : ℝ) / b ∧
        ∀ v : ℕ, v ≤ k → v780494 (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          w398963 m (w136914 (v156606 X fun ω' => -(v : ℤ) * w136914 Y ω')) ω) ≤ (6 * (m : ℝ) + 2 * k) / b := by
  classical
  set Q := Nat.sqrt q with w880091
  have w604278 : b ^ 2 * b ^ 2 ≤ q := by
    calc b ^ 2 * b ^ 2 = b ^ 4 := by ring
      _ ≤ q := hbq
  have w802866 : b ^ 2 ≤ Q := Nat.le_sqrt.2 w604278
  have w917417 : b ≤ b ^ 2 := by nlinarith
  have w959584 : b ≤ Q := le_trans w917417 w802866
  have w038899 : Q * Q ≤ q := Nat.sqrt_le q
  have w943554 : 4 ≤ Q := by nlinarith
  have w826017 : Q ≤ q' := by rw [hq']; exact (Nat.le_div_iff_mul_le (by omega)).2 w038899
  have w694074 : Q * q' ≤ q := by rw [hq']; exact Nat.mul_div_le q Q
  have w318094 : q' ≤ 2 * Q := by
    rw [hq']
    apply Nat.div_le_of_le_mul
    have := Nat.lt_succ_sqrt q
    rw [← w880091, Nat.succ_eq_add_one] at this
    nlinarith
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero Q := ⟨by omega⟩
  obtain ⟨I, hI⟩ := hL.1
  obtain ⟨C, w261701, w385885, w792005, w698210⟩ := w945056 (ZMod b) I
  have w742565 := w963161 w698210
  obtain ⟨w459039, w585370, w110546, w739885, w916170⟩ := w945056 (ZMod Q × ZMod q') (I ∪ w261701)
  have w179301 := w963161 w916170
  have w850461 := Finset.disjoint_union_left.1 w110546
  let w725095 : ℕ → ZMod Q × ZMod q' := fun v => (((v % Q : ℕ) : ZMod Q), ((v / Q : ℕ) : ZMod q'))
  have w366929 : ∀ c, ∃ v, v < Q * q' ∧ w725095 v = c ∧ ∀ v', v' < Q * q' → w725095 v' = c → v' = v := by
    rintro ⟨a, w128421⟩
    have ha := ZMod.val_lt a
    have hbb' := ZMod.val_lt w128421
    refine ⟨a.val + Q * w128421.val, by nlinarith [Nat.mul_le_mul_left Q hbb'], ?_, ?_⟩
    · simp only [w725095, Prod.mk.injEq]
      constructor
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, ZMod.natCast_zmod_val]
      · rw [Nat.add_mul_div_left _ _ (by omega : 0 < Q), Nat.div_eq_of_lt ha, zero_add, ZMod.natCast_zmod_val]
    · intro v' hv' e
      simp only [w725095, Prod.mk.injEq] at e
      have e1 : v' % Q = a.val := by rw [← e.1, ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega))]
      have e2 : v' / Q = w128421.val := by rw [← e.2, ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul hv')]
      rw [← e1, ← e2, Nat.mod_add_div]
  let AB := w990048 (Q * q') 1 w725095 L w459039
  have w861342 : w369767 AB := w751670 (u := 1) (by simp [ZMod.card]) (by simpa using w694074) w366929 hL w739885
    (w188743 hI w179301 w850461.1)
  have w637475 : DependsOn AB ((I ∪ w585370 : Finset v642603) : Set v642603) := w384650 _ _ _ hI w179301
  let A : w131897 → ZMod Q := fun ω => (AB ω).1
  let B : w131897 → ZMod q' := fun ω => (AB ω).2
  have w961398 : ∀ ω, (L ω).val < Q * q' → (L ω).val = (A ω).val + Q * (B ω).val := by
    intro ω h
    have h' : (L ω).val < Q * q' * 1 := by simpa using h
    simp only [A, B, AB, w762365 h', Nat.mod_eq_of_lt h, w725095]
    rw [ZMod.val_cast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul h)]
    exact (Nat.mod_add_div _ _).symm
  let X : w131897 → ZMod q₀ := fun ω => (((A ω).val + Q * (C ω).val : ℕ) : ZMod q₀)
  let Y : w131897 → ZMod q' := fun ω => B ω - (((C ω).val : ℕ) : ZMod q')
  have w472866 : w369767 (v908891 AB C) := w250976.2 ⟨w861342, w792005, w188743 w637475 w742565 (by
    rw [Finset.disjoint_union_left]; exact ⟨w385885, w850461.2.symm⟩)⟩
  have hlt : ∀ (a : ZMod Q) (c : ZMod b), a.val + Q * c.val < q₀ := by
    intro a c
    rw [hq₀]
    have h1 := ZMod.val_lt a
    have h2 := ZMod.val_lt c
    nlinarith [Nat.mul_le_mul_left Q h2]
  let G : (ZMod Q × ZMod q') × ZMod b → ZMod q₀ × ZMod q' := fun x =>
    (((x.1.1.val + Q * x.2.val : ℕ) : ZMod q₀), x.1.2 - ((x.2.val : ℕ) : ZMod q'))
  have hG : Function.Injective G := by
    rintro ⟨⟨a, w128421⟩, c⟩ ⟨⟨a', w518684⟩, c'⟩ h
    simp only [G, Prod.mk.injEq] at h
    have e := congrArg ZMod.val h.1
    rw [ZMod.val_cast_of_lt (hlt a c), ZMod.val_cast_of_lt (hlt a' c')] at e
    have w307765 : 0 < Q := by omega
    have w986238 : a.val = a'.val := by
      have := congrArg (· % Q) e
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a),
        Nat.mod_eq_of_lt (ZMod.val_lt a')] using this
    have w382967 : c.val = c'.val := by
      have := congrArg (· / Q) e
      simpa [Nat.add_mul_div_left _ _ w307765, Nat.div_eq_of_lt (ZMod.val_lt a),
        Nat.div_eq_of_lt (ZMod.val_lt a')] using this
    have ha : a = a' := ZMod.val_injective _ w986238
    have hc : c = c' := ZMod.val_injective _ w382967
    subst ha hc
    have hb' : w128421 = w518684 := by simpa using h.2
    rw [hb']
  have hcard : Fintype.card ((ZMod Q × ZMod q') × ZMod b) = Fintype.card (ZMod q₀ × ZMod q') := by
    simp only [Fintype.card_prod, ZMod.card, hq₀]
    ring
  let w659517 := Equiv.ofBijective G ((Fintype.bijective_iff_injective_and_card G).2 ⟨hG, hcard⟩)
  refine ⟨X, Y, w523873 w472866 w659517, ?_⟩
  intro m _ hmb
  have hm0 : 0 < m := NeZero.pos m
  obtain ⟨w801853, w485400, w177687, w084967, w011247⟩ := w945056 (ZMod m) (I ∪ w261701 ∪ w585370)
  have w824177 := w963161 w011247
  obtain ⟨FC, JD, w811978, w347545, w782710⟩ := w945056 (ZMod m) (I ∪ w261701 ∪ w585370 ∪ w485400)
  have w143936 := w963161 w782710
  let w184657 : ℕ → ZMod m := fun v => (v : ZMod m)
  have w680730 : ∀ c : ZMod m, ∃ v, v < m ∧ w184657 v = c ∧ ∀ v', v' < m → w184657 v' = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    have h := ZMod.val_cast_of_lt hv'
    rw [← e]
    exact h.symm
  let E := w990048 m (q / m) w184657 L w801853
  let w151962 := w990048 m (b / m) w184657 C FC
  let E₀ : w131897 → ZMod m := fun ω => (((B ω).val : ℕ) : ZMod m) - w151962 ω
  have hIE : Disjoint I w485400 := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) w177687
  have hCD : Disjoint w261701 JD := Finset.disjoint_of_subset_left (by intro x hx; simp [hx]) w811978
  have w904687 : w369767 E := w751670 (ZMod.card m) (Nat.mul_div_le q m) w680730 hL w084967
    (w188743 hI w824177 hIE)
  have w424071 : w369767 w151962 := w751670 (ZMod.card m) (Nat.mul_div_le b m) w680730 w792005 w347545
    (w188743 w742565 w143936 hCD)
  have w426862 : DependsOn E ((I ∪ w485400 : Finset v642603) : Set v642603) := w384650 _ _ _ hI w824177
  have w178612 : DependsOn w151962 ((w261701 ∪ JD : Finset v642603) : Set v642603) := w384650 _ _ _ w742565 w143936
  let Z : w131897 → (ℤ × ZMod m) × ZMod q' := fun ω => ((w136914 L ω, E ω), B ω)
  have w675658 : DependsOn Z ((I ∪ w485400 ∪ w585370 : Finset v642603) : Set v642603) := by
    intro x y h
    have h1 : L x = L y := hI fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h2 : E x = E y := w426862 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    have h3 : AB x = AB y := w637475 fun i hi => h i (by
      simp only [Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
    simp only [Z, w136914, B, h1, h2, h3]
  have w522437 : Disjoint (I ∪ w485400 ∪ w585370) (w261701 ∪ JD) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_union] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> rcases h2 with h2 | h2
    · exact Finset.disjoint_left.1 w385885 h1 h2
    · exact Finset.disjoint_left.1 w811978 (by simp [h1]) h2
    · exact Finset.disjoint_left.1 w177687 (by simp [h2]) h1
    · exact Finset.disjoint_left.1 w811978 (by simp [h1]) h2
    · exact Finset.disjoint_left.1 w110546 (by simp [h2]) h1
    · exact Finset.disjoint_left.1 w811978 (by simp [h1]) h2
  have w263854 : Indep w151962 Z := w188743 w178612 w675658 w522437.symm
  have w800729 := Indep.w381272 w424071 w263854 fun z => Equiv.subLeft ((((z.2).val : ℕ) : ZMod m))
  have w102753 : w369767 E₀ := w800729.1
  have w503743 : Indep E₀ Z := w800729.2
  have w868525 : Indep E₀ (v908891 (w136914 L) E) :=
    Indep.mono w503743 (w656511 E₀) fun ω ω' h => congrArg Prod.fst h
  have w978952 : Indep E E₀ :=
    (Indep.mono w503743 (w656511 E₀) fun ω ω' h => congrArg (fun z => z.1.2) h).symm
  refine ⟨E, E₀, w250976.2 ⟨w904687, w102753, w978952⟩, w868525, ?_⟩
  have hLE : ∀ ω, (L ω).val < m * (q / m) → E ω = ((L ω).val : ZMod m) := by
    intro ω h
    simp only [E, w762365 h, w184657, ZMod.natCast_mod]
  have w929999 : ∀ ω, (C ω).val < m * (b / m) → w151962 ω = ((C ω).val : ZMod m) := by
    intro ω h
    simp only [w151962, w762365 h, w184657, ZMod.natCast_mod]
  have hY : ∀ ω, (C ω).val ≤ (B ω).val → w136914 Y ω = (((B ω).val - (C ω).val : ℕ) : ℤ) := by
    intro ω h
    have e : Y ω = (((B ω).val - (C ω).val : ℕ) : ZMod q') := by
      simp only [Y]
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    simp only [w136914]
    rw [e, ZMod.val_cast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _))]
  have w955620 : w369767 B := w949131 (E := A) (E' := B) w861342
  have w480655 : 0 < q := NeZero.pos q
  have w743982 : 0 < b := by omega
  have w492324 : 0 < q' := by omega
  have w627301 : v780494 (fun ω => Q * q' ≤ (L ω).val) ≤ (m : ℝ) / b := by
    rw [w647084 hL w694074]
    apply w648864 w480655 w743982
    have h1 : q - Q * q' < Q := by
      rw [hq', ← Nat.mod_eq_sub_mul_div]
      exact Nat.mod_lt _ (by omega)
    calc (q - Q * q') * b ≤ Q * b := Nat.mul_le_mul_right _ h1.le
      _ ≤ Q * Q := Nat.mul_le_mul_left _ w959584
      _ ≤ q := w038899
      _ ≤ m * q := Nat.le_mul_of_pos_left q hm0
  have w245098 : ∀ n, n - m * (n / m) ≤ m := fun n => by
    rw [← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt _ hm0).le
  have w618626 : v780494 (fun ω => m * (q / m) ≤ (L ω).val) ≤ (m : ℝ) / q := by
    rw [w647084 hL (Nat.mul_div_le q m)]
    exact w648864 w480655 w480655 (Nat.mul_le_mul_right _ (w245098 q))
  have w003152 : b ≤ q := by nlinarith
  have w290368 : (m : ℝ) / q ≤ (m : ℝ) / b :=
    w648864 w480655 w743982 (Nat.mul_le_mul_left _ w003152)
  have w336823 : v780494 (fun ω => m * (b / m) ≤ (C ω).val) ≤ (m : ℝ) / b := by
    rw [w647084 w792005 (Nat.mul_div_le b m)]
    exact w648864 w743982 w743982 (Nat.mul_le_mul_right _ (w245098 b))
  have w273527 : v780494 (fun ω => (B ω).val < (C ω).val) ≤ (m : ℝ) / b := by
    refine (w353075 fun ω h => lt_trans h (ZMod.val_lt (C ω))).trans ?_
    rw [w292317 w955620 (le_trans w959584 w826017)]
    apply w648864 w492324 w743982
    calc b * b = b ^ 2 := by ring
      _ ≤ q' := le_trans w802866 w826017
      _ ≤ m * q' := Nat.le_mul_of_pos_left q' hm0
  have w657369 : v780494 (fun ω => (C ω).val < 2 * k) ≤ 2 * (k : ℝ) / b := by
    by_cases h : 2 * k ≤ b
    · rw [w292317 w792005 h]
      push_cast
      rfl
    · refine (w019106 _).trans ?_
      rw [le_div_iff₀ (by exact_mod_cast w743982)]
      have : (b : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : b ≤ 2 * k)
      linarith
  have w153981 : 0 ≤ (m : ℝ) / b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (w353075 fun ω h => ?_).trans w618626
    by_contra hc
    push_neg at hc
    exact h (by rw [hLE ω hc]; simp [w398963, w136914])
  · have w327349 : ∀ ω, (C ω).val ≤ (B ω).val → (C ω).val < m * (b / m) → E₀ ω = w398963 m (w136914 Y) ω := by
      intro ω h1 h2
      show (((B ω).val : ℕ) : ZMod m) - w151962 ω = ((w136914 Y ω : ℤ) : ZMod m)
      rw [w929999 ω h2, hY ω h1, Int.cast_natCast, Nat.cast_sub h1]
    refine (w353075 (B := fun ω => (B ω).val < (C ω).val ∨ m * (b / m) ≤ (C ω).val)
      fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (w327349 ω hc.1 hc.2)
    · have h := w735269 (fun ω => (B ω).val < (C ω).val) (fun ω => m * (b / m) ≤ (C ω).val)
      have e : 3 * (m : ℝ) / b = 3 * ((m : ℝ) / b) := by ring
      rw [e]
      linarith
  · intro v w573381
    have w747449 : ∀ ω, (L ω).val < Q * q' → (L ω).val < m * (q / m) → (C ω).val < m * (b / m) →
        (C ω).val ≤ (B ω).val → 2 * k ≤ (C ω).val →
        E ω - ((Q + v : ℕ) : ZMod m) * E₀ ω = w398963 m (w136914 (v156606 X fun ω' => -(v : ℤ) * w136914 Y ω')) ω := by
      intro ω h1 h2 h3 h4 h5
      have hl := w961398 ω h1
      have w420287 : (B ω).val < q' := ZMod.val_lt _
      have w069565 : v * ((B ω).val - (C ω).val) ≤ (A ω).val + Q * (C ω).val := by
        have hs : (B ω).val - (C ω).val ≤ q' := by omega
        have w674330 : v * ((B ω).val - (C ω).val) ≤ k * q' := Nat.mul_le_mul w573381 hs
        have w399631 : k * q' ≤ k * (2 * Q) := Nat.mul_le_mul_left k w318094
        have w514551 : k * (2 * Q) ≤ Q * (C ω).val := by nlinarith
        omega
      have hN : (A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) < q₀ :=
        lt_of_le_of_lt (Nat.sub_le _ _) (hlt (A ω) (C ω))
      have w800729 : v156606 X (fun ω' => -(v : ℤ) * w136914 Y ω') ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod q₀) := by
        show X ω + ((-(v : ℤ) * w136914 Y ω : ℤ) : ZMod q₀) = _
        rw [hY ω h4, Nat.cast_sub w069565]
        simp only [X]
        push_cast
        ring
      have hR : w398963 m (w136914 (v156606 X fun ω' => -(v : ℤ) * w136914 Y ω')) ω =
          (((A ω).val + Q * (C ω).val - v * ((B ω).val - (C ω).val) : ℕ) : ZMod m) := by
        show ((((v156606 X (fun ω' => -(v : ℤ) * w136914 Y ω') ω).val : ℕ) : ℤ) : ZMod m) = _
        rw [w800729, ZMod.val_cast_of_lt hN, Int.cast_natCast]
      rw [hR, hLE ω h2]
      show ((L ω).val : ZMod m) - ((Q + v : ℕ) : ZMod m) * ((((B ω).val : ℕ) : ZMod m) - w151962 ω) = _
      rw [w929999 ω h3, hl, Nat.cast_sub w069565, Nat.cast_mul, Nat.cast_sub h4]
      push_cast
      ring
    refine (w353075 (B := fun ω => (((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) ∨ (C ω).val < 2 * k) fun ω h => ?_).trans ?_
    · by_contra hc
      push_neg at hc
      exact h (w747449 ω hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2)
    · have h1 := w735269 (fun ω => ((Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) ∨ (B ω).val < (C ω).val) (fun ω => (C ω).val < 2 * k)
      have h2 := w735269 (fun ω => (Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val) ∨
        m * (b / m) ≤ (C ω).val) (fun ω => (B ω).val < (C ω).val)
      have h3 := w735269 (fun ω => Q * q' ≤ (L ω).val ∨ m * (q / m) ≤ (L ω).val)
        (fun ω => m * (b / m) ≤ (C ω).val)
      have h4 := w735269 (fun ω => Q * q' ≤ (L ω).val) (fun ω => m * (q / m) ≤ (L ω).val)
      beta_reduce at h1 h2 h3 h4
      have e : (6 * (m : ℝ) + 2 * k) / b = 6 * ((m : ℝ) / b) + 2 * (k : ℝ) / b := by ring
      rw [e]
      linarith


end w883580
