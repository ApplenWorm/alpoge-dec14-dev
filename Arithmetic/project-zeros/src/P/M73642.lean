module

public import P.M48366
public import P.M08298
public import P.M19271
public import P.M38826
public import P.M52545
public import P.M83637
public import P.M37323
public import P.M19347
public import P.M14974
public import P.M73837
public import P.M03816

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w678941

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem w686576 {q' : ℕ} [NeZero q'] (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc) (_J : w.w514595 sc Q a) {ζ : w551197 w sc q a} {ζ' : w551197 w sc q' a}
    (hζ : w464626 ζ) (hζ' : w464626 ζ') {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'}
    (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ w851296 w.A.tow058570 Z)
      (ζ'.Y X' ⊞₂ w851296 w.A.tow058570 Z) ≤ v670591 sc 2 := by
  classical
  obtain ⟨w879478, he, w738180⟩ := w345026 hT w869645
  set W := w.A.tow058570 with hW
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w944487 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w402867 : (q' : ℝ) ≤ q := by nlinarith
  have w706351 : q' ≤ q := by exact_mod_cast w402867
  have w071167 : (q : ℝ) ≤ Q := by nlinarith
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q := le_trans (by nlinarith) hQ
  have w142431 : Real.log q ≤ Real.log Q := Real.log_le_log w190203 w071167
  have w658382 : Real.log (Fintype.card (ZMod Q × ZMod q)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne q)]
    linarith
  set c : w131897 → ZMod q × ZMod q' := v908891 Z X' with w215133
  have hcU : w369767 c := w437781
  have w512847 : w369767 Z := w063112.w812984 hcU
  have w466938 : Indep Z X' := ((w250976).1 hcU).2.2
  obtain ⟨B, hB, hBc⟩ := w264918 (ZMod Q) hcU.1
  set X : w131897 → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with w591429
  have w327966 : w704569 X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have w651203 : w369767 X :=
    (Indep.w381272 w512847 w466938 fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)).1
  have w388489 := Indep.w381272 hB hBc fun y : ZMod q × ZMod q' => Equiv.addRight ((y.1.val : ℕ) : ZMod Q)
  set B' : w131897 → ZMod Q := fun o => B o + ((Z o).val : ZMod Q) with w459324
  have w675061 : w369767 B' := w388489.1
  have w344089 : Indep B' c := w388489.2
  have w653573 := Indep.w381272 hB hBc fun y : ZMod q × ZMod q' =>
    Equiv.addRight (((y.1.val : ℕ) : ZMod Q) + ((y.2.val : ℕ) : ZMod Q) -
      (((y.1 + ((y.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q))
  set B₁ : w131897 → ZMod Q := fun o => B o + (((Z o).val : ZMod Q) + ((X' o).val : ZMod Q) - ((X o).val : ZMod Q))
    with w518794
  have w255498 : w369767 B₁ := w653573.1
  have w737710 : Indep B₁ c := w653573.2
  have hU : v156606 B₁ (w136914 X) = v156606 B' (w136914 X') := by
    funext o
    simp only [v156606, w136914, B₁, B', Int.cast_natCast]
    ring
  have w130188 : Indep B₁ Z := Indep.mono w737710 (w063112.w656511 _) (w063112.w918754 Z X')
  have w987637 : Indep B' Z := Indep.mono w344089 (w063112.w656511 _) (w063112.w918754 Z X')
  have w851800 := (w878789 (W := W) w130188).1
  have w892695 := (w878789 (W := W) w987637).1
  have sY := Indep.w381272 w255498 w130188 fun z : ZMod q => Equiv.addRight ((z.val : ℕ) : ZMod Q)
  set Y₁ : w131897 → ZMod Q × ZMod q := v908891 (fun o => B₁ o + ((Z o).val : ZMod Q)) Z with w019538
  have w944207 : w369767 Y₁ := (w250976).2 ⟨sY.1, w512847, sY.2⟩
  have w926157 : w369767 (v908891 B' Z) := (w250976).2 ⟨w675061, w512847, w987637⟩
  have w571078 : w851296 W (v908891 B₁ Z) = w851296 W Y₁ := by
    apply w715882
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Y₁] at h1 h2
      rw [h2] at h1
      show (B₁ ω, Z ω) = (B₁ ω', Z ω')
      rw [add_right_cancel h1, h2]
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B₁ ω' + ((Z ω').val : ZMod Q), Z ω')
      rw [h1, h2]
  set A : Finset (ZMod q) := Finset.univ.filter (fun z : ZMod q => q - q' ≤ z.val) with hA
  have w463607 : A.card ≤ q' := by
    have := Finset.card_le_card_of_injOn (s := A) (t := Finset.range q') (fun z : ZMod q => z.val - (q - q'))
      (by
        intro z hz
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_coe, Finset.mem_range]
        have := ZMod.val_lt z
        omega)
      (by
        intro z hz z' hz' h
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
        apply ZMod.val_injective
        simp only at h
        omega)
    simpa using this
  have w000881 : ∀ ω, Y₁ ω ≠ v908891 B' Z ω → Z ω ∈ A := by
    intro ω w713276
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    rw [not_le] at hlt
    apply w713276
    have w792381 : (X' ω).val < q' := ZMod.val_lt _
    have hsum : (Z ω).val + (X' ω).val < q := by omega
    have w944510 : (X ω).val = (Z ω).val + (X' ω).val := by
      simp only [X]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le w792381 w706351),
        Nat.mod_eq_of_lt hsum]
    show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B' ω, Z ω)
    refine Prod.ext ?_ rfl
    show B₁ ω + ((Z ω).val : ZMod Q) = B' ω
    simp only [B₁, B', w944510, Nat.cast_add]
    ring
  have hpr : v780494 (fun ω => Y₁ ω ≠ v908891 B' Z ω) ≤ (sc.T ^ 4)⁻¹ := by
    have h4 : (q' : ℝ) ≤ (sc.T ^ 4)⁻¹ * q := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hq
    have w539986 : (A.card : ℝ) ≤ q' := by exact_mod_cast w463607
    calc v780494 (fun ω => Y₁ ω ≠ v908891 B' Z ω) ≤ v780494 (fun ω => Z ω ∈ A) := w357961.w075803.w110713.w344807 w000881
      _ ≤ A.card / Fintype.card (ZMod q) := w357961.w075803.w110713.w856947 w512847 A
      _ ≤ (sc.T ^ 4)⁻¹ := by
        rw [ZMod.card, div_le_iff₀ w190203]
        linarith
  have w545560 : sc.T ≤ sc.T ^ 4 := le_self_pow₀ w857782 (by norm_num)
  have hτ2 : (sc.T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have w472331 := w545772 W w944207.1 w926157.1 hpr hτ2 w658382
  have w703794 : w176568 (sc.T ^ 4)⁻¹ sc.T ≤ 3 * sc.T⁻¹ := by
    apply w101608 (by positivity) (by positivity) hτ2
    · rw [inv_pow]
      have := inv_pos.2 (pow_pos w404670 4)
      linarith
    · apply w067379 (by positivity) w404670.le
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ w857782 (by norm_num)
  have w571141 : dist (w851296 W B₁ ⊞₂ w851296 W Z) (w851296 W B' ⊞₂ w851296 W Z) ≤ 6 / sc.T := by
    rw [← w851800, ← w892695, w571078]
    calc _ ≤ 2 * w176568 (sc.T ^ 4)⁻¹ sc.T := w472331
      _ ≤ 2 * (3 * sc.T⁻¹) := by linarith
      _ = 6 / sc.T := by ring
  exact (v537254 w879478 he w738180 hQ hQ' w658382 _J hζ hζ' hcU w651203 w327966 w255498 w737710 w675061 w344089 hU w571141).trans
    (w514129 sc.T hT.1 le_rfl)

theorem w436484 {q' r : ℕ} [NeZero q'] [NeZero r] [NeZero (q' * r)]
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q' * r) (hQ : ((q' * r : ℕ) : ℝ) * sc.T ^ 10 ≤ Q)
    (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc) (_J : w.w514595 sc Q a) {ζ : w551197 w sc (q' * r) a}
    {ζ' : w551197 w sc q' a} (hζ : w464626 ζ) (hζ' : w464626 ζ') {V : w131897 → ZMod r} {D : w131897 → ZMod q'}
    (w415589 : w369767 fun o => (V o, D o)) :
    dist (ζ.Y (fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r))) ⊞₂ w851296 w.A.tow058570 V)
      (ζ'.Y D ⊞₂ w851296 w.A.tow058570 V) ≤ v670591 sc 2 := by
  classical
  obtain ⟨w879478, he, w738180⟩ := w345026 hT w869645
  set W := w.A.tow058570 with hW
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have w693152 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have w291209 : ((q' * r : ℕ) : ℝ) = (q' : ℝ) * r := by push_cast; ring
  rw [w291209] at hQ
  have w573477 : (q' : ℝ) ≤ q' * r := le_mul_of_one_le_right (by linarith) hr1
  have w630936 : (r : ℝ) ≤ q' * r := le_mul_of_one_le_left (by linarith) w693152
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right w573477 (by positivity)) hQ
  have w655215 : (r : ℝ) ≤ Q := le_trans (w630936.trans (le_mul_of_one_le_right (by positivity) w957931)) hQ
  have w463900 : Real.log (Fintype.card (ZMod Q × ZMod r)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne r)]
    have := Real.log_le_log (by linarith) w655215
    linarith
  rw [← w291209] at hQ
  set c : w131897 → ZMod r × ZMod q' := v908891 V D with w215133
  have hcU : w369767 c := w415589
  have hV : w369767 V := w063112.w812984 hcU
  obtain ⟨B, hB, hBc⟩ := w264918 (ZMod Q) hcU.1
  have hlt : ∀ (v : ZMod r) (d : ZMod q'), q' * v.val + d.val < q' * r := by
    intro v d
    have h1 := ZMod.val_lt d
    have h2 : v.val + 1 ≤ r := ZMod.val_lt v
    calc q' * v.val + d.val < q' * v.val + q' := by omega
      _ = q' * (v.val + 1) := by ring
      _ ≤ q' * r := Nat.mul_le_mul_left _ h2
  set f : ZMod r × ZMod q' → ZMod (q' * r) := fun y => ((q' * y.1.val + y.2.val : ℕ) : ZMod (q' * r))
    with hf
  have w100693 : ∀ y, (f y).val = q' * y.1.val + y.2.val := fun y => by
    simp only [f]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt y.1 y.2)]
  have hfinj : Function.Injective f := by
    intro y y' h
    have w492324 : 0 < q' := Nat.pos_of_ne_zero (NeZero.ne q')
    have e : q' * y.1.val + y.2.val = q' * y'.1.val + y'.2.val := (w100693 y).symm.trans (h ▸ w100693 y')
    have w779527 : y.2.val = y'.2.val := by
      have e' : y.1.val * q' + y.2.val = y'.1.val * q' + y'.2.val := by rw [mul_comm _ q', mul_comm _ q']; exact e
      have := congrArg (· % q') e'
      rwa [Nat.mul_add_mod_of_lt (ZMod.val_lt _), Nat.mul_add_mod_of_lt (ZMod.val_lt _)] at this
    have w986238 : y.1.val = y'.1.val := by
      have := congrArg (· / q') e
      rwa [Nat.mul_add_div w492324, Nat.mul_add_div w492324, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at this
    exact Prod.ext (ZMod.val_injective _ w986238) (ZMod.val_injective _ w779527)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [ZMod.card, mul_comm]⟩
  set X : w131897 → ZMod (q' * r) := fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r)) with w591429
  have w651203 : w369767 X := w063112.w523873 hcU (Equiv.ofBijective f hfbij)
  have w944510 : ∀ o, (X o).val = q' * (V o).val + (D o).val := fun o => w100693 (V o, D o)
  have w327966 : w704569 X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have w388489 := Indep.w381272 hB hBc fun y : ZMod r × ZMod q' => Equiv.addRight ((q' * y.1.val : ℕ) : ZMod Q)
  set B' : w131897 → ZMod Q := fun o => B o + ((q' * (V o).val : ℕ) : ZMod Q) with w459324
  have w675061 : w369767 B' := w388489.1
  have w344089 : Indep B' c := w388489.2
  have hU : v156606 B (w136914 X) = v156606 B' (w136914 D) := by
    funext o
    show B o + (((X o).val : ℤ) : ZMod Q) = (B o + ((q' * (V o).val : ℕ) : ZMod Q)) + (((D o).val : ℤ) : ZMod Q)
    rw [w944510 o]
    push_cast
    ring
  have w648258 : Indep B V := Indep.mono hBc (w063112.w656511 _) (w063112.w918754 V D)
  have w778547 : Indep B' V := Indep.mono w344089 (w063112.w656511 _) (w063112.w918754 V D)
  have hδ : dist (w851296 W B ⊞₂ w851296 W V) (w851296 W B' ⊞₂ w851296 W V) ≤ 0 := by
    rw [← (w878789 (W := W) w648258).1, ← (w878789 (W := W) w778547).1]
    have hcg : w851296 W (v908891 B V) = w851296 W (v908891 B' V) := by
      apply w715882
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [B'] at h1 h2
        rw [h2] at h1
        show (B ω, V ω) = (B ω', V ω')
        rw [add_right_cancel h1, h2]
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        show (B ω + ((q' * (V ω).val : ℕ) : ZMod Q), V ω) = (B ω' + ((q' * (V ω').val : ℕ) : ZMod Q), V ω')
        rw [h1, h2]
    rw [hcg, dist_self]
  exact (v537254 w879478 he w738180 hQ hQ' w463900 _J hζ hζ' hcU w651203 w327966 hB hBc w675061 w344089 hU hδ).trans
    (w514129 sc.T hT.1 (by positivity))

end w920300.w648824
