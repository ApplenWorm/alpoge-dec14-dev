module

public import P.M70871
public import P.M51577
public import P.M49943
public import P.M24752
public import P.M05123
public import P.M64431
public import P.M01786
public import P.M16394
public import P.M01095
public import P.M50305
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace v696134

theorem w763269 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → w131897 → ZMod (q α)} (hX : w369767 fun o α => X α o) (P : Nat.Primes) (n : ℕ) {τ : ℝ}
    (hτ : τ ≤ 1) (hq : ∀ α, ((P : ℕ) : ℝ) ^ n ≤ τ * q α) :
    ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w369767 (fun o α => E α o) ∧
      ∀ α, v780494 (fun o => E α o ≠ w398963 ((P : ℕ) ^ n) (w136914 (X α)) o) ≤ τ := by
  obtain ⟨w673151, hIX⟩ := hX.1
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have w125084 : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have w190203 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
    have h1 : τ * q α ≤ q α := by nlinarith
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := (hq α).trans h1
    exact_mod_cast this
  obtain ⟨E, Q, w089491, -, hpr⟩ := w883580.w327327 hX (Z := fun _ : w131897 => ()) ⟨∅, fun _ _ _ => rfl⟩
    (w188743 hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) w125084
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : w369767 (v908891 (fun o α => E α o) (fun o α => Q α o)) := w063112.w523873 w089491 e
  refine ⟨E, w063112.w812984 hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ w398963 ((P : ℕ) ^ n) (w136914 (X α)) o} ⊆
      {o | w136914 (X α) o ≠ w136914 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [w398963]
    rw [heq]
    simp only [w357961.w080701.w136914, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have w190203 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  calc v780494 (fun o => E α o ≠ w398963 ((P : ℕ) ^ n) (w136914 (X α)) o)
      ≤ v780494 (fun o => w136914 (X α) o ≠ w136914 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) :=
        measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ τ := by
      rw [div_le_iff₀ w190203]
      push_cast
      exact hq α

theorem w120621 {N G e Λ : ℝ} (hN : 1 ≤ N) (w729139 : N ≤ G) (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) / e ^ 3
      ≤ Λ := by
  set S := N * (G + 2) with hS
  have hS0 : 0 < S := by positivity
  have w578794 : 3 ≤ S := by nlinarith
  have hS2 : S ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right w729139 (by linarith)
    nlinarith
  have hx : 0 < 2 * S / e := by positivity
  have w262360 : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg (by rw [le_div_iff₀ he]; nlinarith)
  have hL : Real.log (2 * S / e) ≤ 4 * G ^ 2 / e := by
    have h1 : Real.log (2 * S / e) ≤ 2 * S / e := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) he.le)
  have w360284 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by linarith) w729139 3
  have w736210 : 0 ≤ G := by linarith
  have w534712 : G ^ 2 ≤ G ^ 5 / e := by
    have h1 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans (le_div_self (by positivity) he he1)
  have hH : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * (G ^ 5 / e) := by
    have h1 : N * G ≤ G ^ 2 := by nlinarith
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left w729139 (by norm_num)) hS2 hS0.le (by positivity)) hL w262360
        (by positivity)
    have h3 : 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 16000 * (G ^ 5 / e) := by ring
    linarith
  have w152520 : 0 ≤ N * G + 2000 * N * S * Real.log (2 * S / e) := by positivity
  have hP : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤
      8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by norm_num)) w360284 (by positivity) (by positivity)) hH
      w152520 (by positivity)
  have w833019 : (256016 : ℝ) ≤ G ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have w904120 : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  refine le_trans ?_ hΛ
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hP (by positivity)
    _ = 256016 * G ^ 10 / e ^ 4 := by field_simp; ring
    _ ≤ (G / e) ^ 20 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 256016 * G ^ 10 * e ^ 20 ≤ 256016 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_left w904120 (by positivity)
        _ ≤ G ^ 10 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w833019 (by positivity)) (by positivity)
        _ = G ^ 20 * e ^ 4 := by ring

theorem w608361 {S : ℝ} (hS : 100 ≤ S) (j k : ℕ) (hjk : j + 5 ≤ k) : 22 * S * S⁻¹ ^ k ≤ S⁻¹ ^ j := by
  have hS0 : 0 < S := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.2 hS0
  have hu : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 4 + 1 + t := ⟨k - (j + 5), by omega⟩
  have w240064 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have h4 : S⁻¹ ^ 4 ≤ 100⁻¹ ^ 4 := pow_le_pow_left₀ hu0.le hu 4
  have ht : S⁻¹ ^ t ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have hj : 0 ≤ S⁻¹ ^ j := by positivity
  have e1 : 22 * S * S⁻¹ ^ (j + 4 + 1 + t) = 22 * (S * S⁻¹) * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t := by ring
  rw [e1, w240064]
  have w360717 : 22 * S⁻¹ ^ 4 ≤ 1 := by nlinarith
  calc 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t ≤ 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * 1 := by gcongr
    _ = S⁻¹ ^ j * (22 * S⁻¹ ^ 4) := by ring
    _ ≤ S⁻¹ ^ j * 1 := mul_le_mul_of_nonneg_left w360717 hj
    _ = S⁻¹ ^ j := mul_one _

end v696134

theorem w913209 {w : w883580.w178017} {sc : w816080} {S G : ℝ} (hreg : w913560 sc.ω S G) (hST : S ≤ sc.T)
    (w110354 : sc.e ≤ S⁻¹ ^ 14) (w568438 : sc.τ ≤ v918804 S) {σ : Type} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w323743 sc.ω S sc.n q)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : w263960 sc.ω S sc.n fun _ => a) (J : ∀ α, w.w514595 sc (q α) (a α))
    {R D ε : ℝ} (hR : R ≤ S ^ 7) (hD : D ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (h : w.w839363 J R D ε)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = (Fintype.card σ : ℝ) ^ (-(1 / 2 : ℝ))) :
    w.v753664 sc.ω S sc.n (fun _ α => c₀ • a α) q (c₀ * D) (ε + 1 / S) := by
  classical
  intro X hX
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have w790653 : (Fintype.card σ : ℝ) ≤ S := ha.2.1
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 := sc.w840497.trans
    (pow_le_one₀ (div_nonneg hep.le (by linarith)) ((div_le_self hep.le (by linarith)).trans he1))
  have w682388 : sc.τ ≤ 4 * v918804 S := by
    have : 0 ≤ w883580.v918804 S := by unfold w883580.v918804; positivity
    linarith
  have w111153 : ∀ α, w369767 (X α) := w883580.w644756 hX
  have w654677 : (0 : ℝ) ≤ c₀ := c₀.2
  have w351714 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have w191017 : (c₀ : ℝ) * Real.sqrt (Fintype.card σ) = 1 := by
    rw [hc₀, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨y, hy, hyx⟩ := h X hX
  have hyr : IsRat w.d (c₀ • y) (c₀ * R) (c₀ * D) := hy.smul w.w727006 c₀
  have hst : w263960 sc.ω S sc.n fun (_ : Nat.Primes) α => c₀ • a α := by
    refine ⟨fun P _ => ⟨fun α => (J α).w321324.smul c₀, fun α m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 : ((a α m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    have h2 : (0 : ℝ) ≤ a α m μ := (a α m μ).2
    show ((c₀ * a α m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have ht := w883580.w990789 (by linarith) hst hq hX
  have hex : ∀ P : Nat.Primes, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), P ∈ sc.ω.S →
      w369767 (fun o α => E α o) ∧ ∀ α, v780494 (fun o => E α o ≠ w398963 ((P : ℕ) ^ sc.n) (w136914 (X α)) o) ≤ sc.τ := by
    intro P
    by_cases hP : P ∈ sc.ω.S
    · have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
      have hq' : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α := by
        intro α
        have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _
        have h2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h1
        have h3 := (J α).hat
        linarith
      obtain ⟨E, w400209, w238992⟩ := v696134.w763269 hX P sc.n hτ1 hq'
      exact ⟨E, fun _ => ⟨w400209, w238992⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hP⟩
  choose E hE using hex
  have w008207 := (w.w250156 Finset.univ (le_of_eq Finset.card_univ) Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (fun α _ => (J α).mean _ (w111153 α))
    (fun α _ => (J α).approx _ (w111153 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) hep he1 hep rfl
    (v696134.w120621 hN1 (by linarith) (by linarith) hep he1 sc.w659948)).2
  simp only [one_smul] at w008207
  have w599502 := v052466.w600634 (ω := sc.ω) Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E' : w131897 → ZMod ((P : ℕ) ^ sc.n), w239044 sc.τ E' (w136914 (X α)) →
      dist (w.A.w420401 P ((J α).Y (X α))) (w.v439092 P sc.n (a α) E') ≤ sc.e)
    fun α _ => (J α).names (X α) (w111153 α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at w599502
  have hRS : (c₀ : ℝ) * R ≤ S ^ 7 := by
    rcases le_total 0 R with w221876 | w221876
    · calc (c₀ : ℝ) * R ≤ 1 * R := mul_le_mul_of_nonneg_right w351714 w221876
        _ = R := one_mul R
        _ ≤ S ^ 7 := hR
    · have h1 : (c₀ : ℝ) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w654677 w221876
      have h2 : (0 : ℝ) ≤ S ^ 7 := by positivity
      linarith
  have w209487 : (Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) w110354 hep.le (by positivity)
  have w330586 : (21 * Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) w110354 hep.le (by positivity)
  have w531659 : (Fintype.card σ : ℝ) * sc.e + sc.e ≤ S⁻¹ ^ 9 := by
    have h1 := v696134.w608361 hS 9 14 (by norm_num)
    have e1 : (Fintype.card σ + 1 : ℝ) * sc.e = Fintype.card σ * sc.e + sc.e := by ring
    linarith
  have w740289 : 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e ≤ S⁻¹ ^ 2 := by
    have h1 := v696134.w608361 hS 2 14 (by norm_num)
    have e1 : (21 * Fintype.card σ + 1 : ℝ) * sc.e = 20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := by
      ring
    linarith
  refine w.w890109 hreg ht hyr hRS E (fun P hP => ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans w682388⟩)
    (g := fun _ => ε) (fun _ => hε) (e := ε) (by linarith) (v052466.w868299 (ω := sc.ω) fun _ _ => le_rfl) ?_
  refine v052466.w953472.mono (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) w599502 w008207) w531659 ?_
  rintro P hP ⟨hn, hm⟩
  have w203611 := hE P hP
  have w413653 := w883580.w684230 w203611.1
  have hyx' : dist y (w381257 Finset.univ fun α => (J α).Y (X α)) ≤ ε * Real.sqrt (Fintype.card σ) := hyx
  have hsum : dist (w381257 Finset.univ fun α => w.A.w420401 P ((J α).Y (X α)))
      (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E P α)) ≤ Fintype.card σ * sc.e := by
    refine (w121177 _ _ _).trans ?_
    calc ∑ α, dist (w.A.w420401 P ((J α).Y (X α))) (w.v439092 P sc.n (a α) (E P α)) ≤ ∑ _α : σ, sc.e :=
          Finset.sum_le_sum fun α _ => hn α (Finset.mem_univ _) (E P α) ⟨w413653 α, w203611.2 α⟩
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w036682 : dist (w.A.w420401 P y) (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E P α)) ≤
      ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e) + Fintype.card σ * sc.e :=
    (dist_triangle4 _ (w.A.w420401 P (w381257 Finset.univ fun α => (J α).Y (X α)))
      (w381257 Finset.univ fun α => w.A.w420401 P ((J α).Y (X α))) _).trans
      (add_le_add (add_le_add ((w357961.w080701.w586893 P y _).trans hyx') hm) hsum)
  have w046396 : w.v896483 P sc.n (fun α => c₀ • a α) (E P) =
      c₀ • w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E P α) := by
    unfold w883580.w178017.v896483
    rw [w737853]
    congr 1
    funext α
    exact w.w501392 P (J α).w321324 c₀ (w413653 α)
  show dist (w.A.w420401 P (c₀ • y)) (w.v896483 P sc.n (fun α => c₀ • a α) (E P)) ≤ ε + S⁻¹ ^ 2
  rw [w357961.v746865.w817772, w046396, w357961.w903466.v039638]
  have w307765 : 0 ≤ 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e := by positivity
  have w573226 : (c₀ : ℝ) * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) ≤
      20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := mul_le_of_le_one_left w307765 w351714
  calc (c₀ : ℝ) * dist (w.A.w420401 P y) (w381257 Finset.univ fun α => w.v439092 P sc.n (a α) (E P α))
      ≤ c₀ * (ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e)) := by
        refine mul_le_mul_of_nonneg_left ?_ w654677
        linarith
    _ = ε * (c₀ * Real.sqrt (Fintype.card σ)) +
          c₀ * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) := by ring
    _ ≤ ε + S⁻¹ ^ 2 := by rw [w191017]; linarith

end w920300.v493898
