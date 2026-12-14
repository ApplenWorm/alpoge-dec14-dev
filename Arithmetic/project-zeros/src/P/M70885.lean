module
public import P.M03453
public import P.M02800
public import P.M53465
public import P.M72227
public import P.M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

namespace w788208

theorem w278043 {w : w883580.w178017} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : w889322 w Γ) :
    w117493 (w889322.smul c y) = c * w117493 y := by
  unfold w117493
  split_ifs with h
  · exact w889675 _ _
  · simp

theorem w562765 {w : w883580.w178017} {Γ : Type} [Fintype Γ] (y : w889322 w Γ) : 0 ≤ w117493 y := by
  unfold w117493
  split_ifs
  · exact w603083 _
  · exact le_refl _

theorem w451189 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ x, w.w514595 sc q (a x)) :
    w117493 (w889322.v361912 fun x => (J x).tow223076.tow889322) ^ 2 ≤
      ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
  have he := sc.w126749
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w221876 : 0 ≤ ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) :=
    add_nonneg (Finset.sum_nonneg fun x _ => w056741 _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  unfold w117493
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (w834876 (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((J x).tow223076.tow889322.Y fun o => h.choose o x).v463997 = 0 ∧
        v050344 (fun o => h.choose o x) ((J x).tow223076.tow889322.Y fun o => h.choose o x) :=
      fun x => ⟨(J x).tow223076.tow889322.mean _ (hU x), (J x).tow223076.tow889322.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := w154686 hI hx hx
    have hper : ∀ x, w225675 ((J x).tow223076.tow889322.Y fun o => h.choose o x) ^ 2 ≤
        w081091 sc.n (a x) (a x) + 100 * sc.e * sc.T := fun x => by
      have h2 := (abs_le.mp (w178017.w514595.w099495 w (J x) (hU x))).2
      change w225675 ((J x).Y fun o => h.choose o x) ^ 2 ≤ _
      linarith
    show w225675 (w381257 Finset.univ fun x => (J x).tow223076.tow889322.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, w225675 ((J x).tow223076.tow889322.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (w081091 sc.n (a x) (a x) + 100 * sc.e * sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simpa using w221876

theorem w387173 {w : w883580.w178017} {sc : w816080} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q Q : ℕ} [NeZero q] [NeZero Q] {a : w386538 Φ β r → ℕ → ℝ → ℝ≥0} (J : ∀ x : w386538 Φ β r, w.w514595 sc q (a x))
    (v : v617641) (X : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (hX : w369767 X) :
    w225675 ((w803705 v Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y X) ^ 2 ≤
      ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card (w386538 Φ β r) : ℝ) * (100 * sc.e * sc.T) := by
  rw [← w865476 _ X hX]
  set P := w889322.v361912 fun x => (J x).tow223076.tow889322 with hP
  have hle : w117493 (w803705 (β := β) v Q P) ≤ w117493 P := by
    unfold w803705
    rw [w278043]
    have h1 := v173046.w251047 (q' := fun _ : w386538 Φ β r => Q) v (2 * r : ℝ≥0)
      (w889322.smul (w288658 β r : ℝ≥0) P)
    rw [w278043] at h1
    by_cases hρ : (w288658 β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact w562765 _
    · calc ((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) * w117493 _ ≤ ((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((w288658 β r : ℝ≥0) * w117493 P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = w117493 P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc w117493 (w803705 v Q P) ^ 2 ≤ w117493 P ^ 2 := pow_le_pow_left₀ (w562765 _) hle 2
    _ ≤ _ := w451189 J

theorem w728990 {sc : w816080} (w890153 : w648824.w841544 sc) : 100 * sc.e * sc.T ≤ w648824.v670591 sc 6 ^ 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.w126749
  have he : sc.e ≤ sc.T ^ (-20 : ℝ) := w890153.2.2
  have hsq : sc.T ^ (2 : ℝ) = sc.T * sc.T := by rw [Real.rpow_two, sq]
  have h1 : 100 * sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) := by
    rw [hsq]
    have ha : sc.e * sc.T * 100 ≤ sc.e * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have hb : sc.e * (sc.T * sc.T) ≤ sc.T ^ (-20 : ℝ) * (sc.T * sc.T) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    nlinarith [ha, hb]
  have h2 : sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) = sc.T ^ (-18 : ℝ) := by
    rw [← Real.rpow_add w404670]; norm_num
  have h3 : w648824.v670591 sc 6 ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 6) * 2) := by
    unfold w648824.v670591
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  rw [h3]
  calc 100 * sc.e * sc.T ≤ sc.T ^ (-18 : ℝ) := h1.trans h2.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)

theorem w797798 {sc : w816080} {M : ℝ} (hT : 1 ≤ sc.T) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    w648824.v670591 sc 1 * Real.sqrt M ≤ w648824.v670591 sc 5 := by
  have w404670 : 0 < sc.T := by linarith
  have hs : Real.sqrt M ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]; norm_num
  have he1 : 0 ≤ w648824.v670591 sc 1 := by unfold w648824.v670591; positivity
  calc w648824.v670591 sc 1 * Real.sqrt M ≤ w648824.v670591 sc 1 * sc.T ^ (1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left hs he1
    _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by unfold w648824.v670591; rw [Real.rpow_add w404670]
    _ ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

end w788208

def w696913 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q w877360 Q₂ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero w877360] [NeZero Q₂] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q₂ ≤ w877360 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US → w683295 ≤ Real.log w877360 → Real.log w877360 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η), ∀ J₂ : ∀ x : w386538 Φ β r, w.w514595 sc w877360 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ (v : Fin 3) (A : w131897 → w502244.Box fun _ : w386538 Φ β r => Q₂) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q)
          (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086), w369767 (fun o => (A o, (B' o, Z o))) →
          w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o))) ^ 2 ≤ w225675 ((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y A) ^ 2 + C * w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ)

theorem v798563 : w696913 := by
  obtain ⟨c₁, hK⟩ := w426205.w223940
  refine ⟨max c₁ 729, 9, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q w877360 Q₂ w397086 _ _ _ _ _ hN hR w556976 w434419 hY hQ₂ hl₁ hl₂ w016268 w931845
    J J₂ v A B' Z hU
  have w890153 : w648824.w841544 sc := hR.env.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w646646 : (0 : ℝ) ≤ (Fintype.card (w386538 Φ β r) : ℝ) := Nat.cast_nonneg _
  have w439291 : 0 ≤ w648824.v670591 sc 6 ^ 2 := sq_nonneg _
  have w182151 : w369767 fun o => (B' o, Z o) := v477383.w723595 v477383.w650351 _ hU
  have hX : w369767 fun o => w961946 (B' o) (Z o) := by
    have h0 := w686590 (q := fun _ : w386538 Φ β r => Q) w182151 (fun d α => ((d α).val : ZMod Q))
    exact h0
  have w974735 := w788208.w387173 J (some (w592841 v)) _ hX
  have w238969 := mul_le_mul_of_nonneg_left (w788208.w728990 w890153) w646646
  have w736210 : 0 ≤ ∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η)
      ((w772776 (β := β) h η k₀ x).w321324 h η) := Finset.sum_nonneg fun _ _ => w056741 _ _ _
  suffices w800715 : ∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η)
      ((w772776 (β := β) h η k₀ x).w321324 h η) ≤
      w225675 ((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y A) ^ 2 +
        8 * w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ) by
    have w004267 : (Fintype.card (w386538 Φ β r) : ℝ) * w648824.v670591 sc 6 ^ 2 =
        w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ) := mul_comm _ _
    nlinarith [w974735, w238969, w800715, w004267]
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · have hE : ∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η)
        ((w772776 (β := β) h η k₀ x).w321324 h η) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hE]
    positivity
  have w653026 : (1 : ℝ) ≤ w288658 β r := by
    have h1 := w512535.w091742 hN
    unfold w288658
    exact_mod_cast le_trans h1 (Nat.le_add_right _ _)
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have w823810 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  obtain ⟨w196975, w752278⟩ := hK hN hR₁ w016268 (by linarith) J₂
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hR.env.w935568
  have w944431 : 1 ≤ sc.T ^ 2 := one_le_pow₀ w857782
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have w646872 : 1 ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le w420040 w944431
  have w038899 : (Q : ℝ) ≤ Q₂ := by nlinarith [mul_le_mul_of_nonneg_right w646872 w307765]
  have w979665 : sc.τ * Q ≤ sc.τ * Q₂ := mul_le_mul_of_nonneg_left w038899 sc.w282656.le
  have w683790 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with w515559 | w515559
    · have w414016 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have : 10 * sc.Y ^ sc.n * sc.T ≤ 10   * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left w414016 (by positivity)
      linarith
    · have h1 : 10 * sc.Y ^ sc.n * sc.T < 0 := by nlinarith
      have h2 : 0 ≤ sc.τ * Q₂ := mul_nonneg sc.w282656.le (Nat.cast_nonneg _)
      linarith
  have w617001 : Real.log w877360 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [hR.w716809]
  have hA : w369767 A := v477383.w723595 v477383.w668252 _ hU
  have hl := w512535.w264021 hN w890153 hR.env.w219237 J₂ w196975 w752278 w434419 w683790 w617001 v A hA
  have w401770 : (w288658 β r : ℝ) ≠ 0 := by positivity
  have hδ : (w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) / (w288658 β r : ℝ) =
      w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by field_simp
  have w147580 := w788208.w797798 w857782 hR.env.w219237
  have w337467 : 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; positivity
  have w343772 : w648824.v670591 sc 5 / (w288658 β r : ℝ) ≤ w648824.v670591 sc 5 := div_le_self w337467 w653026
  rw [hδ] at hl
  set G : ℝ := ∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η)
      ((w772776 (β := β) h η k₀ x).w321324 h η) with w281082
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with w357003
  set x₂ : ℝ := w225675 ((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y A) with hx₂
  have ha : Real.sqrt G - 2 * w648824.v670591 sc 5 ≤ x₂ := by linarith
  have hs := w512535.w833152 (Real.sqrt_nonneg G) (by positivity) ha
  rw [Real.sq_sqrt w736210] at hs
  have hB : G ≤ Θ * M := w512535.w119642 hR J
  have w423507 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.w776342
  have hM1 : (1 : ℝ) ≤ M := by
    rw [w357003]
    exact_mod_cast Fintype.card_pos
  have hsN : Real.sqrt G ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have w275417 : Θ * w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 ^ 2 :=
    w512535.w420820 (le_max_right _ _) hR.env.w412723
  have w022138 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 ^ 2 := by
    have := w512535.w420820 (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact w857782)
    simpa using this
  have w036682 : 2 * Real.sqrt G * (2 * w648824.v670591 sc 5) ≤ 8 * w648824.v670591 sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt G * (2 * w648824.v670591 sc 5) ≤ 2 * ((1 + Θ) * M) * (2 * w648824.v670591 sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 2 * ((1 + Θ) * M) * (2 * w648824.v670591 sc 5) = 4 * M * (w648824.v670591 sc 5 + Θ * w648824.v670591 sc 5) := by ring
    have h5 : 4 * M * (w648824.v670591 sc 5 + Θ * w648824.v670591 sc 5) ≤ 4 * M * (2 * w648824.v670591 sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w911673 : 4 * M * (2 * w648824.v670591 sc 6 ^ 2) = 8 * w648824.v670591 sc 6 ^ 2 * M := by ring
    linarith
  linarith

end w920300.v468098.w990366.w027765
