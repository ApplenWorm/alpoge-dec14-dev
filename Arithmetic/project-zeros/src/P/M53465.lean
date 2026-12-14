module
public import P.M03453
public import P.M97304
public import P.M48366
public import P.M23301
public import P.M16642
public import P.M30703
public import P.M83414
public import P.M07945

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w512535

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

private theorem w590340 {w : w883580.w178017} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : w889322 w Γ) :
    w117493 (w889322.smul c y) = c * w117493 y := by
  unfold w117493
  split_ifs with h
  · exact w889675 _ _
  · simp

private theorem w207669 {w : w883580.w178017} {Γ : Type} [Fintype Γ] (y : w889322 w Γ) : 0 ≤ w117493 y := by
  unfold w117493
  split_ifs
  · exact w603083 _
  · exact le_refl _

private theorem w937891 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, w551197 w sc q (a x)) (hζ : ∀ x, w648824.w464626 (ζ x)) :
    w117493 (w889322.v361912 fun x => (ζ x).tow889322) ^ 2 ≤
      ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hT : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w221876 : 0 ≤ ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T :=
    add_nonneg (Finset.sum_nonneg fun x _ => w056741 _ _ _) (div_nonneg (Nat.cast_nonneg _) hT.le)
  unfold w117493
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (w834876 (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((ζ x).tow889322.Y fun o => h.choose o x).v463997 = 0 ∧
        v050344 (fun o => h.choose o x) ((ζ x).tow889322.Y fun o => h.choose o x) :=
      fun x => ⟨(ζ x).tow889322.mean _ (hU x), (ζ x).tow889322.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := w154686 hI hx hx
    have hper : ∀ x, w225675 ((ζ x).tow889322.Y fun o => h.choose o x) ^ 2 ≤ w081091 sc.n (a x) (a x) + 1 / sc.T :=
      fun x => by
        have := (hζ x).w803044 _ (hU x)
        linarith [(abs_le.mp this).2]
    show w225675 (w381257 Finset.univ fun x => (ζ x).tow889322.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, w225675 ((ζ x).tow889322.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (w081091 sc.n (a x) (a x) + 1 / sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, w081091 sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · simpa using w221876

theorem w331998 {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {q₁ w397086 : ℕ} [NeZero q₁] [NeZero w397086]
    (ζ : ∀ x : w386538 Φ β r, w551197 w sc q₁ ((w772776 (β := β) h η k₀ x).w321324 h η)) (hζ : ∀ x, w648824.w464626 (ζ x))
    (v : Fin 3) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086) (w512847 : w369767 Z) :
    w225675 ((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z) ^ 2 ≤
      ∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η) +
        (Fintype.card (w386538 Φ β r) : ℝ) / sc.T := by
  rw [← w865476 _ Z w512847]
  set P := w889322.v361912 fun x => (ζ x).tow889322 with hP
  have hle : w117493 (w803705 (β := β) (some (w592841 v)) w397086 P) ≤ w117493 P := by
    unfold w803705
    rw [w590340]
    have h1 := v173046.w251047 (q' := fun _ : w386538 Φ β r => w397086) (some (w592841 v)) (2 * r : ℝ≥0)
      (w889322.smul (w288658 β r : ℝ≥0) P)
    rw [w590340] at h1
    by_cases hρ : (w288658 β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact w207669 _
    · calc ((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) * w117493 _ ≤ ((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((w288658 β r : ℝ≥0) * w117493 P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = w117493 P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  have h0 := w207669 (w803705 (β := β) (some (w592841 v)) w397086 P)
  calc w117493 (w803705 (some (w592841 v)) w397086 P) ^ 2 ≤ w117493 P ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ ≤ _ := w937891 ζ hζ

def w312645 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ →
    sc.T ^ C * w397086 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log w397086 → w683295 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
        ∀ (v : Fin 3) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086),
          w369767 (fun o => (B' o, Z o)) →
            Real.sqrt (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η)) - C * w648824.v670591 sc 5 ≤ w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o)))

theorem w675000 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ w081091 n a b := by
  unfold w081091
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

theorem w833152 {s e x : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (h : s - e ≤ x) :
    s ^ 2 - 2 * s * e ≤ x ^ 2 := by
  rcases le_or_gt e s with w162504 | w162504
  · have h0 : 0 ≤ s - e := by linarith
    have h1 : (s - e) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith
  · nlinarith

theorem w668909 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 729 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have w403635 : Θ ^ (729 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have w423507 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (729 : ℕ)) ^ (1 / 729 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul w423507]; norm_num
      _ ≤ T ^ (1 / 729 : ℝ) := Real.rpow_le_rpow (by positivity) w403635 (by norm_num)

theorem w420820 {Θ : ℝ} {sc : w816080} {c : ℕ} (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ sc.T) :
    Θ * w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have h1 := w668909 hT hc hΘ
  unfold w648824.v670591
  have e : (sc.T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 = sc.T ^ ((1 / 729 : ℝ) + -((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  rw [e, Real.rpow_add w404670]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg w404670.le _)

def w442447 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ →
    sc.T ^ C * w397086 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log w397086 → w683295 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
        ∀ (v : Fin 3) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086),
          w369767 (fun o => (B' o, Z o)) →
            (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η)) - C * w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ) ≤ w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o))) ^ 2

theorem w119642 {c : ℕ} {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 : ℕ} [NeZero w272274]
    (hR : w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0)
    (J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η)) :
    (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η)) ≤ Θ * (Fintype.card (w386538 Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := w883580.w588881.w108609 w272274 w272274
  have hX : w369767 X := w357961.w080701.w369767.v206528 hXY
  calc (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η)) ≤ ∑ _x : w386538 Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (w920300.w648824.w740293.w741716 (J x) hX).trans hR.env.w848283
    _ = Θ * (Fintype.card (w386538 Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem w178027 (h₁ : w312645) : w442447 := by
  obtain ⟨c₁, C₁, h₁⟩ := h₁
  set K : ℝ := 4 * |C₁| with hK
  refine ⟨max c₁ 729, max C₁ K, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ w397086 _ _ _ _ hN hR w556976 hq₁ hQ hY hl₁ hl₂ w016268 w931845 w003373 w187761
    J v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hQ₁ : sc.T ^ C₁ * (w397086 : ℝ) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le w857782 (le_max_left _ _))
      (Nat.cast_nonneg _)) hQ
  have hA := h₁ hN hR₁ w556976 hq₁ hQ₁ hY hl₁ hl₂ w016268 w931845 w003373 w187761 J v B' Z hU
  have hB := w119642 hR J
  set N : ℝ := (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η)) with w902749
  set x : ℝ := w225675 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o))) with w099048
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with hM
  have w646646 : 0 ≤ M := Nat.cast_nonneg _
  have w423507 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.w776342
  have w337467 : 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; exact Real.rpow_nonneg (by linarith) _
  have w439291 : 0 ≤ w648824.v670591 sc 6 ^ 2 := sq_nonneg _
  have w275417 : Θ * w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 ^ 2 :=
    w420820 (le_max_right _ _) hR.env.w412723
  have w022138 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 ^ 2 := by
    have := w420820 (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact w857782)
    simpa using this
  have w595136 : 0 ≤ N := by
    rw [w902749]; exact Finset.sum_nonneg fun _ _ => w675000 _ _ _
  have hs := w833152 (Real.sqrt_nonneg N) (mul_nonneg (abs_nonneg C₁) w337467)
    (le_trans (by nlinarith [le_abs_self C₁, Real.sqrt_nonneg N]) hA)
  rw [Real.sq_sqrt w595136] at hs
  have hsN : Real.sqrt N ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    rcases Nat.eq_zero_or_pos (Fintype.card (w386538 Φ β r)) with h0 | h0
    · have : M = 0 := by rw [hM, h0]; simp
      rw [this] at hB ⊢; nlinarith
    · have h1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast h0
      nlinarith
  have w036682 : 2 * Real.sqrt N * (|C₁| * w648824.v670591 sc 5) ≤ K * w648824.v670591 sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt N * (|C₁| * w648824.v670591 sc 5) ≤ 2 * ((1 + Θ) * M) * (|C₁| * w648824.v670591 sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) w337467)
    have h4 : 2 * ((1 + Θ) * M) * (|C₁| * w648824.v670591 sc 5) =
        2 * |C₁| * M * (w648824.v670591 sc 5 + Θ * w648824.v670591 sc 5) := by ring
    have h5 : 2 * |C₁| * M * (w648824.v670591 sc 5 + Θ * w648824.v670591 sc 5) ≤ 2 * |C₁| * M * (2 * w648824.v670591 sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w911673 : 2 * |C₁| * M * (2 * w648824.v670591 sc 6 ^ 2) = K * w648824.v670591 sc 6 ^ 2 * M := by rw [hK]; ring
    linarith
  have hfin : K * w648824.v670591 sc 6 ^ 2 * M ≤ max C₁ K * w648824.v670591 sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) w439291) w646646
  linarith

end w920300.v468098.w990366.w512535
