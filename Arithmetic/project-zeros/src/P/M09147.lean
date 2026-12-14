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

namespace w920300.v468098.w990366.w027765

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

def w186117 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w877360 Q₂ Q q₁ w397086 : ℕ} [NeZero w877360] [NeZero Q₂] [NeZero Q] [NeZero q₁] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q₂ ≤ w877360 → w683295 ≤ Real.log w877360 → Real.log w877360 + 10 * Real.log sc.T ≤ US →
    Real.log Q ≤ US → zc ≤ Real.log q₁ → Real.log q₁ ≤ z →
    ∀ J₂ : ∀ x : w386538 Φ β r, w.w514595 sc w877360 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₁ ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
        ∀ (v : Fin 3) (A : w131897 → w502244.Box fun _ : w386538 Φ β r => Q₂) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q)
          (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086), w369767 (fun o => (A o, (B' o, Z o))) →
          w225675 ((w803705 (some (w592841 v)) Q₂ (w889322.v361912 fun x => (J₂ x).tow223076.tow889322)).Y A) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (w386538 Φ β r) : ℝ) ∧
            w225675 ((w803705 (some (w592841 v)) w397086 (w889322.v361912 fun x => (ζ x).tow889322)).Y Z) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (w386538 Φ β r) : ℝ) ∧
            w225675 (w851296 w.A.tow058570 B') ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (w386538 Φ β r) : ℝ)

namespace w648216

theorem w828405 {c : ℕ} {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 : ℕ} [NeZero w272274]
    (hR : w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0)
    (J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η)) :
    (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η)) ≤
      Θ * (Fintype.card (w386538 Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := w883580.w588881.w108609 w272274 w272274
  have hX : w369767 X := w357961.w080701.w369767.v206528 hXY
  calc (∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η))
        ≤ ∑ _x : w386538 Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (w920300.w648824.w740293.w741716 (J x) hX).trans hR.env.w848283
    _ = Θ * (Fintype.card (w386538 Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl


theorem w495317 {w : w883580.w178017} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : w889322 w Γ) :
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

theorem w217837 {w : w883580.w178017} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q w397086 : ℕ} [NeZero q]
    [NeZero w397086] (v : Fin 3) (P : w889322 w (w502244.Box fun _ : w386538 Φ β r => q)) :
    w117493 (w803705 (β := β) (some (w592841 v)) w397086 P) ≤ w117493 P := by
  unfold w803705
  rw [w495317]
  have h1 := v173046.w251047 (q' := fun _ : w386538 Φ β r => w397086) (some (w592841 v)) (2 * r : ℝ≥0)
    (w889322.smul (w288658 β r : ℝ≥0) P)
  rw [w495317] at h1
  by_cases hρ : (w288658 β r : ℝ≥0) = 0
  · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
    exact w562765 _
  · calc ((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) * w117493 _ ≤ ((w288658 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((w288658 β r : ℝ≥0) * w117493 P) :=
          mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
      _ = w117493 P := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]

theorem w891770 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ x, NeZero (q x)]
    (F : ∀ x, w889322 w (ZMod (q x))) (b : σ → ℝ) (w055743 : ∀ x, 0 ≤ b x)
    (hb : ∀ x (X : w131897 → ZMod (q x)), w369767 X → w225675 ((F x).Y X) ^ 2 ≤ b x) :
    w117493 (w889322.v361912 F) ^ 2 ≤ ∑ x, b x := by
  have w221876 : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => w055743 x
  unfold w117493
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (w834876 (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((F x).Y fun o => h.choose o x).v463997 = 0 ∧ v050344 (fun o => h.choose o x) ((F x).Y fun o => h.choose o x) :=
      fun x => ⟨(F x).mean _ (hU x), (F x).fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := w154686 hI hx hx
    show w225675 (w381257 Finset.univ fun x => (F x).Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    exact Finset.sum_le_sum fun x _ => hb x _ (hU x)
  · simpa using w221876

theorem w331182 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 1000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have w850987 : Θ ^ (1000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have w423507 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul w423507]
          norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) w850987 (by norm_num)

theorem w986936 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ w081091 n a b := by
  unfold w081091
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

end w648216

open w648216 in
theorem w483221 : w186117 := by
  refine ⟨1000, 101, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w877360 Q₂ Q q₁ w397086 _ _ _ _ _ hN hR w556976 w239942 w667311 w491648 w040100 w356582
    J₂ ζ hζ v A B' Z hU
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hΘ : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := w331182 w857782 (le_refl _) hR.env.w412723
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with w773060
  have w646646 : 0 ≤ M := Nat.cast_nonneg _
  have w156420 := w828405 hR J₂
  obtain ⟨hA, w182151, -⟩ := w250976.1 hU
  obtain ⟨hB', w512847, -⟩ := w250976.1 w182151
  have w251178 : sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 1000)⁻¹ := hR.env.w174030
    have h2 : (sc.T ^ 1000)⁻¹ ≤ sc.T⁻¹ :=
      inv_anti₀ w404670 (le_self_pow₀ w857782 (by norm_num))
    have h3 : sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h2) w404670.le
    rwa [inv_mul_cancel₀ w404670.ne'] at h3
  have he0 : 0 ≤ sc.e := sc.w126749.le
  set G := ∑ x : w386538 Φ β r, w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η)
    ((w772776 (β := β) h η k₀ x).w321324 h η) with w383544
  have w687996 : ∀ t : ℝ, ∑ x : w386538 Φ β r, (w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η)
      ((w772776 (β := β) h η k₀ x).w321324 h η) + t) = G + M * t := by
    intro t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w888522 : Θ * M ≤ sc.T ^ (1 / 1000 : ℝ) * M := mul_le_mul_of_nonneg_right hΘ w646646
  refine ⟨?_, ?_, ?_⟩
  · rw [← w865476 _ A hA]
    refine le_trans (pow_le_pow_left₀ (w562765 _) (w217837 v _) 2) ?_
    refine le_trans (w891770 (fun x => (J₂ x).tow223076.tow889322)
      (fun x => w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η) +
        100 * sc.e * sc.T) (fun x => add_nonneg (w986936 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((J₂ x).w099495 w hX)).2)) ?_
    rw [w687996]
    nlinarith
  · rw [← w865476 _ Z w512847]
    refine le_trans (pow_le_pow_left₀ (w562765 _) (w217837 v _) 2) ?_
    refine le_trans (w891770 (fun x => (ζ x).tow889322)
      (fun x => w081091 sc.n ((w772776 (β := β) h η k₀ x).w321324 h η) ((w772776 (β := β) h η k₀ x).w321324 h η) +
        1 / sc.T) (fun x => add_nonneg (w986936 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((hζ x).w803044 _ hX)).2)) ?_
    rw [w687996]
    have w952356 : 1 / sc.T ≤ 1 := by rw [div_le_one w404670]; exact w857782
    nlinarith
  · have h1 := w761826 (W := w.A.tow058570) hB'.1
    rw [w369767.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ] at h1
    rw [Nat.cast_pow, Real.log_pow] at h1
    rw [h1]
    have hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := w491648.trans hR.w716809
    have h2 : (Fintype.card (w386538 Φ β r) : ℝ) * Real.log Q ≤ M * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hQ w646646
    nlinarith

end w920300.v468098.w990366.w027765
