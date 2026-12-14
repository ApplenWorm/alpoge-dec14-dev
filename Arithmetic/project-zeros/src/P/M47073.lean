module

public import P.M09839
public import P.M03453
public import P.M53715
public import P.M69072
public import P.M83884
public import P.M27195
public import P.M69434
public import P.M65739
public import P.M72443
public import P.M50049
public import P.M07945
public import P.M68406
public import P.M11071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w137839.w111313

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.v468098.w137839

theorem w610535 (h η : ℝ) (r : ℕ) (k₀ : ℤ) :
    w155692 h η r k₀ = (w990366.w595104 η r k₀).w321324 h η := by
  unfold w155692
  congr 1
  funext j k
  simp only [w990366.w595104, w492065]
  by_cases h1 : j < r <;> by_cases h2 : k₀ ≤ k <;> by_cases h3 : k < w517947 η <;> simp [h1, h2, h3]

theorem w018228 (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : w849085 n (w155692 h η r k₀) := by
  rw [w610535]
  exact w883580.Cone.w329844.w650086 (w189047.w984150 (w990366.w584014 η r k₀) h η) hrn

theorem w666014 {w : w883580.w178017} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n m : ℕ} {s : ℕ → ℝ → ℝ≥0}
    (hs : w849085 n s) {E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    v173046.w720366 (w := w) P n (fun _ : Unit => fun _ : Fin (m + 1) => s) E (some 0) =
      Cone.v896483 (w.sys P h7) n (fun _ => s) E := by
  unfold v173046.w720366
  rw [dif_pos h7]
  have w046396 : ∀ u : Unit → (w.core P).W'.M.F, w381257 Finset.univ u = u () := by
    intro u
    unfold w381257
    rw [Finset.univ_unique, Finset.toList_singleton]
    simp [w903466.w360789]
  rw [w046396]
  show w085783 (w.sys P h7) n (fun _ : Fin (m + 1) => s) (fun o l => E o ((), l)) 0 = _
  unfold w085783
  have w352566 : (fun ω => w786356 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (m + 1) => E ω ((), l))) =
      fun ω l => E ω ((), l) := by
    funext ω
    rw [Int.cast_zero]
    unfold w786356
    rw [w582252, Matrix.one_mulVec]
  rw [w352566]
  let e : Fin (m + 1) ≃ Unit × Fin (m + 1) :=
    { toFun := fun l => ((), l), invFun := fun x => x.2, left_inv := fun _ => rfl,
      right_inv := fun x => by cases x; rfl }
  exact w883580.Cone.w186621 (w.sys P h7) e (a := fun _ => s) (fun _ => hs) hE

theorem w797916 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    ∃ c : ℝ, 5 / 2 ≤ c ∧ c ^ 10935 = T ∧ ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = c ^ k := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  refine ⟨T ^ (1 / 10935 : ℝ), ?_⟩
  have w415378 : ∀ k : ℕ, T ^ ((k : ℝ) / 10935) = (T ^ (1 / 10935 : ℝ)) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; congr 1; ring
  have w251034 : (T ^ (1 / 10935 : ℝ)) ^ 10935 = T := by
    rw [← w415378 10935]; norm_num
  refine ⟨?_, w251034, w415378⟩
  have h1 : (10 : ℝ) ^ (5000 / 10935 : ℝ) ≤ T ^ (1 / 10935 : ℝ) := by
    calc (10 : ℝ) ^ (5000 / 10935 : ℝ) = ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 10935 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ T ^ (1 / 10935 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (10 : ℝ) ^ (2 / 5 : ℝ) ≤ (10 : ℝ) ^ (5000 / 10935 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h4 : (5 / 2 : ℝ) ≤ (10 : ℝ) ^ (2 / 5 : ℝ) := by
    have h5 : ((10 : ℝ) ^ (2 / 5 : ℝ)) ^ 5 = 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt
    push_neg at hlt
    have w911673 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by norm_num : (5 : ℕ) ≠ 0)
    rw [h5] at w911673
    norm_num at w911673
  linarith

theorem w140564 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ 1 / 4 := by
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨c, hc, -, w415378⟩ := w797916 hT
  have w727708 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg w404670.le, ← w415378 15]; norm_num
  rw [w727708]
  have w147580 : (44 : ℝ) ≤ c ^ 15 := by
    have := pow_le_pow_left₀ (by norm_num) hc 15
    norm_num at this
    linarith
  have w895658 : 0 < c ^ 15 := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ w895658]
  linarith

theorem w157361 {T K lq e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hK1 : 1 ≤ K) (hK : K ≤ T ^ (1 / 100000 : ℝ))
    (w881253 : 0 ≤ lq) (hlq : lq ≤ T ^ (1 / 1000 : ℝ)) (he : e ≤ T ^ (-20 : ℝ)) :
    (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
        Real.sqrt (K * lq) + 1000 * 1 * e * T * K ≤ T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  obtain ⟨c, hc, w251034, w415378⟩ := w797916 hT
  have hc0 : 0 < c := by linarith
  have w727708 : T ^ (-((1 / 3 : ℝ) ^ 6)) = (c ^ 15)⁻¹ := by
    rw [Real.rpow_neg w404670.le, ← w415378 15]; norm_num
  have w586233 : T ^ (-((1 / 3 : ℝ) ^ 7)) = (c ^ 5)⁻¹ := by
    rw [Real.rpow_neg w404670.le, ← w415378 5]; norm_num
  have e1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ (c ^ 15)⁻¹ := by
    rw [← w727708]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hKc : K ≤ c := by
    refine hK.trans ?_
    have h1 := w415378 1
    rw [pow_one] at h1
    rw [← h1]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w841722 : K * lq ≤ (c ^ 6) ^ 2 := by
    rw [← pow_mul, ← w415378 12]
    calc K * lq ≤ T ^ (1 / 100000 : ℝ) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul hK hlq w881253 (Real.rpow_nonneg w404670.le _)
      _ = T ^ ((1 / 100000 : ℝ) + 1 / 1000) := (Real.rpow_add w404670 _ _).symm
      _ ≤ T ^ (((6 * 2 : ℕ) : ℝ) / 10935) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hs : Real.sqrt (K * lq) ≤ c ^ 6 :=
    (Real.sqrt_le_sqrt w841722).trans_eq (Real.sqrt_sq (by positivity))
  have hsK : Real.sqrt K ≤ c := Real.sqrt_le_iff.mpr ⟨hc0.le, by nlinarith⟩
  have w236722 : c ^ 20 ≤ T := by
    rw [← w251034]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have w589096 : 0 < c ^ 20 := by positivity
  have w251178 : e * T ≤ T⁻¹ := by
    have h1 : T ^ (-20 : ℝ) ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have h2 : T ^ (-2 : ℝ) = (T ^ 2)⁻¹ := by rw [Real.rpow_neg w404670.le]; norm_num
    calc e * T ≤ (T ^ 2)⁻¹ * T := mul_le_mul_of_nonneg_right (he.trans (h1.trans h2.le)) w404670.le
      _ = T⁻¹ := by rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ w404670.ne', mul_one]
  have w823203 : 1 * Real.sqrt K / T ≤ (c ^ 15)⁻¹ := by
    rw [one_mul, div_le_iff₀ w404670]
    calc Real.sqrt K ≤ c := hsK
      _ ≤ c ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (c ^ 15)⁻¹ * c ^ 20 := by field_simp; try ring
      _ ≤ (c ^ 15)⁻¹ * T := mul_le_mul_of_nonneg_left w236722 (by positivity)
  have hb1 : 11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T ≤
      16 * (c ^ 15)⁻¹ := by
    rw [w727708]; linarith [e1, w823203]
  have w488771 : (11 * T ^ (-((1 / 3 : ℝ) ^ 6)) + 4 * T ^ (-((1 / 3 : ℝ) ^ 1)) + 1 * Real.sqrt K / T) *
      Real.sqrt (K * lq) ≤ 16 * (c ^ 15)⁻¹ * c ^ 6 :=
    mul_le_mul hb1 hs (Real.sqrt_nonneg _) (by positivity)
  have w404854 : 1000 * 1 * e * T * K ≤ 1000 * (c ^ 19)⁻¹ := by
    have hTi : T⁻¹ ≤ (c ^ 20)⁻¹ := inv_anti₀ w589096 w236722
    calc 1000 * 1 * e * T * K = 1000 * (e * T) * K := by ring
      _ ≤ 1000 * (c ^ 20)⁻¹ * c :=
          mul_le_mul (mul_le_mul_of_nonneg_left (w251178.trans hTi) (by norm_num)) hKc (by linarith)
            (by positivity)
      _ = 1000 * (c ^ 19)⁻¹ := by field_simp; try ring
  have key : 16 * c ^ 10 + 1000 ≤ c ^ 14 := by
    have h4 : (39 : ℝ) ≤ c ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hc 4
      norm_num at this
      linarith
    have w754179 : (9000 : ℝ) ≤ c ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num) hc 10
      norm_num at this
      linarith
    have w155865 : c ^ 14 = c ^ 10 * c ^ 4 := by ring
    nlinarith
  have hfin : 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ ≤ (c ^ 5)⁻¹ := by
    have w167612 : 0 < c ^ 19 := by positivity
    calc 16 * (c ^ 15)⁻¹ * c ^ 6 + 1000 * (c ^ 19)⁻¹ = (16 * c ^ 10 + 1000) / c ^ 19 := by
          field_simp; try ring
      _ ≤ c ^ 14 / c ^ 19 := div_le_div_of_nonneg_right key w167612.le
      _ = (c ^ 5)⁻¹ := by field_simp; try ring
  rw [w586233]
  linarith [w488771, w404854, hfin]

end w920300.v468098.w137839.w111313

namespace w920300.v468098.w137839

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w111313

theorem w456891 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ} {w272274 Q w397086 : ℕ} [NeZero w272274] [NeZero Q]
    [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 → w923560 β r sc w683295 US w272274 Q →
    w683295 ≤ Real.log Q → sc.T ^ C * w397086 ≤ Q → zc ≤ Real.log w397086 →
    ∀ (w196975 : ∀ x : w386538 Φ β r, w.w514595 sc w272274 (w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1))
      (B' : w131897 → Unit × Fin (w021946 β r + 1) → ZMod Q) (Z : w131897 → Unit × Fin (w021946 β r + 1) → ZMod w397086),
      w369767 (fun o => (B' o, Z o)) →
      w530770 ((w683382 h η β r k₀ Q w196975 α).Y fun o => w961946 (B' o) (Z o)) (w851296 w.A.tow058570 B') ≤ w648824.v670591 sc 7 := by
  obtain ⟨c₁, h₁⟩ := w885820
  obtain ⟨c₂, h₂⟩ := w530629
  obtain ⟨c₃, h₃⟩ := w965420
  refine ⟨max c₁ (max c₂ c₃), 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q w397086 _ _ _ w821411 w106278 w928920 w414705 w122910 w100591 w196975 α B' Z w182151
  have hR₁ := w111917.mono (le_max_left _ _) w106278
  have hR₂ := w111917.mono ((le_max_left _ _).trans (le_max_right _ _)) w106278
  have w791105 := w111917.mono ((le_max_right _ _).trans (le_max_right _ _)) w106278
  have w282965 : w648824.w841544 sc := w106278.env.w350050
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := w282965.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w889731 : Fintype.card (Unit × Fin (w021946 β r + 1)) = w021946 β r + 1 := by simp
  have w568529 : (1 : ℝ) ≤ Fintype.card (Unit × Fin (w021946 β r + 1)) := by
    rw [w889731]; push_cast; linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ w021946 β r)]
  have w220706 : (Fintype.card (Unit × Fin (w021946 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) := by
    refine le_trans ?_ w106278.card_le
    exact_mod_cast Fintype.card_le_of_injective
      (fun b : Unit × Fin (w021946 β r + 1) => ((α, b.2) : w386538 Φ β r)) fun x y hxy => by
        obtain ⟨⟨⟩, i⟩ := x
        obtain ⟨⟨⟩, j⟩ := y
        simp only [Prod.mk.injEq] at hxy
        rw [hxy.2]
  have hσ : (Fintype.card (Unit × Fin (w021946 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    w220706.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have hS' := w928920
  obtain ⟨w556976, -, w351998, w003038, w165650⟩ := hS'
  have w307765 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have w531548 : (0 : ℝ) < w397086 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne w397086))
  have hK1 : (1 : ℝ) ≤ (4 : ℝ) ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ w021946 β r)]))
      (one_le_pow₀ w857782)
  have w714690 : (Q : ℝ) ≤ w272274 := le_trans (le_mul_of_one_le_left w307765.le hK1) w556976
  have w071735 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  have w522455 : Real.log Q ≤ Real.log w272274 := Real.log_le_log w307765 w714690
  have w575139 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w050100 : Real.log Q ≤ US := w522455.trans w351998
  have w884245 : (w397086 : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at w122910
    linarith
  have w959592 : (w397086 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right w531548.le (one_le_pow₀ w857782)) w884245
  have w800983 : Real.log w397086 ≤ US := (Real.log_le_log w531548 w959592).trans w050100
  have hsup := w106278.w746093 (w990366.w595104 η r k₀) (w990366.w584014 η r k₀)
  rw [← w610535] at hsup
  obtain ⟨w847787⟩ := hsup.1 Q w414705 w050100
  obtain ⟨ζ, -⟩ := hsup.2 w397086 w100591 w800983
  have hs : w849085 sc.n (w155692 h η r k₀) := w018228 h η k₀ w106278.r_le
  have w800729 := (h₁ w821411 hR₁ w928920 w196975 α).1
  have hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ),
      ∀ E : w131897 → Unit × Fin (w021946 β r + 1) → ZMod ((P : ℕ) ^ sc.n), w369767 E →
        w530770 (w045136 h η β r k₀ w sc.n (α.2 : ℕ) P E) (w851296 (w.core P).W' B') ≤
          1 * w530770 (Cone.v896483 (w.sys P h7) sc.n (fun _ => w155692 h η r k₀) E) (w851296 (w.core P).W' B') +
            4 * w648824.v670591 sc 1 * w225675 (w851296 (w.core P).W' B') := by
    intro P w572634 h7 E hE
    haveI : (w.core P).W'.IsDense := (w.core P).dense
    obtain ⟨-, w035326, w075391, w683842⟩ := h₂ w821411 hR₂ P w572634 (α.2 : ℕ)
    obtain ⟨u₀, w407711, w512740⟩ := h₃ w821411 w791105 P w572634 (α.2 : ℕ)
    have hle : w838105 (w648824.v670591 sc 1) (w045136 h η β r k₀ w sc.n (α.2 : ℕ) P)
        (fun E => Cone.v896483 (w.sys P h7) sc.n (fun _ => w155692 h η r k₀) E) := by
      intro E₁ E₂ h12
      have h2 := w035326 E₁ E₂ h12
      beta_reduce at h2 ⊢
      rwa [w666014 P h7 hs (w063112.w949131 h12)] at h2
    have hV : Loc B' := (w063112.w812984 (E := B') (E' := Z) w182151).1
    have key := w629380 (w.sys P h7) hs w075391 w683842 hle w407711
      (fun E hE => (w999140 _).1 (w512740 E hE).1) (fun E hE => (w512740 E hE).1) (fun E hE => (w512740 E hE).2.1)
      (fun E hE => (w512740 E hE).2.2) hE hV
    linarith [key]
  have hε0 : 0 ≤ 11 * w648824.v670591 sc 6 := mul_nonneg (by norm_num) (Real.rpow_nonneg w404670.le _)
  have hε : 11 * w648824.v670591 sc 6 ≤ 1 / 4 := w140564 hT
  have w522544 : 0 ≤ 4 * w648824.v670591 sc 1 := mul_nonneg (by norm_num) (Real.rpow_nonneg w404670.le _)
  have w137697 := w012809.w843835 w282965 hσ (fun _ : Unit × Fin (w021946 β r + 1) => w847787) ζ w884245 w575139
    w165650 w800729 hε0 hε zero_le_one w522544 w182151 hP
  refine w137697.trans ?_
  unfold w648824.v670591
  exact w157361 hT w568529 w220706 w071735 w575139 w282965.2.2

end w920300.v468098.w137839

end
