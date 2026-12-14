module

public import P.M49084
public import P.M87388
public import P.M07025
public import P.M04678
public import P.M95133
public import P.M24480
public import P.M17198

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w599604
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w677329 {E : w541013 L} (F : E.w168529) (j : Fin F.S.r) : E.v886155 F.m' F.r (F.S.N j) := by
  have hj := j.isLt
  have hr := F.r_eq
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero
  have w747623 : 1 ≤ E.Υ := Nat.one_le_pow _ _ hP0
  have w722820 : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.w654244
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.w899016 P hP
    linarith [(E.sc.w694196 P hP).2]
  have w271105 : F.S.N F.r ≤ F.S.N j := by
    unfold v349236.w785909.w923560.N
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by rw [F.w451127]; exact hP0) ?_)
    have : F.S.r - F.r ≤ F.S.r - (j : ℕ) := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
  have hU := F.w185369
  have w208711 := F.w883062
  have w895930 : (1 : ℝ) ≤ (E.P : ℝ) ^ F.r := one_le_pow₀ (by exact_mod_cast hP0)
  have w556062 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ w722820
  have w907708 : (0 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by positivity
  have w679236 : (F.S.w245590 : ℝ) ≤ F.S.N j := by
    have h1 : F.S.w245590 ≤ E.Υ * F.S.w245590 := Nat.le_mul_of_pos_left _ w747623
    exact_mod_cast h1.trans (hU.trans w271105)
  have w619423 : E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 ≤ F.S.N j := w208711.trans w679236
  refine ⟨?_, ?_, (F.side j (by omega)).2.2⟩
  · calc E.sc.Y ^ F.m' * (E.Υ : ℝ) ^ 2 = E.sc.Y ^ F.m' * 1 * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w895930 (by linarith)) w907708
      _ ≤ F.S.N j := w619423
  · have : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.N j := by
      push_cast
      calc (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 = 1 * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by ring
        _ ≤ E.sc.Y ^ F.m' * (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w556062 (by positivity)) w907708
        _ ≤ F.S.N j := w619423
    exact_mod_cast this

theorem w775305 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) → w530770 (E.S.v040221 (u₀ F)) (E.S.v040221 (w539138 F)) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨κ, w908345, hT⟩ := w543356.w575477 (L := L)
  obtain ⟨k₁, w752463, hO⟩ := w922576 (L := L) (κ + 1) k
  obtain ⟨w229224, hR⟩ := w543356.w449666 (L := L) hH k₁
  obtain ⟨cH, w597254⟩ := w543356.w059889 (L := L)
  refine ⟨0, max (max w908345 w752463) (max w229224 cH), fun E hE F _ => ?_⟩
  have w460386 : E.v364617 w908345 := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w610154 : E.v364617 w752463 := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w120792 : E.v364617 w229224 := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w271495 : E.v364617 cH := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hTi, hN, w683842⟩ := hT E w460386 F
  obtain ⟨Ê, w846069, w943045⟩ := w597254 E w271495 F
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have w330255 : (F.m' : ℝ) ≤ E.Z := F.w713121
  have w449104 : (F.r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast F.r_le) w330255
  have hcard : (Fintype.card (Fin F.S.r) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_fin, F.r_eq]
    exact w449104.trans (le_self_pow₀ w081952 (Nat.succ_ne_zero κ))
  have w347094 : (F.r : ℝ) ≤ E.Z ^ 3 := w449104.trans (le_self_pow₀ w081952 (by norm_num))
  have hN' : w225675 (w539138 F) ≤ E.Z ^ (κ + 1) := hN.trans (pow_le_pow_right₀ w081952 (Nat.le_succ κ))
  have w363919 : ∀ j : Fin F.S.r, E.w323743 F.m' (F.e j) (F.S.N j) := fun j =>
    ⟨le_trans F.w562341 F.w206267, F.w881334, w330255, w346616.w205903.w608962 F j,
      F.adm j (by have := j.isLt; have := F.r_eq; omega)⟩
  have w513829 : E.w295295 (fun j : Fin F.S.r => F.X.X' j) := w369767.v206528 (F.X.w536483 F.S.r le_rfl)
  exact hO E w610154 F.m' F.r (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j) Ê
    (fun ω (j : Fin F.S.r) => w873665 F j ω) (w539138 F) hcard w330255 w347094 w363919 (fun j => hR E w120792 F j) (w677329 F) w513829 w846069 w943045
    hTi hN' w683842

end w920300.w541013.w262893.w599604

end
