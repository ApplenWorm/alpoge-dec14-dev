module
public import P.M23050
public import P.M74242
public import P.M69813
public import P.M62551
public import P.M89781
public import P.M14974
public import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace w798341

theorem w390647 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (hb : w883580.w849085 n b) :
    w883580.w849085 n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, w756633, hz'⟩ := hb
  refine ⟨fun j => (hm j).add (hm' j), ⟨B + B', fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hB j μ) (hB' j μ)
  · simp only [Pi.add_apply]; exact add_le_add (hanti j μ) (w756633 j μ)
  · funext μ; simp [hz j hj, hz' j hj]

theorem w491507 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) :
    w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem w399980 {w779923 : w566519} {a b : ℕ → ℝ → ℝ≥0} (ha : w779923.w616240 a) (hb : w779923.w616240 b) :
    w779923.w616240 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem w414999 {w779923 : w566519} {a : ℕ → ℝ → ℝ≥0} (ha : w779923.w616240 a) (t : ℝ≥0) :
    w779923.w616240 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem w524889 {a b top : ℕ → ℝ → ℝ≥0} (ha : ∀ j μ, a j μ ≤ top j μ) (hb : ∀ j μ, b j μ ≤ top j μ) :
    ∀ j μ, ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ top j μ := by
  intro j μ
  have h := add_le_add (ha j μ) (hb j μ)
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (top j μ + top j μ) := by gcongr
    _ = top j μ := by rw [← two_mul, ← mul_assoc]; norm_num

theorem w599225 (H : v232698 w sc w779923 q q' p g g' top lam) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have w944431 : (2 : ℝ) ≤ sc.T := le_trans (show (2 : ℝ) ≤ 10 by norm_num) (w754179.trans H.w350050.1)
  have w404670 : 0 < sc.T := by linarith
  set M : ℝ := max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with hM
  have hM1 : 1 ≤ M := le_trans (Real.one_le_exp (by positivity)) (le_max_right _ _)
  have hcM : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast hpos, le_trans (le_max_left _ _) hcM, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hcM)
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith); linarith
    have w190203 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have w260099 : Real.log M ≤ sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
      rcases max_cases ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [hM, h, Real.log_mul w190203 (pow_pos w404670 10).ne', Real.log_pow]; push_cast; linarith [H.w147868]
      · rw [hM, h, Real.log_exp]; linarith
    have w203211 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) w944431
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log hpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [H.w654594]

end w798341

open w798341

theorem w401271 (H : v232698 w sc w779923 q q' p g g' top lam)
    {ζ₁ : w551197 w sc q (p + (1 - lam) • g')} {ζ₂ : w551197 w sc q' g} {w890194 : w551197 w sc q p}
    {w289867 : w551197 w sc q ((1 - lam) • g')} {w046715 : w551197 w sc q' ((1 - lam) • g)}
    (hζ₁ : w648824.w464626 ζ₁) (hζ₂ : w648824.w464626 ζ₂) (w637320 : w648824.w464626 w890194) (w119817 : w648824.w464626 w289867) (w417601 : w648824.w464626 w046715)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • w851296 w.A.tow058570 X')
      ((w890194.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • w851296 w.A.tow058570 X') ⊞₂ (w289867.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ w046715.Y X')) ≤
      3 * w648824.v670591 sc 2 := by
  classical
  have w512847 : w369767 Z := w063112.w812984 w437781
  have hX' : w369767 X' := w063112.w949131 w437781
  have w466938 : Indep Z X' := ((w250976).1 w437781).2.2
  obtain ⟨w012778, hYX⟩ := Indep.w381272 w512847 w466938 (fun x : ZMod q' => Equiv.subRight (((x.val : ℕ)) : ZMod q))
  change w369767 (fun o => Z o - ((X' o).val : ZMod q)) at w012778
  change Indep (fun o => Z o - ((X' o).val : ZMod q)) X' at hYX
  set Y : w131897 → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with hY
  set W := w.A.tow058570 with hW
  have hc1 : (1 - lam) ≤ 1 := tsub_le_self
  obtain ⟨Q, w307765, w071167, w328297, w109546⟩ := w599225 H
  haveI : NeZero Q := ⟨w307765.ne'⟩
  have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (show (1 : ℝ) ≤ 10 by norm_num) (w754179.trans H.w350050.1)
  have w826017 : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    H.qq.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg q) (one_le_pow₀ w857782)) w071167)
  obtain ⟨sp, sg, w432980, -⟩ := H.w321324
  obtain ⟨w504903, tg, tg', -⟩ := H.tiles
  have hu : ∀ j μ, (p + (1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using H.le_top j μ
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_right (by positivity)) (hu j μ)
  have hf : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.add_apply]; exact le_add_of_nonneg_left (by positivity)) (hu j μ)
  have w492378 : ∀ j μ, g' j μ ≤ top j μ := fun j μ => by
    rcases H.w718639 j μ with h0 | h1
    · rw [h0]; positivity
    · have h := H.le_top j μ
      rw [H.w834791 j μ (by rw [h1]; exact one_ne_zero), h1, mul_one, add_tsub_cancel_of_le H.w084376] at h
      rw [h1]; exact h
  have hgtop : ∀ j μ, g j μ ≤ top j μ := fun j μ => (H.w131021 j μ).trans (w492378 j μ)
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ =>
    le_trans (by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_of_le_one_left (by positivity) hc1) (hgtop j μ)
  have sup : ∀ a : ℕ → ℝ → ℝ≥0, w883580.w849085 sc.n a → w779923.w616240 a → (∀ j μ, a j μ ≤ top j μ) →
      Nonempty (w.w514595 sc Q a) ∧ (∃ ζ : w551197 w sc q a, w648824.w464626 ζ) ∧ (∃ ζ : w551197 w sc q' a, w648824.w464626 ζ) :=
    fun a w537118 ta ha => ⟨(H.w746093 a w537118 ta ha).1 Q w328297 w109546, (H.w746093 a w537118 ta ha).2.1, (H.w746093 a w537118 ta ha).2.2⟩
  have w592866 := w390647 sp (w491507 w432980 (1 - lam))
  have w753228 := w399980 w504903 (w414999 tg' (1 - lam))
  have w550933 := sup p sp w504903 hp
  have w151283 := sup _ (w491507 w432980 (1 - lam)) (w414999 tg' (1 - lam)) hf
  have w271964 := sup _ w592866 w753228 hu
  have w497909 := sup _ (w491507 w592866 _) (w414999 w753228 _) (w524889 hp hf)
  have w407994 := sup _ (w491507 (w390647 w592866 sp) _) (w414999 (w399980 w753228 w504903) _) (w524889 hu hp)
  have S_2 := sup _ (w491507 (w390647 w592866 (w491507 w432980 (1 - lam))) _)
    (w414999 (w399980 w753228 (w414999 tg' (1 - lam))) _) (w524889 hu hf)
  have w857812 := sup g sg tg hgtop
  have w291612 := sup _ (w491507 sg (1 - lam)) (w414999 tg (1 - lam)) hcg
  have w655643 := sup _ (w491507 (w390647 sg (w491507 sg (1 - lam))) _)
    (w414999 (w399980 tg (w414999 tg (1 - lam))) _) (w524889 hgtop hcg)
  have hA := w648824.w875856 w071167 w109546 H.w350050 w550933.1.some w151283.1.some w271964.1.some w497909.1.some w497909.2.1.choose_spec
    w407994.1.some w407994.2.1.choose_spec S_2.1.some S_2.2.1.choose_spec w637320 w119817 hζ₁ Y w012778
  change dist (w890194.Y Y ⊞₂ w289867.Y Y) (ζ₁.Y Y) ≤ w648824.v670591 sc 2 at hA
  have hS := w648824.w276882 (1 - lam) w826017 w109546 H.w350050 w857812.1.some w291612.1.some w655643.1.some w655643.2.2.choose_spec hζ₂ w417601 X' hX'
  change dist ((1 - lam) • ζ₂.Y X') (w046715.Y X') ≤ _ at hS
  have w845128 : (w890194.Y Y).v463997 = 0 := w890194.mean Y w012778
  have w841755 : (w289867.Y Y).v463997 = 0 := w289867.mean Y w012778
  have w048111 : (w890194.Y Y ⊞₂ w289867.Y Y).v463997 = 0 := by rw [w560912.w115079, w845128, w841755, add_zero]
  have fa : v050344 Y (w890194.Y Y) := w890194.fix Y w012778
  have fb : v050344 Y (w289867.Y Y) := w289867.fix Y w012778
  have w941228 : v050344 X' (w046715.Y X') := w046715.fix X' hX'
  have mF : (lam • w851296 W X').v463997 = 0 := w920300.w889322.w187570 lam X' hX'
  have w461042 : v050344 X' (lam • w851296 W X') := w849039.w979112 (w866599 hX'.1) lam
  have e1 := (w986775 (W := W) hYX (w518011 w845128) (w518011 w841755) (w518011 w048111) fa fb w461042 w941228).2.2
  have e2 := (w408906 (W := W) hYX (w518011 w048111) (w849039.w005887 fa fb) w941228 w461042).2
  have key : (w890194.Y Y ⊞₂ lam • w851296 W X') ⊞₂ (w289867.Y Y ⊞₂ w046715.Y X') =
      ((w890194.Y Y ⊞₂ w289867.Y Y) ⊞₂ w046715.Y X') ⊞₂ lam • w851296 W X' := by
    rw [e1, w661912 (lam • w851296 W X') (w046715.Y X'), e2]
  rw [key]
  have w404670 : (0 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 ≤ w648824.v670591 sc 2 := Real.rpow_nonneg w404670 _
  have w780043 : ((1 - lam : ℝ≥0) : ℝ) ≤ 1 := by simpa using NNReal.coe_le_coe.2 hc1
  calc _ ≤ dist (ζ₁.Y Y ⊞₂ (1 - lam) • ζ₂.Y X') ((w890194.Y Y ⊞₂ w289867.Y Y) ⊞₂ w046715.Y X') := w849039.w478103 _ _ _
    _ ≤ dist (ζ₁.Y Y) (w890194.Y Y ⊞₂ w289867.Y Y) + dist ((1 - lam) • ζ₂.Y X') (w046715.Y X') := w933315 _ _ _ _
    _ ≤ w648824.v670591 sc 2 + (1 + ((1 - lam : ℝ≥0) : ℝ)) * w648824.v670591 sc 2 := add_le_add (by rw [dist_comm]; exact hA) hS
    _ ≤ 3 * w648824.v670591 sc 2 := by nlinarith [mul_nonneg (sub_nonneg.2 w780043) he0]

end w920300.v193216.w523470.w405892
