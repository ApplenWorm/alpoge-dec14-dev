module
public import P.M92711
public import P.M81457
public import P.M44948
public import P.M47320
public import P.M41177
public import P.M10674
public import P.M17602
public import P.M35835

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w821227.w833065
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {N : w816164 M}

theorem w670645 {a b K : ℝ} (h : ∀ D : ℕ, |a - b| ≤ K / (p : ℝ) ^ D) : a = b := by
  have lim := w920300.w296662.w521680.w705962 p K
  have h0 : |a - b| ≤ 0 := ge_of_tendsto' lim h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

theorem w968051 {L : Type*} [w694147 L] (e : w033884 L) (x : w560912 L) : w225675 (e • x) = w225675 x := by
  have h := w033884.w335579 e x x
  rw [w206583, w206583] at h
  exact (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 h

theorem w320487 (w523976 : ∀ a, N.up.v008408 {a} = 0) (w070485 : N.up.v463997 = 0) (w070265 : N.w807418.v463997 = 0)
    {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥)
    {C : ℝ≥0} (w163632 : 0 < C)
    (w752278 : ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 → ∀ D : ℕ,
      w357961.w560388.w623087 ((v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up (C⁻¹ • y) N.w807418)).v892529 ((s : w702044 p) : OnePoint (w702044 p)))
        (w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D)) :
    w225675 (v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up (C⁻¹ • y) N.w807418)) = w225675 (C⁻¹ • y) ∧
      w530770 (w628217.w220534 _ N.up) (v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up (C⁻¹ • y) N.w807418)) = w530770 N.up (C⁻¹ • y) ∧
      w530770 (w628217.w220534 _ N.w807418) (v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up (C⁻¹ • y) N.w807418)) = w530770 N.w807418 (C⁻¹ • y) := by
  classical
  set w : M.F := C⁻¹ • y with hw
  set h := v090231 p (w357961.w560388.w592841 p) (w357961.w560388.w741632 N.up w N.w807418) with hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have w105227 : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by linarith) D
  obtain ⟨m, -, hdist⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 → ∀ D : ℕ,
      dist (h.v892529 ((s : w702044 p) : OnePoint (w702044 p))) (w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹ • w)
        ≤ 3 / (p : ℝ) ^ D * m :=
    ⟨_, Real.sqrt_nonneg _, fun s hs D =>
      w920300.w296662.w521680.w192371 (div_nonneg (by norm_num) (w105227 D).le) (w752278 s hs D)⟩
  have key : ∀ s : (w702044 p)ˣ, (s : w702044 p) ≠ 1 → ∀ z : M.F, N.w746031 z →
      w530770 z (h.v892529 ((s : w702044 p) : OnePoint (w702044 p))) = w530770 z w := by
    intro s hs z hz
    refine w670645 (p := p) (K := w225675 z * 3 * m) fun D => ?_
    have h1 := w366186 z (h.v892529 ((s : w702044 p) : OnePoint (w702044 p)))
      (w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹ • w)
    have h2 : w530770 z (w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹ • w) = w530770 z w := by
      have := w033884.w335579 (w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹) z w
      rwa [w364233.w190518 hz] at this
    rw [h2] at h1
    calc |w530770 z (h.v892529 ((s : w702044 p) : OnePoint (w702044 p))) - w530770 z w|
        ≤ w225675 z * dist (h.v892529 ((s : w702044 p) : OnePoint (w702044 p)))
          (w287216 (N.tor p D (w920300.w296662.w717125 D s))⁻¹ • w) := h1
      _ ≤ w225675 z * (3 / (p : ℝ) ^ D * m) := mul_le_mul_of_nonneg_left (hdist s hs D) (w603083 z)
      _ = w225675 z * 3 * m / (p : ℝ) ^ D := by ring
  have w254702 : w225675 h = w225675 w := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w702044 p))
    have w532320 : k ≠ 0 := fun e => hk (by simp [e])
    have w578897 : k ≠ 1 := fun e => hk (by simp [e])
    have hs : ((Units.mk0 k w532320 : (w702044 p)ˣ) : w702044 p) ≠ 1 := by rw [Units.val_mk0]; exact w578897
    refine w670645 (p := p) (K := 3 * m) fun D => ?_
    rw [← w628217.w528274 h (((Units.mk0 k w532320 : (w702044 p)ˣ) : w702044 p) : OnePoint (w702044 p)),
      ← w968051 (w287216 (N.tor p D (w920300.w296662.w717125 D (Units.mk0 k w532320)))⁻¹) w]
    calc _ ≤ dist _ _ := abs_dist_sub_le _ _ 0
      _ ≤ 3 / (p : ℝ) ^ D * m := hdist _ hs D
      _ = 3 * m / (p : ℝ) ^ D := by ring
  haveI : Infinite (OnePoint (w702044 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hip : ∀ z : M.F, N.w746031 z → w530770 (w628217.w220534 _ z) h = w530770 z w := by
    intro z hz
    have hfin : ({OnePoint.infty, ((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p))} :
        Set (OnePoint (w702044 p))).Finite := Set.toFinite _
    have hT := w628217.w784594 (w628217.w220534 _ z) h
    refine (tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_))
    · filter_upwards [hfin.compl_mem_cofinite] with s hs
      induction s using OnePoint.rec with
      | infty => simp at hs
      | coe k =>
        have w532320 : k ≠ 0 := by rintro rfl; simp at hs
        have w578897 : k ≠ 1 := by rintro rfl; simp at hs
        have hs1 : ((Units.mk0 k w532320 : (w702044 p)ˣ) : w702044 p) ≠ 1 := by rw [Units.val_mk0]; exact w578897
        have := key (Units.mk0 k w532320) hs1 z hz
        rw [Units.val_mk0] at this
        rw [w628217.w714518]
        exact this.symm
  exact ⟨w254702, hip N.up (w560912.w880964.w472739 N.w224517), hip N.w807418 (w560912.w880964.w190929 N.w224517)⟩

end w920300.w047857.w821227.w833065
