module

public import P.M80458
public import P.M32236
public import P.M77476
public import P.M74183
public import P.M59972
public import P.M44247

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w481474
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w209802 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [w541013.v163401, w909024, v690086.w178017.w623945, w577046]

theorem w927332 (E : w541013 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have h : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hr.trans ((pow_le_pow_right₀ w081952 (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

theorem w028137 (E : w541013 L) (hE : E.v364617 1) {m r q : ℕ} (hs : E.v886155 m r q) :
    Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) ≤ E.sc.T := by linarith
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hW := E.w654594.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ w857782) hW.2.2.1
  have w665466 : E.g.β⁻¹ ≤ E.sc.τ := E.w654594.1.1.2
  have w813904 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ w813904 (by have := hE.1; omega)).trans hW.2.2.2.1
  have w053036 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [w541013.Υ, Nat.cast_pow]; exact E.w512968
  have w460004 : 5 ≤ E.P := E.w982104
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast w460004
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ (E.P : ℝ) - 1 by linarith) (Fintype.card E.w.D)
    have h1 : (1 : ℝ) + ((E.P : ℝ) - 1) = E.P := by ring
    rw [h1] at hb
    have h2 : (Fintype.card E.w.D : ℝ) ≤ 1 + (Fintype.card E.w.D : ℝ) * ((E.P : ℝ) - 1) := by
      nlinarith [(Nat.cast_nonneg (Fintype.card E.w.D) : (0 : ℝ) ≤ _)]
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    exact h2.trans (hb.trans (E.pow_le.trans hZT))
  have w971163 : 0 ≤ E.sc.lo := le_trans (by linarith) hlo
  have w907708 : E.g.β * E.sc.T ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.g.β * E.sc.T ^ 4 ≤ (E.g.β * E.sc.T) ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
    have a2 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
    have a3 : E.sc.lo ^ 4 = (E.sc.lo ^ 2) ^ 2 := by ring
    have w560602 : (E.sc.lo ^ 2) ^ 2 ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) w053036 2
    linarith
  have w814361 : 0 < E.g.β := by linarith
  have w036682 : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have w747348 : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) = E.sc.T ^ 4 := by field_simp
    have w583709 : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul w665466 w907708 (by positivity) (le_trans (by positivity) w665466)
    have w462446 : 32 * E.sc.T ≤ E.sc.T ^ 4 := by
      have t2 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
        nlinarith [mul_nonneg w404670 (by linarith [E.sc.w487912] : (0 : ℝ) ≤ E.sc.T - 32)]
      exact t2.trans (pow_le_pow_right₀ w857782 (by norm_num))
    linarith
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have w895930 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < E.P) r
  have w190203 : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos w895930 (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) hq
  rw [div_le_iff₀ w190203]
  have w551961 : 0 ≤ E.sc.τ := le_trans (by positivity) w665466
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) = ((E.P ^ r : ℕ) : ℝ) * (32 * Fintype.card E.w.D) / 32 := by ring
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.τ * (E.Υ : ℝ) ^ 2) / 32 := by gcongr
    _ = E.sc.τ / 32 * (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) := by ring
    _ ≤ E.sc.τ / 32 * q := mul_le_mul_of_nonneg_left hq (by positivity)

theorem v377980 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.v886155 m r (q i)) → E.w295295 X →
      ∃ w220291 : ι → w131897 → w778835 E.w.D E.top, E.w295295 w220291 ∧
        ∀ i, v780494 (fun o => E.v163401 r (w220291 i) o ≠ E.v163401 r (X i) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q _ X hr hs hX => ?_⟩
  have w578864 := w927332 E hr
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (le_mul_of_one_le_right (Nat.zero_le _)
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne E.Υ)))) (hs i).2.1
  have hX' : w369767 (fun o i => X i o) := hX
  obtain ⟨Ê, w943045, w337904⟩ := w111521.w095266 (E.P ^ r) q X hk hX'
  have w542075 : w369767 (fun ω => ((fun i => Ê i ω), ())) :=
    w063112.w523873 w943045 (Equiv.prodPUnit (ι → w778835 E.w.D (E.P ^ r))).symm
  obtain ⟨w220291, hXs, hres⟩ := w219128.w591237 E r w578864 Ê (fun _ => ()) w542075
  refine ⟨w220291, w063112.w812984 hXs, fun i => ?_⟩
  rw [hres i]
  have h1 : ∀ o, E.v163401 r (X i) o = fun j => (((X i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (w209802 E r (X i) o)
  simp only [h1]
  exact (w337904 i).trans (w028137 E hE (hs i))

theorem w104478 (E : w541013 L) {μ : Type} [Fintype μ] [DecidableEq μ] (G : Matrix (Option μ) (Option μ) ℤ)
    (w220291 : Option μ → w131897 → w778835 E.w.D E.top) (hG : G = 1 ∨ G = w818103 μ) (hX : E.w295295 w220291) :
    E.w295295 (fun i ω => ∑ j, G i j • w220291 j ω) ∧
      ∀ r : ℕ, (r : ℝ) ≤ E.Z ^ 3 → ∀ i, E.v163401 r (fun ω => ∑ j, G i j • w220291 j ω) = E.w943211 G r w220291 i := by
  classical
  let F : (Option μ → w778835 E.w.D E.top) →+ (Option μ → w778835 E.w.D E.top) :=
    { toFun := fun x i => ∑ j, G i j • x j
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [smul_add, Finset.sum_add_distrib] }
  have hF : Function.Surjective F := by
    rcases hG with rfl | rfl
    · intro y
      refine ⟨y, ?_⟩
      funext i
      simp [F, Matrix.one_apply]
    · intro y
      refine ⟨fun j => match j with
        | none => y none
        | some k => y (some k) - y none, ?_⟩
      funext i
      cases i with
      | none => simp [F, w541013.w818103, Fintype.sum_option]
      | some k => simp [F, w541013.w818103, Fintype.sum_option, ite_smul]
  have hX' : w369767 (fun o i => w220291 i o) := hX
  refine ⟨w369767.comp hX' (w904530 F hF), fun r hr i => ?_⟩
  have w578864 := w927332 E hr
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ w578864
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hres : ∀ (Y : w131897 → w778835 E.w.D E.top) (o : w131897) (j : E.w.D), E.v163401 r Y o j = g (Y o j) := by
    intro Y o j
    show E.v163401 r Y o j = ZMod.cast (Y o j)
    rw [w209802, ZMod.cast_eq_val, Int.cast_natCast]
  funext o j
  simp only [hres, w541013.w943211, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]

end w920300.w541013.w481474

end
