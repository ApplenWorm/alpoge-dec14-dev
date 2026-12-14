module

public import P.M91504
public import P.M82776
public import P.M28963
public import P.M90078
public import P.M44164

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w053634

theorem w653442 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : w354910 L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, w131897 → w778835 E.w.D (q i))
      (W : ∀ i, w131897 → w778835 E.w.D (q' i)), G = w818103 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.w323743 m s (q i)) → (∀ i, E.w323743 m s (q' i)) → E.w328791 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.v886155 m r (q i)) → (∀ i, E.v886155 m r (q' i)) → E.w295295 X → E.w295295 W →
      (∀ i, v780494 (fun ω => E.v163401 r (W i) ω ≠ E.w943211 G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.v040221 (E.w158919 (fun _ => s) q' W)) (E.S.v040221 (E.w158919 (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := w722392 (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := w721057.w874454 (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := w983074.w481670 (L := L)
  obtain ⟨c₄, h₄⟩ := w983074.w644046 (L := L)
  obtain ⟨w319233, h₅⟩ := w660292.w731247 (L := L)
  refine ⟨max k₁ k₂, max (max c₁ c₂) (max c₃ (max c₄ w319233)), fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX
    w784762 w561876 w324854 w217322 w606438 w436931 hres => ?_⟩
  subst hG
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have w683599 : ∀ k₀ ≤ max k₁ k₂, E.w328791 m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    w328791.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ w081952 hk)) w561876
  obtain ⟨hm1, hmn, w677183, hon, -⟩ := hfX none
  obtain ⟨e, w671154, w601845, -⟩ := h₃ E (hE.mono (by omega)) m r hm1 w677183 hmn hr
  have hP0 : E.P ≠ 0 := E.p.1.P.prop.ne_zero
  let w010739 : Option μ → ℕ := fun i => Option.elim i (E.P ^ e) (fun _ => E.P ^ e * E.Υ ^ 2)
  have w516914 : ∀ i, NeZero (w010739 i) := fun i => ⟨by
    cases i with
    | none => exact pow_ne_zero _ hP0
    | some _ => exact mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (NeZero.ne E.Υ))⟩
  have w910240 : ∀ i, E.v886155 m r (w010739 i) := fun i => by
    cases i with
    | none => exact w671154
    | some _ => exact w601845
  have w604799 : ∀ i, E.w323743 m s (w010739 i) := fun i =>
    ⟨hm1, hmn, w677183, hon, h₄ E (hE.mono (by omega)) m r (w010739 i) hm1 w677183 hmn hr (w910240 i)⟩
  have w795422 : r ≤ e := by
    have h1 : E.P ^ r * E.Υ ^ 2 ≤ E.P ^ e := w671154.2.1
    have h2 : E.P ^ r ≤ E.P ^ e :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) h1
    exact (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by norm_num) E.w982104)).1 h2
  have w895930 : ∀ k : μ, E.P ^ r ∣ w010739 (some k) := fun _ =>
    Dvd.dvd.mul_right (pow_dvd_pow _ w795422) _
  obtain ⟨V, w772488, hV⟩ := h₅ E (hE.mono (by omega)) m r q w010739 X w324854 w910240 w606438
  have hτ := E.sc.w282656
  have d1 := h₁ E (hE.mono (by omega)) m r (fun _ => s) q w010739 X V hcard (fun i => hfX i) w604799
    (fun _ => w683599 k₁ (le_max_left _ _)) w324854 w910240 w606438 w772488 (fun i => (hV i).trans (by linarith))
  have d2 := h₂ E (hE.mono (by omega)) m r e s w010739 V rfl (fun _ => rfl) hcard hr w604799
    (w683599 k₂ (le_max_right _ _)) w910240 w772488
  have w300820 : ∀ i, v780494 (fun o => E.v163401 r (w338991.w547977 E V i) o ≠ E.v163401 r (W i) o) ≤ E.sc.τ / 8 := by
    intro i
    cases i with
    | none =>
      calc _ ≤ v780494 (fun o => E.v163401 r (X none) o ≠ E.v163401 r (V none) o ∨
            E.v163401 r (W none) o ≠ E.w943211 (w818103 μ) r X none o) := by
            apply w338991.w068157
            intro o ho
            rw [w338991.w036032]
            by_contra hc
            push Not at hc
            exact ho (hc.1.symm.trans hc.2.symm)
        _ ≤ _ := (w338991.w278166 _ _).trans (by linarith [hV none, hres none])
    | some k =>
      calc _ ≤ v780494 (fun o => (E.v163401 r (X (some k)) o ≠ E.v163401 r (V (some k)) o ∨
            E.v163401 r (X none) o ≠ E.v163401 r (V none) o) ∨
            E.v163401 r (W (some k)) o ≠ E.w943211 (w818103 μ) r X (some k) o) := by
            apply w338991.w068157
            intro o ho
            rw [w338991.w089831]
            by_contra hc
            push Not at hc
            apply ho
            rw [w338991.w477734 E V r k (w895930 k) o, ← hc.1.1, ← hc.1.2, hc.2]
        _ ≤ v780494 (fun o => E.v163401 r (X (some k)) o ≠ E.v163401 r (V (some k)) o ∨
            E.v163401 r (X none) o ≠ E.v163401 r (V none) o) +
            v780494 (fun o => E.v163401 r (W (some k)) o ≠ E.w943211 (w818103 μ) r X (some k) o) :=
          w338991.w278166 _ _
        _ ≤ (v780494 (fun o => E.v163401 r (X (some k)) o ≠ E.v163401 r (V (some k)) o) +
            v780494 (fun o => E.v163401 r (X none) o ≠ E.v163401 r (V none) o)) +
            v780494 (fun o => E.v163401 r (W (some k)) o ≠ E.w943211 (w818103 μ) r X (some k) o) := by
          gcongr
          exact w338991.w278166 _ _
        _ ≤ E.sc.τ / 8 := by linarith [hV (some k), hV none, hres (some k)]
  have d3 := h₁ E (hE.mono (by omega)) m r (fun _ => s) w010739 q' (w338991.w547977 E V) W hcard w604799
    (fun i => w784762 i) (fun _ => w683599 k₁ (le_max_left _ _)) w910240 w217322 (w338991.w163685 E w772488) w436931 w300820
  have hz : E.Z⁻¹ * 3 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith [E.w472339]
  have w361900 : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
  have w806963 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    calc 3 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = (E.Z ^ k)⁻¹ * (E.Z⁻¹ * 3) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz w361900
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have t1 := dist_triangle (E.S.v040221 (E.w158919 (fun _ => s) q' W))
    (E.S.v040221 (E.w158919 (fun _ => s) w010739 (w338991.w547977 E V))) (E.S.v040221 (E.w158919 (fun _ => s) q X))
  have t2 := dist_triangle (E.S.v040221 (E.w158919 (fun _ => s) w010739 (w338991.w547977 E V)))
    (E.S.v040221 (E.w158919 (fun _ => s) w010739 V)) (E.S.v040221 (E.w158919 (fun _ => s) q X))
  rw [dist_comm] at d1 d3
  linarith

end w053634

end w920300.w541013

end
