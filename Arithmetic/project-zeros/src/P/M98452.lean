module

public import P.M22798
public import P.M19182
public import P.M89921

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w774467
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}

theorem w629831 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (u : Unit → X) :
    w381257 Finset.univ u = u () := by
  simp only [w381257, Finset.univ_unique, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, w360789]

theorem v075138 {m : ℕ} {a : w354910 L} (ha : w733139 w sc c B m a) :
    w.w809109 ≤ sc.T ∧ w.w231743 sc.ω ∧ (w816080.depth sc m).n = m := by
  obtain ⟨h1, h2, g, hR, -, -⟩ := ha
  obtain ⟨-, -, w875379, w916902⟩ := hR
  refine ⟨?_, w875379.w131364, w816080.w495889 h1 h2⟩
  rcases le_or_gt w.w809109 1 with h | h
  · linarith [sc.w487912]
  · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans w916902

theorem w777609 (R : v476373 w sc c B) {m q : ℕ} [NeZero q] {a : w354910 L} (ha : w733139 w sc c B m a)
    (hq : w668408 w sc m q) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    w.w937997 (w816080.depth sc m) (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (fun _ => w.w623945 1 X) (R.w293067 a q X) := by
  have h := R.w973593 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.w487912]) (fun _ => ha) (fun _ => hq)
    (fun _ => hX) (fun _ => le_rfl)
  rw [w629831] at h
  simpa only [one_smul] using h

theorem w763269 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ m), w.w356504 P m (sc.τ / 4) E (fun _ => w.w623945 1 X) := by
  obtain ⟨w251034, hIn, -⟩ := v075138 ha
  obtain ⟨-, -, g, ⟨⟨⟨-, w665466⟩, ⟨-, -, w874779, hlo, -⟩⟩, -, -, w916902⟩, -, -⟩ := ha
  have hPs : P ∈ w.w467740 := hIn hP
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.w487912
  have hτ := sc.w282656
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w195375 : (1 : ℝ) ≤ g.β := (one_le_pow₀ w857782).trans w874779
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w651980 : g.β * sc.T ≤ sc.lo := (le_self_pow₀ w813904 (by omega)).trans hlo
  have w971163 : 0 < sc.lo := by linarith
  have w597482 : 0 ≤ sc.Y := hP0.trans w768970
  have w022361 : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 w768970 m
  have w158248 : ((P : ℕ) ^ m : ℕ) ≤ q := by
    have h1 : (P : ℝ) ^ m ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have w206306 : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg w597482 m]
      linarith [hq.1]
    exact_mod_cast h1
  have hUX : w369767 fun o (_ : Unit) => X o := by
    let e : w778835 w.D q ≃ (Unit → w778835 w.D q) :=
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
    exact w357961.w080701.w063112.w523873 hX e
  obtain ⟨E, w904687, w655835⟩ := w.w715382 (ν := Unit) hPs m (q := fun _ => q) q w158248 (fun _ => le_rfl)
    (fun _ => X) hUX
  refine ⟨E, w904687, fun α τ' => (w655835 α τ').trans ?_⟩
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w113289 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.w809109 25 with h | h
    · linarith
    · have h2 : w.w809109 ^ 2 ≤ w.w809109 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w102908 : sc.Y ^ m * sc.lo ≤ q := hq.1
  push_cast
  rw [div_le_iff₀ w190203]
  have w004160 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right w665466 (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have w036682 : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have w857546 : 0 ≤ sc.Y ^ m := pow_nonneg w597482 m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left w022361 (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * q := mul_le_mul_of_nonneg_left w102908 (by linarith)

end w920300.v476373.w774467
