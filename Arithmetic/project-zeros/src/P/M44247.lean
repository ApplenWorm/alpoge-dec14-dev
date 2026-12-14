module

public import P.M22798
public import P.M43750
public import P.M19182
public import P.M52545

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

namespace w231364

theorem w188270 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (u v : ι → X) :
    ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons]
    exact (w357961.w903466.w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w377017 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (w381257 s u) (w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  exact w188270 u v _

theorem w866054 {Γ : Type} [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) : w369767 fun o (_ : Unit) => E o := by
  have h' := w063112.w523873 h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem w463525 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (x : X) :
    (w381257 Finset.univ fun _ : Unit => (1 : ℝ≥0) • x) = x := by
  rw [w531503 Finset.univ _ (Finset.mem_univ ()) fun i _ hi => absurd (Subsingleton.elim i ()) hi]
  exact one_smul _ _

theorem w201753 (hc : 1 ≤ c) {m : ℕ} {a : w354910 L} (ha : w733139 w sc c B m a) :
    w.w231743 sc.ω ∧ w.w809109 ≤ sc.T ∧ 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo ∧ 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨⟨-, w665466⟩, -⟩, ⟨⟨-, -, w874779, hlo, -, -, -, -⟩, w875379, w916902⟩⟩, -, -⟩ := ha
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have hc1 : (1 : ℝ) ≤ w.w809109 := w110546.trans hdc
  have w450995 : w.w809109 ≤ w.w809109 ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have w251034 : w.w809109 ≤ sc.T := w450995.trans w916902
  have h4 : 4 * w.w809109 ≤ sc.T := by
    rcases le_or_gt w.w809109 25 with h | h
    · linarith
    · have h2 : w.w809109 ^ 2 ≤ w.w809109 ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
      nlinarith
  have w195375 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans w874779
  have w320978 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 (by linarith)
  have w651980 : g.β * sc.T ≤ sc.lo :=
    (le_of_eq (pow_one _).symm).trans ((pow_le_pow_right₀ w320978 hc).trans hlo)
  have w814361 : 0 < g.β := by linarith
  have w313550 : sc.T ≤ sc.τ * sc.lo := by
    calc sc.T = g.β⁻¹ * (g.β * sc.T) := by field_simp
      _ ≤ sc.τ * sc.lo := mul_le_mul w665466 w651980 (by linarith) sc.w282656.le
  exact ⟨w875379.2.1, w251034, by linarith, by linarith⟩

end w231364

theorem w984399 (hc : 1 ≤ c) {m q q' : ℕ} [NeZero q] [NeZero q'] {a : w354910 L}
    (ha : w733139 w sc c B m a) (hq : w668408 w sc m q) (hq' : w668408 w sc m q') {X : w131897 → w778835 w.D q}
    {X' : w131897 → w778835 w.D q'} (hX : w369767 X) (hX' : w369767 X')
    (h : v780494 (fun o => w.w623945 1 X o ≠ w.w623945 1 X' o) ≤ sc.τ / 2) :
    dist (R.w293067 a q X) (R.w293067 a q' X') ≤ 20 * sc.e := by
  classical
  obtain ⟨hIn, w251034, w271717, w206306⟩ := w231364.w201753 hc ha
  have hn : (w816080.depth sc m).n = m := w816080.w495889 ha.1 ha.2.1
  have hTν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]
    linarith [sc.w487912]
  have t1 := R.w973593 m (fun _ : Unit => a) (fun _ => q) (fun _ => X) (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have t2 := R.w973593 m (fun _ : Unit => a) (fun _ => q') (fun _ => X') (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  rw [w231364.w463525] at t1 t2
  have hτ := sc.w282656
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have w059889 : ∀ P ∈ (w816080.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → w131897 →
      ZMod ((P : ℕ) ^ (w816080.depth sc m).n),
      w.w356504 P (w816080.depth sc m).n ((w816080.depth sc m).τ / 4) E (fun _ => w.w623945 1 X) := by
    intro P hP
    have hPs : P ∈ w.w467740 := hIn hP
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have w597482 : (0 : ℝ) ≤ sc.Y := (Nat.cast_nonneg _).trans w768970
    have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have w462571 : (P : ℝ) ^ (w816080.depth sc m).n ≤ sc.Y ^ m := by
      rw [hn]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 m
    have w556062 : (0 : ℝ) ≤ sc.Y ^ m := pow_nonneg w597482 m
    have w166180 : sc.Y ^ m * sc.lo ≤ q := hq.1
    have w158248 : (P : ℝ) ^ (w816080.depth sc m).n ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right w556062 w206306
      linarith
    have hPQ : (P : ℕ) ^ (w816080.depth sc m).n ≤ q := by exact_mod_cast w158248
    obtain ⟨E, w904687, w736808⟩ := w.w715382 hPs (w816080.depth sc m).n q hPQ (fun _ => le_rfl)
      (fun _ : Unit => X) (w231364.w866054 hX)
    refine ⟨E, w904687, fun α τ' => (w736808 α τ').trans ?_⟩
    show (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4
    push_cast
    rw [div_le_iff₀ w190203]
    have e1 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ (w816080.depth sc m).n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
      mul_le_mul_of_nonneg_left w462571 w579870
    have e2 : (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.Y ^ m * (sc.τ * sc.lo) / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left w271717 w556062]
    have w694113 : sc.Y ^ m * (sc.τ * sc.lo) / 4 ≤ sc.τ / 4 * q := by
      have := mul_le_mul_of_nonneg_left w166180 (by linarith : (0 : ℝ) ≤ sc.τ / 4)
      nlinarith
    linarith
  have w528567 : ∀ α : Unit, v780494 (fun o => w.w623945 1 X o ≠ w.w623945 1 X' o) ≤ (w816080.depth sc m).τ / 2 := by
    intro _
    show _ ≤ sc.τ / 2
    linarith
  exact w883580.Field.v690086.w178017.w937997.v591684 (w := w) (sc := w816080.depth sc m) t1 t2 hIn w251034 w528567 w059889

theorem w858197 (sc : w816080) : 20 * sc.e ≤ sc.e * sc.T ^ 2 := by
  have hT := sc.w487912
  have he := sc.w126749
  have h2 : (20 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem w561136 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (hq : w668408 w sc m q) (hq' : w668408 w sc m q') {X : w131897 → w778835 w.D q} {X' : w131897 → w778835 w.D q'} (hX : w369767 X)
    (hX' : w369767 X') (h : v780494 (fun o => w.w623945 1 X o ≠ w.w623945 1 X' o) ≤ sc.τ / 2) :
    dist (R.w293067 a q X) (R.w293067 a q' X') ≤ sc.e * sc.T ^ 2 :=
  (R.w984399 hc ha hq hq' hX hX' h).trans (w858197 sc)

theorem w273618 {ν : Type} [Fintype ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → w354910 L} (hc : 1 ≤ c) (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ha : ∀ i, w733139 w sc c B m (a i))
    (hq : ∀ i, w668408 w sc m (q i)) (hq' : ∀ i, w668408 w sc m (q' i)) {X : ∀ i, w131897 → w778835 w.D (q i)}
    {X' : ∀ i, w131897 → w778835 w.D (q' i)} (hX : ∀ i, w369767 (X i)) (hX' : ∀ i, w369767 (X' i))
    (h : ∀ i, v780494 (fun o => w.w623945 1 (X i) o ≠ w.w623945 1 (X' i) o) ≤ sc.τ / 2) :
    dist (w381257 Finset.univ fun i => R.w293067 (a i) (q i) (X i))
      (w381257 Finset.univ fun i => R.w293067 (a i) (q' i) (X' i)) ≤ sc.e * sc.T ^ 2 := by
  have he := sc.w126749
  have hT := sc.w487912
  calc _ ≤ ∑ i, dist (R.w293067 (a i) (q i) (X i)) (R.w293067 (a i) (q' i) (X' i)) := w231364.w377017 _ _ _
    _ ≤ ∑ _i : ν, 20 * sc.e :=
        Finset.sum_le_sum fun i _ => R.w984399 hc (ha i) (hq i) (hq' i) (hX i) (hX' i) (h i)
    _ = (Fintype.card ν : ℝ) * (20 * sc.e) := by simp
    _ ≤ sc.T * (20 * sc.e) := mul_le_mul_of_nonneg_right hν (by linarith)
    _ ≤ sc.e * sc.T ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0 : ℝ) ≤ sc.T)) (by linarith : (0 : ℝ) ≤ sc.T - 20)]

end w920300.v476373
