module

public import P.M22798
public import P.M71056
public import P.M42796
public import P.M77683
public import P.M44242
public import P.M81086

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w688120 {m q q' q'' : ℕ} [NeZero q] [NeZero q'] [NeZero q''] {a a' : w354910 L}
    (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (ha' : w733139 w sc c B m a') (hle : ∀ τ k μ, a τ k μ ≤ a' τ k μ)
    (hq : w668408 w sc m q) (hq' : w668408 w sc m q') (hq'' : w668408 w sc m q'') {X : w131897 → w778835 w.D q}
    {Y : w131897 → w778835 w.D q'} {X' : w131897 → w778835 w.D q''} (hXY : w369767 (v908891 X Y)) (hX' : w369767 X') (s : 𝓞 L)
    (hs : s = 1 ∨ s = -1) (h : v780494 (fun o => w.w623945 1 X' o ≠ w.w623945 1 X o + s * w.w623945 1 Y o) ≤ sc.τ / 8) :
    dist (R.w293067 a q'' X' ⊞₂ R.w293067 a' q' Y) (R.w293067 a q X ⊞₂ R.w293067 a' q' Y) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hm1, hmn, g, w080981, w850534, hon⟩ := ha
  have ha₀ : w733139 w sc c B m a := ⟨hm1, hmn, g, w080981, w850534, hon⟩
  obtain ⟨-, -, g', -, -, w434639⟩ := id ha'
  obtain ⟨hX, hY, -⟩ := w250976.1 hXY
  have w007926 : (w816080.depth sc m).n = m := w816080.w495889 hm1 hmn
  have hx := w933630.w984523 R ha₀ ha' hq'' hq' hX' hY
  have hx' := w933630.w984523 R ha₀ ha' hq hq' hX hY
  obtain ⟨⟨⟨-, w665466⟩, -, -, w874779, w691213, -⟩, -, w223238, w916902⟩ := w080981
  have w660186 : w.w231743 sc.ω := w883580.Field.v690086.w178017.w183439.w131364 w w223238
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have w718289 : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w336675 : 1 ≤ w.w809109 := w110546.trans w718289
  have hT : 100 ≤ sc.T := sc.w487912
  have w798550 : w.w809109 ≤ sc.T := (le_self_pow₀ w336675 (by norm_num : (10 : ℕ) ≠ 0)).trans w916902
  have h32 : 32 * w.w809109 ≤ sc.T := by
    rcases le_or_gt w.w809109 2 with h2 | h2
    · linarith
    · have w004267 : (2 : ℝ) ^ 9 ≤ w.w809109 ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have w754179 : w.w809109 ^ 10 = w.w809109 * w.w809109 ^ 9 := by ring
      nlinarith
  have w857782 : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ w857782 hc0).trans w874779
  have w814361 : 0 < g.β := by linarith
  have w320978 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ w320978 hc0).trans w691213
  have w206306 : 1 ≤ sc.lo := w320978.trans hlo
  have hτ : 0 < sc.τ := sc.w282656
  have w607208 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right w665466 w814361.le
    rwa [inv_mul_cancel₀ w814361.ne'] at this
  have w589451 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.w809109) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have w694113 : w.w809109 ≤ sc.τ * g.β * w.w809109 := le_mul_of_one_le_left (by linarith) w607208
    linarith
  have w820612 : Loc (fun _ : w131897 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have w152520 : H (fun _ : w131897 => ()) ≤ (w816080.depth sc m).T ^ 2 := by
    have : H (fun _ : w131897 => ()) = 0 := by simp [H, v780494]
    rw [this]
    positivity
  have key := w315057 (sd := w816080.depth sc m) w798550 w660186 hx hx' w820612 w820612 w152520 w152520
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [w903466.v720974, w903466.w360789] at key
    calc _ ≤ 0 + (w816080.depth sc m).e * (w816080.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.w467740 := w660186 hP
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have w597482 : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans w768970
  have w022361 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 m
  have w857546 : 0 ≤ sc.Y ^ m := pow_nonneg w597482 m
  have hQ : sc.Y ^ m * sc.lo ≤ min (q : ℝ) (q' : ℝ) := le_min hq.1 hq'.1
  have w332728 : (0 : ℝ) < ((min q q' : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_min (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.pos_of_ne_zero (NeZero.ne q')))
  have hPQ : (P : ℕ) ^ (w816080.depth sc m).n ≤ min q q' := by
    rw [w007926]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ ((min q q' : ℕ) : ℝ) := by
      push_cast
      calc ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := w022361
        _ ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right w857546 w206306
        _ ≤ _ := hQ
    exact_mod_cast this
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / ((min q q' : ℕ) : ℝ) ≤
      sc.τ / 32 := by
    rw [div_le_iff₀ w332728, w007926]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left w022361 (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right w589451 w857546
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * min (q : ℝ) (q' : ℝ) := mul_le_mul_of_nonneg_left hQ (by positivity)
  obtain ⟨E', w745764⟩ := w273651.w953967 w hSp (w816080.depth sc m).n (min q q') hPQ
    (min_le_left _ _) (min_le_right _ _) hXY
  have hE := w273651.w515137 w hSp w745764 s hs h
  have hA : ∀ i : Fin 2 × (L ≃ₐ[ℚ] L), w849085 (w816080.depth sc m).n (![a, a'] i.1 i.2) := by
    rintro ⟨i, τ⟩
    rw [w007926]
    fin_cases i
    · simpa using (hon τ).1
    · simpa using (w434639 τ).1
  have hle' : ∀ τ k μ, ![a, a'] (0 : Fin 2) τ k μ ≤ ![a, a'] (1 : Fin 2) τ k μ := by
    intro τ k μ
    simpa using hle τ k μ
  refine ⟨w031335.w292614 (w.w293067 P (w816080.depth sc m).n s) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨w745764.1, fun α τ => (w745764.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := w031335.w657379 w hSp hA hle' w745764 (w.w293067 P (w816080.depth sc m).n s)
  simp only [hcone, dist_self, le_refl]

theorem w526637 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → w354910 L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, w733139 w sc c B m (a i)) (ha' : ∀ i, w733139 w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, w668408 w sc m (q i)) (hq' : ∀ i, w668408 w sc m (q' i))
    (hq'' : ∀ i, w668408 w sc m (q'' i)) {X : ∀ i, w131897 → w778835 w.D (q i)} {Y : ∀ i, w131897 → w778835 w.D (q' i)}
    {X' : ∀ i, w131897 → w778835 w.D (q'' i)} (hXY : w369767 (v908891 (fun o i => X i o) (fun o i => Y i o)))
    (w559208 : w369767 (v908891 (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, v780494 (fun o => w.w623945 1 (X' i) o ≠ w.w623945 1 (X i) o + s i * w.w623945 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((w381257 Finset.univ fun i => R.w293067 (a i) (q'' i) (X' i)) ⊞₂ w381257 Finset.univ fun i => R.w293067 (a' i) (q' i) (Y i))
      ((w381257 Finset.univ fun i => R.w293067 (a i) (q i) (X i)) ⊞₂ w381257 Finset.univ fun i => R.w293067 (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  exact w772829.w526637 R hν hc ha ha' hle hq hq' hq'' hXY w559208 s hs h

end w920300.v476373
