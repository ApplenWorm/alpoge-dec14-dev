module

public import P.M22682
public import P.M44968
public import P.M10057
public import P.M22129
public import P.M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Pair

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem w303967 {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (w846005 r s) := by
  have hU : (w846005 r s).IsUpperTriangular := by
    intro i l hli
    simp only [w846005]
    rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hli), Nat.cast_zero, zero_mul]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU]
  simp [w846005]

theorem w954222 {m : ℕ} [NeZero m] (s : ZMod m) {Z : w131897 → Fin (r + 1) → ZMod m} (w512847 : w369767 Z) :
    w369767 fun o => w786356 s (Z o) := by
  have hs : Function.Surjective (w846005 r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 (w303967 r s)
  exact w512847.comp (w904530 (Matrix.mulVecLin (w846005 r s)).toAddMonoidHom hs)


theorem w651216 {m : ℕ} [NeZero m] {E : w131897 → Φ × Fin (r + 1) → ZMod m} (hE : w369767 E) (φ : Φ) :
    w369767 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  let f : (Φ × Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (φ, l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun p => if p.1 = φ then z p.2 else 0, by
    funext l; simp [f]⟩
  exact hE.comp (w904530 f hf)

theorem w436648 {m : ℕ} [NeZero m] {E : w131897 → Φ × Fin (r + 1) → ZMod m} (hE : w369767 E) (φ : Φ) :
    w369767 fun o (l : Fin (r + 1)) => E o (φ, Fin.rev l) := by
  let f : (Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (Fin.rev l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun l => z (Fin.rev l), by funext l; simp [f]⟩
  exact (w651216 hE φ).comp (w904530 f hf)

theorem w798028 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : w228079 r)
    (Z : w131897 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (u : ℤ) :
    (w.core P).v133105 (w497057 (w.sys P h) n b Z (some u)) =
      w.v896483 P n b (fun i o => w786356 (u : ZMod ((P : ℕ) ^ n)) (Z o) i) := by
  simp only [w497057, w085783, Cone.v896483, w178017.v896483, w178017.v439092, h, ↓reduceDIte]
  exact w883580.w544622 (w.core P) _ _

theorem w700186 (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : w228079 r)
    (Z : w131897 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    (w.core P).v133105 (w497057 (w.sys P h) n b Z none) = w.v896483 P n (b ∘ Fin.rev) (fun i o => Z o i) := by
  simp only [w497057, w541456, Cone.v896483, w178017.v896483, w178017.v439092, h, ↓reduceDIte]
  exact w883580.w544622 (w.core P) _ _

theorem w779132 (P : Nat.Primes) (n : ℕ) (v : v617641) (a : Φ → w228079 r)
    (ha : ∀ φ i, w849085 n (a φ i)) {ϱ : ℝ} (w041845 : ∀ φ i m μ, (a φ i m μ : ℝ) ≤ ϱ)
    (E E' : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : w369767 E) (w745764 : w369767 E') {t : ℝ} (w846707 : 0 ≤ t)
    (w038255 : (r + 1) * t ≤ 1) (ht : ∀ α, v780494 (fun o => E o α ≠ E' o α) ≤ t) :
    dist ((w.core P).v133105 (w334957 (w := w) P n a E v)) ((w.core P).v133105 (w334957 (w := w) P n a E' v)) ≤
      Fintype.card Φ * (4 * ϱ * (r + 1) * w001460 ((r + 1) * t) (n * Real.log P)) := by
  have hκ : ∀ s h, 0 ≤ w001460 s h := fun _ _ => Real.sqrt_nonneg _
  have w549881 : ∀ φ : Φ, 0 ≤ 4 * ϱ * (r + 1) * w001460 ((r + 1) * t) (n * Real.log P) := fun φ => by
    have : (0 : ℝ) ≤ ϱ := le_trans (by positivity) (w041845 φ 0 0 0)
    have := hκ ((r + 1) * t) (n * Real.log P)
    positivity
  rw [show (Fintype.card Φ : ℝ) * (4 * ϱ * (r + 1) * w001460 ((r + 1) * t) (n * Real.log P)) =
      ∑ _φ : Φ, 4 * ϱ * (r + 1) * w001460 ((r + 1) * t) (n * Real.log P) by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
  by_cases h : 7 ≤ (P : ℕ)
  swap
  · simp only [w334957, h, ↓reduceDIte, dist_self]
    exact Finset.sum_nonneg fun φ _ => w549881 φ
  simp only [w334957, h, ↓reduceDIte, w883580.w544622 (w.core P)]
  refine (w121177 _ _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
  have hpr : ∀ l : Fin (r + 1), v780494 (fun o => E o (φ, l) ≠ E' o (φ, l)) ≤ t := fun l => ht (φ, l)
  have w264725 : ∀ (G : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (i : Fin (r + 1)),
      v780494 (fun o => G (fun l => E o (φ, l)) i ≠ G (fun l => E' o (φ, l)) i) ≤ (r + 1) * t := by
    intro G i
    refine le_trans (v724198.w344807 (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E o (φ, l) ≠ E' o (φ, l)) fun o ho => ?_) ((w370327 _ _).trans ?_)
    · by_contra w713276
      exact ho (congrArg (fun z => G z i) (funext fun l => by
        by_contra hl
        exact w713276 ⟨l, Finset.mem_univ l, hl⟩))
    · calc ∑ l ∈ (Finset.univ : Finset (Fin (r + 1))), v780494 (fun o => E o (φ, l) ≠ E' o (φ, l))
          ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (r + 1))), t := Finset.sum_le_sum fun l _ => hpr l
        _ = (r + 1) * t := by simp
  have w842969 : 0 ≤ (r + 1) * t := by positivity
  cases v with
  | none =>
    rw [w700186 P h, w700186 P h]
    have := w.w016761 P (a := a φ ∘ Fin.rev) (fun i => ha φ _) (ϱ := ϱ) (fun i m μ => w041845 φ _ m μ)
      (E := fun i o => E o (φ, i)) (E' := fun i o => E' o (φ, i)) (w651216 hE φ) (w651216 w745764 φ) w842969 w038255
      (fun i => w264725 (fun z => z) i)
    simpa using this
  | some u =>
    rw [w798028 P h, w798028 P h]
    have := w.w016761 P (a := a φ) (fun i => ha φ i) (ϱ := ϱ) (fun i m μ => w041845 φ i m μ)
      (E := fun i o => w786356 (u : ZMod ((P : ℕ) ^ n)) (fun l => E o (φ, l)) i)
      (E' := fun i o => w786356 (u : ZMod ((P : ℕ) ^ n)) (fun l => E' o (φ, l)) i)
      (w954222 _ (w651216 hE φ)) (w954222 _ (w651216 w745764 φ)) w842969 w038255
      (fun i => w264725 (fun z => w786356 (u : ZMod ((P : ℕ) ^ n)) z) i)
    simpa using this


theorem w262326 {T x c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) (hc : c ≤ 10 ^ 5) :
    c ≤ T ^ x := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le w857782 hx
  linarith

theorem w480019 {T u v c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (huv : 1 / 1000 ≤ v - u) (hc : c ≤ 10 ^ 5) :
    c * T ^ u ≤ T ^ v := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := w262326 hT huv hc
  have h2 : T ^ v = T ^ (v - u) * T ^ u := by rw [← Real.rpow_add w404670]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg w404670.le _)

theorem w759504 {T a τ e s W : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (hs : s ≤ 2 * a * (a * (τ / T)))
    (hW : W ≤ a * T ^ (-10 : ℝ)) : s + W ≤ 3 * (T ^ 4)⁻¹ := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h4 : (T ^ 4)⁻¹ = T ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg w404670.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4]
  have hτ' : τ ≤ T ^ (-(84 : ℝ)) := by
    have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
      rw [div_le_iff₀ w404670, ← Real.rpow_add_one w404670.ne']
      convert he using 2
      norm_num
    have h2 := pow_le_pow_left₀ (div_nonneg he0.le w404670.le) h1 4
    rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul w404670.le,
      show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
    linarith
  have hs' : s ≤ 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by
    have e1 : 2 * a * (a * (τ / T)) = 2 * (a * a) * τ / T := by ring
    rw [e1] at hs
    have e2 : a * a = T ^ (2 / 1000 : ℝ) := by rw [ha, ← Real.rpow_add w404670]; norm_num
    rw [e2] at hs
    have w694113 : T ^ (2 / 1000 + (-(84 : ℝ)) - 1) = T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      rw [Real.rpow_sub w404670, Real.rpow_add w404670, Real.rpow_one]
    have : 2 * T ^ (2 / 1000 : ℝ) * τ / T ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      gcongr
    calc s ≤ 2 * T ^ (2 / 1000 : ℝ) * τ / T := hs
      _ ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := this
      _ = 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by rw [w694113]; ring
  have hW' : W ≤ T ^ (1 / 1000 + (-(10 : ℝ))) := by
    rw [Real.rpow_add w404670, ← ha]; exact hW
  have w747348 := w480019 (c := 2) hT (u := 2 / 1000 + (-(84 : ℝ)) - 1) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have w583709 := w480019 (c := 1) hT (u := 1 / 1000 + (-(10 : ℝ))) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have := Real.rpow_nonneg w404670.le (-(4 : ℝ))
  linarith

theorem w266981 {T τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ T ^ (-(84 : ℝ)) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
    rw [div_le_iff₀ w404670, ← Real.rpow_add_one w404670.ne']
    convert he using 2
    norm_num
  have h2 := pow_le_pow_left₀ (div_nonneg he0.le w404670.le) h1 4
  rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul w404670.le,
    show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
  linarith

theorem w331029 {T a τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (w551961 : 0 < τ) :
    2 * a * (2 * a * (τ / T)) ≤ T ^ (-(84 : ℝ)) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := w266981 hT he he0 hτ
  have e1 : 2 * a * (2 * a * (τ / T)) = (4 * T ^ (2 / 1000 - 1 : ℝ)) * τ := by
    rw [ha, Real.rpow_sub w404670, Real.rpow_one, show (2 / 1000 : ℝ) = 1 / 1000 + 1 / 1000 by norm_num,
      Real.rpow_add w404670]
    field_simp
    ring
  have b := w480019 (c := 4) hT (u := 2 / 1000 - 1) (v := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at b
  rw [e1]
  calc 4 * T ^ (2 / 1000 - 1 : ℝ) * τ ≤ 1 * T ^ (-(84 : ℝ)) := mul_le_mul b h1 w551961.le (by norm_num)
    _ = T ^ (-(84 : ℝ)) := one_mul _

theorem w491507 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hd m μ) bot_le
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem w062389 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have w574061 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [w574061]
  have w747348 := w480019 (c := 8) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

theorem w334682 {T a t h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ)) (w846707 : 0 ≤ t)
    (ht : t ≤ T ^ (-(84 : ℝ))) (w767044 : 0 ≤ h) (hh : h ≤ a) : w001460 t h ≤ 2 * T ^ (-(21 : ℝ)) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  unfold w001460
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * T ^ (-(21 : ℝ))) ^ 2 = 4 * T ^ (-(42 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul w404670.le]
    norm_num
  rw [hsq]
  have h1 : t ^ ((3 : ℝ) / 4) ≤ T ^ (-(63 : ℝ)) := by
    have := Real.rpow_le_rpow w846707 ht (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul w404670.le] at this
    norm_num at this ⊢
    exact this
  have h2 : t * h ≤ T ^ (-(84 : ℝ)) * a := mul_le_mul ht hh w767044 (Real.rpow_nonneg w404670.le _)
  have h3 : T ^ (-(84 : ℝ)) * a = T ^ (-(84 : ℝ) + 1 / 1000) := by rw [ha, ← Real.rpow_add w404670]
  have w747348 := w480019 (c := 3) hT (u := -(63 : ℝ)) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  have w583709 := w480019 (c := 1) hT (u := -(84 : ℝ) + 1 / 1000) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  rw [h3] at h2
  have := Real.rpow_nonneg w404670.le (-(42 : ℝ))
  linarith

theorem w814262 {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w574061 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [w574061]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add w404670, Real.rpow_sub w404670, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le, mul_assoc, ← Real.rpow_add w404670]
    norm_num
  have w747348 := w480019 (c := 12) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have w583709 := w480019 (c := 36) hT (u := 2 / 1000 - 1) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have w462446 := w480019 (c := 192) hT (u := 3 / 1000 - 21) (v := -(1 / 243)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

end w920300.Pair
