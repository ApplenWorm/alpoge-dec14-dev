module

public import P.M10330
public import P.M51302
public import P.M42384

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

def w268669 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

def w471505 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (w637941 P) :=
  fun v => ((c v : w637941 P) : OnePoint (w637941 P))

theorem w639825 (u : ℤ) : w837720 ℚ (w268669 u) = w320320 u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w268669, w320320, w837720, Matrix.map_apply]

theorem w998007 (u : ℤ) : (w268669 u).det = 1 := by
  simp [w268669, Matrix.det_fin_two]

theorem w440142 (P : Nat.Primes) (u : ℤ) :
    w377981 (w268669 u) (w904492.v749107 (((u : w637941 P) : OnePoint (w637941 P)))) = 0 := by
  simp [w377981, w268669, w904492.v749107]

theorem w306298 (u : ℤ) : v232916 (w268669 u) ≤ 1 + u.natAbs := by
  unfold v232916
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [w268669]

theorem w109283 {u : ℤ} {T : ℝ} (h : Real.log (1 + |(u : ℝ)|) ≤ T ^ 2) :
    1 + u.natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
  apply Nat.le_floor
  have hpos : (0 : ℝ) < 1 + |(u : ℝ)| := by positivity
  have := (Real.log_le_iff_le_exp hpos).mp h
  push_cast
  rw [Nat.cast_natAbs]
  simpa using this

theorem w456617 (T : ℝ) : Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ T ^ 2 := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
    have : 1 ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    exact_mod_cast this
  calc Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ Real.log (Real.exp (T ^ 2)) :=
        Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)
    _ = T ^ 2 := Real.log_exp _

def w985552 {A : v746865} {k : ℕ} (c : Fin k → ℤ) (D : w904492.v999155 A.M k) (hg : ∀ v, D.g v = w320320 (c v))
    (hfin : ∀ v, A.w152852 (D.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H) : v746865.w494126 A k where
  tov999155 := D
  w858857 v := w268669 (c v)
  cast v := by rw [hg v, w639825]
  one v := w998007 _
  fin := hfin
  H := H
  bound v := (w306298 _).trans (hH v)

def w973266 {A : v746865} {k : ℕ} (c : Fin k → ℤ) (g' : Matrix (Fin 2) (Fin 2) ℤ) (D' : w904492.v999155 A.M (k + 1))
    (hg : ∀ v : Fin k, D'.g v.castSucc = w320320 (c v)) (hgl : D'.g (Fin.last k) = w837720 ℚ g')
    (hg' : g'.det = 1) (hfin : ∀ v, A.w152852 (D'.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H)
    (w837062 : v232916 g' ≤ H) : v746865.w494126 A (k + 1) where
  tov999155 := D'
  w858857 := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => w268669 (c v)) g'
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hgl]
    · simp [hg v, w639825]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hg']
    · simp [w998007]
  fin := hfin
  H := H
  bound v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using w837062
    · simpa using (w306298 _).trans (hH v)

theorem w426310 {A : v746865} {d : v622112 A} {k : ℕ} (E : v746865.w494126 A k) {Y : ℝ} (hY : 100 ≤ Y)
    (w181890 : (E.w492462 : ℝ) ≤ Y) (hD0 : 0 ≤ ∑ v, d.D (E.z v)) (hD : ∑ v, d.D (E.z v) ≤ Y)
    (w119855 : 1 ≤ E.H) (hH : Real.log E.H ≤ Y ^ 2) : 8 * w250505 d E ≤ Y ^ 80 := by
  unfold w250505
  have w597482 : 0 ≤ Y := by linarith
  have w835017 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have w462571 : 96016 * Y ^ 5 ≤ Y ^ 80 := by
    have w970321 : (96016 : ℝ) ≤ Y ^ 75 := by
      have : (100 : ℝ) ^ 75 ≤ Y ^ 75 := pow_le_pow_left₀ (by norm_num) hY 75
      have h2 : (96016 : ℝ) ≤ 100 ^ 75 := by norm_num
      linarith
    have : Y ^ 80 = Y ^ 5 * Y ^ 75 := by ring
    rw [this]
    nlinarith [pow_nonneg w597482 5]
  rcases Nat.eq_zero_or_pos E.w492462 with h0 | hpos
  · rw [h0]
    simp
    linarith [pow_nonneg w597482 80]
  · have w221479 : (1 : ℝ) ≤ E.w492462 := by exact_mod_cast hpos
    have w813697 : (1 : ℝ) ≤ E.H := by exact_mod_cast w119855
    have hL : Real.log (2 * E.H * E.w492462)  ≤ 3 * Y ^ 2 := by
      have e : (2 : ℝ) * E.H * E.w492462 =    (2 * E.w492462) * E.H := by ring
      rw [e, Real.log_mul (by positivity)     (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos   (show (0 : ℝ) < 2 * E.w492462 by positivity)
      nlinarith
    have w262360 : 0 ≤ Real.log (2 * E.H *    E.w492462) :=
      Real.log_nonneg (by nlinarith)
    have step : 2 * (E.w492462 : ℝ) * (∑ v,   d.D (E.z v) + 2000 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462)) ≤
        2 * Y * (Y + 2000 * Y ^ 2 * (3        * Y ^ 2)) := by
      have a1 : (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤ Y ^ 2 * (3 * Y ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ w835017  w181890 2) hL w262360 (by positivity)
      have a2 : 0 ≤ ∑ v, d.D (E.z v) + 2000 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) := by positivity
      have a3 : ∑ v, d.D (E.z v) + 2000 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤
          Y + 2000 * Y ^ 2 * (3 * Y ^ 2) := by nlinarith
      have := mul_le_mul w181890 a3 a2 w597482
      nlinarith
    have w722820 : Y ≤ Y ^ 4 := by
      have : 1 ≤ Y ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith [pow_nonneg w597482 4, pow_nonneg w597482 5]

open Classical in
theorem w022076 (w : w178017) {ω : v052466} {n : ℕ} {T ε e₁ R B τ : ℝ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0) (V : σ → w131897 → ℤ) (i j : σ) {k : ℕ} (c : Fin k → ℤ)
    (D : w904492.v999155 w.A.M k) (hT : 1 ≤ T) (hk : 1 ≤ k) (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hg : ∀ v, D.g v = w320320 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.w152852 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w058702 : ∀ P ∈ ω.S, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (g' : Matrix (Fin 2) (Fin 2) ℤ) (w345067 : g'.det = 1) (w197388 : (v232916 g' : ℝ) ≤ Real.exp (T ^ 2))
    (s' : ∀ P : Nat.Primes, OnePoint (w637941 P)) (hs' : ∀ P, w377981 g' (w904492.v749107 (s' P)) = 0)
    (w968356 : ω.w953472 ε fun P => Function.Injective (Fin.snoc (α := fun _ => OnePoint (w637941 P)) (w471505 P c) (s' P)))
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    (D' : w904492.v999155 w.A.M (k + 1)) (w003901 : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (w201816 : ∀ v : Fin k, D'.z v.castSucc = D.z v) (w542852 : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    (hgl : D'.g (Fin.last k) = w837720 ℚ g') (w428503 : (D'.R (Fin.last k) : ℝ) ≤ R)
    (hfl : w.A.w152852 (D'.z (Fin.last k))) (w785565 : w.d.D (D'.z (Fin.last k)) ≤ B + R) :
    ∃ P ∈ ω.S, Function.Injective (Fin.snoc (α := fun _ => OnePoint (w637941 P)) (w471505 P c) (s' P)) ∧
      (∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V) ∧
      (∀ v, ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
        dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) ∧
      (∀ z : OnePoint (w637941 P) → (w.A.res P).M.F, (∀ v, z (w471505 P c v) = w.A.w420401 P (D.z v)) →
        ∀ s, w225675 (D.v565840.v892529 (0, 1)) ^ 2 ≤ w225675 (w926984 (P : ℕ) (Finset.univ.image (w471505 P c)) z s) ^ 2) ∧
      (∀ z : OnePoint (w637941 P) → (w.A.res P).M.F,
        (∀ v, z (Fin.snoc (α := fun _ => OnePoint (w637941 P)) (w471505 P c) (s' P) v) = w.A.w420401 P (D'.z v)) → ∀ s,
        w225675 (w926984 (P : ℕ) (Finset.univ.image (Fin.snoc (α := fun _ => OnePoint (w637941 P)) (w471505 P c) (s' P))) z s) ^ 2
          ≤ w225675 (D'.v565840.v892529 (0, 1)) ^ 2 + 1) := by
  classical
  have hB : 0 ≤ B := (w.d.w285291 (hfin ⟨0, hk⟩)).trans (hD ⟨0, hk⟩)
  have w221876 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk⟩)
  have hε0 : 0 ≤ ε := by
    have h := w968356
    unfold v052466.w953472 at h
    exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
  have hH : ∀ v, 1 + (c v).natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := fun v => w109283 (w463900 v)
  have w837062 : v232916 g' ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor w197388
  have w056451 : ∀ v : Fin k, D'.g v.castSucc = w320320 (c v) := fun v => (w003901 v).trans (hg v)
  have w539228 : ∀ v, w.A.w152852 (D'.z v) := fun v => by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · exact hfl
    · rw [w201816 v]; exact hfin v
  let E := w985552 c D hg hfin _ hH
  let E' := w973266 c g' D' w056451 hgl w345067 w539228 _ hH w837062
  obtain ⟨w974735, -⟩ := w232938 w.w727006 ω E
  obtain ⟨-, w127870⟩ := w232938 w.w727006 ω E'
  obtain ⟨Y, w850221⟩ : ∃ Y : ℝ, Y = (k + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← w850221] at hΛ
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w404670 : (0 : ℝ) ≤ T := by linarith
  have w053627 : (1 : ℝ) ≤ k + 2 := by linarith
  have hY : 100 ≤ Y := by
    rw [w850221]
    calc (100 : ℝ) = 1 * 100 := by ring
      _ ≤ (k + 2) * (R + B + T + 100) := mul_le_mul w053627 (by linarith) (by norm_num) (by linarith)
  have hTY : T ≤ Y := by
    rw [w850221]
    calc T ≤ R + B + T + 100 := by linarith
      _ ≤ (k + 2) * (R + B + T + 100) := le_mul_of_one_le_left (by linarith) w053627
  have w531659 : 2 * w250505 w.d E' / ω.Λ ≤ 1 / 4 := by
    have w181890 : (E'.w492462 : ℝ) ≤ Y := by
      show ((∑ v, D'.R v : ℕ) : ℝ) ≤ Y
      push_cast
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ k * R := by
        calc ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ ∑ _v : Fin k, R :=
              Finset.sum_le_sum fun v _ => by rw [w542852 v]; exact hR v
          _ = k * R := by simp
      linarith [mul_nonneg w532320 hB, mul_nonneg w532320 w404670]
    have hDs : ∑ v, w.d.D (E'.z v) ≤ Y := by
      show ∑ v, w.d.D (D'.z v) ≤ Y
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ k * B := by
        calc ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ ∑ _v : Fin k, B :=
              Finset.sum_le_sum fun v _ => by rw [w201816 v]; exact hD v
          _ = k * B := by simp
      linarith [mul_nonneg w532320 w221876, mul_nonneg w532320 w404670]
    have hD0 : 0 ≤ ∑ v, w.d.D (E'.z v) := Finset.sum_nonneg fun v _ => w.d.w285291 (w539228 v)
    have w119855 : 1 ≤ E'.H := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    have w119380 : Real.log E'.H ≤ Y ^ 2 := (w456617 T).trans (pow_le_pow_left₀ w404670 hTY 2)
    have w376869 := w426310 E' hY w181890 hD0 hDs w119855 w119380
    have w437587 := ω.w077387
    rw [div_le_iff₀ w437587]
    linarith
  clear hΛ
  have w264725 := ((w968356.v873474 ω (ω.w600634 Finset.univ (fun _ => ε) _ fun v _ => w833458 v)).v873474 ω w127870).v873474 ω
    (ω.w064037 w058702)
  have hsum : ε + ∑ _v : Fin k, ε + 2 * w250505 w.d E' / ω.Λ + 0 < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  obtain ⟨P, hP, ⟨⟨hinj, w580464⟩, w765106⟩, w671181⟩ := w264725.exists ω hsum
  have hnd : Function.Injective (w471505 P c) := by
    intro a a' h
    have := @hinj a.castSucc a'.castSucc (by simpa using h)
    exact Fin.castSucc_injective _ this
  have w254759 : ((0, 1) : ℚ × ℚ) ≠ 0 := by simp
  refine ⟨P, hP, hinj, w671181, fun v E hE => w580464 v (Finset.mem_univ v) E hE, ?_, ?_⟩
  · intro z hz s
    exact w974735 P (w471505 P c) hnd (fun v => w440142 P (c v)) z hz s (0, 1) w254759
  · intro z hz s
    refine w765106 _ hinj (fun v => ?_) z hz s (0, 1) w254759
    refine Fin.lastCases ?_ (fun v => ?_) v
    · show w377981 (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => w268669 (c v)) g' (Fin.last k)) _ = 0
      simpa using hs' P
    · show w377981 (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => w268669 (c v)) g' v.castSucc) _ = 0
      simpa [w471505] using w440142 P (c v)

end w883580
