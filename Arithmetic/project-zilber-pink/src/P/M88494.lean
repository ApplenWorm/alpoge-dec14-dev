import P.M72988
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w023594
open Matrix Finset

section
variable {F n : Type} [CommRing F] [Fintype n] [DecidableEq n] {d : ℕ} {G c u : Matrix n n F}
def w589363 (c : Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F := of fun k l => ((-c) ^ k.1 * c ^ l.1).trace
def v129527 (c : Matrix n n F) (k : ℕ) : Matrix n n F := if Odd k then c ^ k else 0
theorem w722556 (a : w325014 G c (-c)) (k : ℕ) : w325014 G (v129527 c k) (-v129527 c k) := by
  unfold v129527
  split_ifs with h
  exacts [h.neg_pow c ▸ a.pow k, by simp [w325014]]
theorem w455491 (e : Commute u c) (k : ℕ) : Commute u (v129527 c k) := by
  unfold v129527
  split_ifs
  exacts [e.pow_right k, Commute.zero_right u]
end
variable {d : ℕ} [NeZero d] {G c u D M M' : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
def w142759 (c : Matrix (Fin d) (Fin d) ℝ) : Prop := ∀ k : Fin d, c ^ k.1 *ᵥ Pi.single 0 1 = Pi.single k 1
def ev (c : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := ∑ k, x k • c ^ k.1
omit [NeZero d] in
theorem w999607 (e : Commute D c) (x : Fin d → ℝ) : Commute D (ev c x) := Commute.sum_right _ _ _ fun k _ => (e.pow_right _).smul_right _
omit [NeZero d] in
theorem w643054 (a : w325014 G c (-c)) (x : Fin d → ℝ) : w325014 G (ev c x) (ev (-c) x) := w325014.v078602 fun k => (a.pow k).smul _
omit [NeZero d] in
theorem w108628 (x y : Fin d → ℝ) : x ⬝ᵥ w589363 c *ᵥ y = (ev (-c) x * ev c y).trace := by
  rw [ev, ev, Finset.sum_mul_sum]
  simp only [trace_sum, smul_mul_smul_comm, trace_smul, dotProduct, mulVec, w589363, of_apply, Finset.mul_sum, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable (y : w142759 c)
include y
theorem w142759.w733208 (x : Fin d → ℝ) : ev c x *ᵥ Pi.single 0 1 = x := by
  rw [ev, sum_mulVec, sum_congr rfl fun k _ => by rw [smul_mulVec, y k]]
  exact (pi_eq_sum_univ' x).symm
theorem w142759.w349996 (e : Commute D c) : D = ev c (D *ᵥ Pi.single 0 1) := Matrix.ext fun i l => by
  have k : ∀ D, Commute D c → D i l = (c ^ l.1 *ᵥ D *ᵥ Pi.single 0 1) i := fun D e => by
    rw [mulVec_mulVec, ← (e.pow_right _).eq, ← mulVec_mulVec, y l]; simp
  rw [k D e, k _ (w999607 (Commute.refl c) _).symm, y.w733208]
variable (h : w544874 G) (a : w325014 G c (-c))
include h a
theorem w142759.w589363 : w544874 (w589363 c) ∧ w325014 (w589363 c) c (-c) := by
  have e : ∀ x, ev c (c *ᵥ x) = c * ev c x := fun x => by
    rw [y.w349996 ((Commute.refl c).mul_left (w999607 (Commute.refl c) x).symm), ← mulVec_mulVec, y.w733208]
  refine ⟨⟨Matrix.ext fun k l => h.w587943 (((a.symm h.1).pow k).mul (a.pow l)), fun x z => not_le.1 fun k => z ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [← y.w733208 x, h.v246913 (w643054 a x) ((w108628 x x).symm.trans_le k), zero_mulVec]
  · rw [w536605 (_ * _), w536605 (_ * -c), ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, neg_mulVec, mulVec_neg,
      dotProduct_neg, w108628, w108628, e, h.w923541 (w643054 a _) ((e _).symm ▸ a.mul (w643054 a _)), mul_neg, neg_mul, trace_neg, mul_assoc]
theorem w142759.v809484 (e : Commute D c) (t : ∀ k : ℕ, (c ^ k * D).trace = 0) : D = 0 :=
  h.v246913 (M' := ev (-c) (D *ᵥ Pi.single 0 1)) (by have := w643054 a (D *ᵥ Pi.single 0 1); rwa [← y.w349996 e] at this) (by
    rw [ev, Finset.sum_mul, trace_sum, sum_eq_zero fun k _ => by
      rw [← neg_one_smul ℝ c, smul_pow, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul, t, smul_zero, smul_zero]])
theorem w142759.v280951 (e : Commute u c) (s : u * u = -1) : w325014 G u (-u) ∧ ∃ x : Fin d → ℝ, u = ∑ k, x k • v129527 c k := by
  obtain ⟨x, rfl⟩ : ∃ x, u = ev c x := ⟨_, y.w349996 e⟩
  have o := h.v280951 (w643054 a x) (w999607 e.neg_right x).symm s
  refine ⟨o ▸ w643054 a x, x, smul_right_injective _ (two_ne_zero' ℝ) ?_⟩
  show (2 : ℝ) • _ = (2 : ℝ) • _
  rw [two_smul, ← sub_neg_eq_add, ← o, ev, ev, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold v129527
  split_ifs with i
  · rw [i.neg_pow]; module
  · rw [(Nat.not_odd_iff_even.1 i).neg_pow]; simp
variable (T1 : 1 ≤ T) (t : -(c * c).trace ≤ T)
include T1 t
omit [NeZero d] y in
theorem v627896 (k : Fin d) : v522024 G (c ^ k.1) (T ^ d) :=
  (((h.v840495 a).2.mono h (by rwa [neg_mul, trace_neg])).pow (by linarith) k).mono h (pow_le_pow_right₀ T1 k.2.le)
omit [NeZero d] y in
theorem w993380 (k : Fin d) : v522024 G (v129527 c k) (T ^ d) := by
  unfold v129527
  split_ifs
  exacts [v627896 h a T1 t k, fun x => by simpa [q] using mul_nonneg (by positivity) (h.o153732 x)]
theorem w142759.w536605 {E s : ℝ} (o : v522024 G M s) (s0 : 0 ≤ s) (l : G 0 0 ≤ E) (i j : Fin d) : |(G * M) i j| ≤ (1 + s) * (T ^ d * E) := by
  have : ∀ k, G k k ≤ T ^ d * E := fun k => by
    have := v627896 h a T1 t k (Pi.single 0 1)
    rw [y k, q, q, ← w023594.w536605, ← w023594.w536605] at this
    exact this.trans (by gcongr)
  nlinarith [h.w536605 o i j, this i, this j]
theorem w142759.w079781 (w074002 : 2 ≤ T) (w277076 : d ≤ T) (e : Commute u c) (s : u * u = -1) : ∃ z : Fin d → ℤ,
    w544874 (-(w023594.w589363 c * (∑ k, (z k : ℝ) • v129527 c k) * u)) ∧ ∀ i j, |(w023594.w589363 c * ∑ k, (z k : ℝ) • v129527 c k) i j| ≤ (T ^ d) ^ 7 := by
  obtain ⟨h, a⟩ := y.w589363 h a
  obtain ⟨o, x, hx⟩ := y.v280951 h a e s
  have l : T ≤ T ^ d := le_self_pow₀ T1 (NeZero.ne d)
  have b := w993380 h a T1 t
  have g := fun {M s} o s0 => y.w536605 (M := M) (s := s) h a T1 t o s0 ((by simp [w023594.w589363] : _ = (d : ℝ)).trans_le (w277076.trans l))
  generalize T ^ d = E at l b g
  generalize w023594.w589363 c = G at *
  have E2 := w074002.trans l
  have f : ∑ k, (⌊E ^ 3 * x k⌋ : ℝ) • v129527 c k = E ^ 3 • u - ∑ k, Int.fract (E ^ 3 * x k) • v129527 c k := by
    rw [hx, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [smul_smul, ← sub_smul, Int.self_sub_fract]
  have w942729 : ∀ (w : Fin d → ℝ) B, (∀ k, |w k| ≤ B) → |∑ k, Int.fract (E ^ 3 * x k) * w k| ≤ E * B := fun w B k =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun i _ => by
      rw [abs_mul, Int.abs_fract]; exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (k i)).trans (by
        simpa using mul_le_mul_of_nonneg_right (w277076.trans l) ((abs_nonneg _).trans (k 0))))
  refine ⟨fun k => ⌊E ^ 3 * x k⌋, ⟨?_, fun v z => ?_⟩, fun i j => ?_⟩
  · have := (w325014.v078602 fun k : Fin d => (w722556 a k).smul (⌊E ^ 3 * x k⌋ : ℝ)).mul o
    rw [transpose_neg, mul_assoc, transpose_mul G, h.1, this, ← (Commute.sum_right _ _ _ fun (k : Fin d) _ => (w455491 e k).smul_right _).eq]
    simp
  · have := w942729 (fun k => v ⬝ᵥ (G * (v129527 c k * u)) *ᵥ v) ((1 + E) * q G v) fun k => by
      rw [← mulVec_mulVec]
      exact (h.v104270 _ _).trans (by linarith [(b k).mul (w544874.v939934 o s) (by linarith) v])
    have p := h.2 v z
    simp only [f, q, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, s, neg_sub, sub_mulVec,
      sum_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_neg, mul_one, neg_mulVec,
      dotProduct_neg, smul_neg] at this p ⊢
    nlinarith [(abs_le.1 this).1, mul_pos p (by nlinarith [mul_pos (by linarith : 0 < E) (by nlinarith : 0 < E * E - (1 + E))] :
      0 < E ^ 3 - E * (1 + E))]
  · have := w942729 (fun k => (G * v129527 c k) i j) _ fun k => g (b k) (by linarith) i j
    have p := g (w544874.v939934 o s) zero_le_one i j
    simp only [f, mul_sub, Finset.mul_sum, mul_smul_comm, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E ^ 3)]
    calc _ ≤ E ^ 3 * ((1 + 1) * (E * E)) + E * ((E * E + E * E) * (E * E)) := by gcongr; exact this.trans (by gcongr <;> nlinarith)
      _ = 2 * 2 * E ^ 5 := by ring
      _ ≤ E * E * E ^ 5 := by gcongr
      _ = _ := by ring
end w581521.w569026.w023594
