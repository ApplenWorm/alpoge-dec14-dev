import P.M19799

set_option autoImplicit false
noncomputable section
namespace w399838.w476069
open Matrix w581521
variable {n N l l₀ R t d e k : ℕ} {x y : ℤ}

def Sc (R : ℕ) (L : w148367 n) : Prop := n ≤ R ∧ ∀ i a b, |L.c i a b| ≤ R
def w534253 (R k : ℕ) : ℕ := R ^ R ^ k
def w654880 (t d : ℕ) (x : ℤ) : Prop := x.natAbs ≤ t ^ d
theorem w654880.mul (a : w654880 t d x) (b : w654880 t e y) : w654880 t (d + e) (x * y) := by rw [w654880, Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul a b
theorem w654880.le (a : w654880 t d x) (h : 99 ≤ t) (b : d ≤ e := by omega) : w654880 t e x := a.trans (Nat.pow_le_pow_right (by omega) b)
theorem w654880.v121055 (a : w654880 t d x) (h : 99 ≤ t) (b : w654880 t d y) : w654880 t (d + 1) (x - y) :=
  (Int.natAbs_sub_le _ _).trans ((add_le_add a b).trans (by rw [pow_succ]; nlinarith [Nat.zero_le (t ^ d)]))
theorem w639744 : w654880 t d 0 := Nat.zero_le _
theorem w590270 (h : 99 ≤ t) : w654880 t d 1 := Nat.one_le_pow _ _ (by omega)
theorem w137100 {ι : Type} [Fintype ι] {f : ι → ℤ} (c : Fintype.card ι ≤ t) (a : ∀ i, w654880 t d (f i)) : w654880 t (d + 1) (∑ i, f i) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a i).trans (by
    rw [pow_succ', smul_eq_mul]; exact Nat.mul_le_mul_right _ c))
theorem w662275 {ι : Type} {s : Finset ι} {f : ι → ℤ} (a : ∀ i, w654880 t d (f i)) : w654880 t (d * s.card) (∏ i ∈ s, f i) := by
  rw [w654880, pow_mul, show (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs from map_prod Int.natAbsHom _ _]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => a i
theorem w494552 {A B : w427199 n ℤ} (c : n ≤ t) (a : ∀ i j, w654880 t d (A i j)) (b : ∀ i j, w654880 t e (B i j)) (i j) : w654880 t (d + e + 1) ((A * B) i j) :=
  w137100 (by simpa using c) fun k => (a i k).mul (b k j)
theorem w770866 {A : w427199 n ℤ} (h : 99 ≤ t) (c : n ≤ t) (a : ∀ i j, w654880 t d (A i j)) : w654880 t ((d + 1) * t) A.det := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (t ^ d : ℕ)) fun i j => by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]; exact_mod_cast a i j
  rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  refine (show _ ≤ n.factorial * (t ^ d) ^ n by exact_mod_cast this).trans ?_
  rw [add_mul, one_mul, pow_add, pow_mul, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) c)
    (n.factorial_le_pow.trans ((Nat.pow_le_pow_left c _).trans (Nat.pow_le_pow_right (by omega) c)))
theorem w301140 (h : 99 ≤ R) (a : d ≤ e) : w534253 R d ≤ w534253 R e := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) a)
theorem w765902 (h : 99 ≤ R) : R ≤ w534253 R k := by simpa [w534253] using w301140 h (Nat.zero_le k)
theorem w619003 (h : 99 ≤ R) (a : d ≤ R ^ e) : w534253 R k ^ d ≤ w534253 R (k + e) := by
  rw [w534253, w534253, ← pow_mul, pow_add]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ a)
theorem w227787 (h : 99 ≤ R) : 99 * w534253 R k ≤ w534253 R (k + 1) :=
  (Nat.mul_le_mul_right _ (h.trans (w765902 h))).trans ((sq _).symm.trans_le (w619003 h (by rw [pow_one]; omega)))
theorem w654880.w731930 (a : w654880 R d x) (h : 99 ≤ R) (b : d ≤ R ^ k) : x.natAbs ≤ w534253 R k := a.le h b
theorem Sc.c {L : w148367 n} (s : Sc R L) (i a b) : w654880 R 1 (L.c i a b) := by
  have := s.2 i a b; rw [Int.abs_eq_natAbs] at this; rw [w654880, pow_one]; exact_mod_cast this
theorem Sc.w825663 {L : w148367 n} (s : Sc R L) (i j) : w654880 R 4 (w825663 L ℤ i j) := w137100 (by simpa using s.1) fun a => w494552 s.1 (s.c i) (s.c j) a a
theorem Sc.w059037 {L : w148367 n} (s : Sc R L) (h : 99 ≤ R) (i j a b) : w654880 R 4 ((L.c i * L.c j - L.c j * L.c i) a b) :=
  (w494552 s.1 (s.c i) (s.c j) a b).v121055 h (w494552 s.1 (s.c j) (s.c i) a b)

theorem w337172 (B : ℕ) : ∀ (l : ℕ) (v : Fin l → ℤ), (∀ k, (v k).natAbs < B) → v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 → v = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | l + 1, v, a, e => by
    have e' : v 0 + B * Fin.tail v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 := by
      simpa [dotProduct, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', Fin.tail, mul_left_comm] using e
    have z : v 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, (eq_neg_of_add_eq_zero_left e').trans (mul_neg _ _).symm⟩ (by simpa using a 0)
    rw [z, zero_add] at e'
    have := w337172 B l _ (fun k => a k.succ) ((mul_eq_zero.1 e').resolve_left (by have := a 0; omega))
    exact funext (Fin.cases z (congrFun this))
theorem w941395 (h : 99 ≤ t) (c : l ≤ t) (d : ℕ) : ∃ μ : Fin l → ℤ, ∀ v, (∀ k, w654880 t d (v k)) → (v ⬝ᵥ μ = 0 → v = 0) ∧ w654880 t (d + (d + 1) * t + 1) (v ⬝ᵥ μ) :=
  ⟨_, fun v a => ⟨w337172 (t ^ (d + 1)) l v fun k => (a k).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)), w137100 (by simpa using c) fun k =>
    (a k).mul (by rw [w654880, Int.natAbs_pow, Int.natAbs_natCast, pow_mul]; exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))⟩⟩

end w399838.w476069
