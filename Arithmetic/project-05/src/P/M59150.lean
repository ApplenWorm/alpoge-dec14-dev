module

public import P.M22454

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w042289
open v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} {q : ℕ}

abbrev v725453 (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem w942709 {r : ℕ} (hr : r < q) {e j : ℕ} : j < v725453 q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem w969921 {r : ℕ} (hr : r < q) (e : ℕ) : v725453 q r (e + q) = v725453 q r e + 1 := by
  rw [v725453, v725453, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem w595774 {r : ℕ} (hr : r < q) (m : ℕ) : v725453 q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (w942709 hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

def v498322 (e : ℕ) (r : Fin q) (j : Fin (v725453 q r e)) : Fin e := ⟨q * j + r, (w942709 r.2).1 j.2⟩

theorem w446253 (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (v725453 q r e) => v498322 e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h : q * j + r = q * j' + r' := congrArg Fin.val h
    obtain rfl : r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (w942709 (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩

theorem w186403 (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, v725453 q r e = e := by
  simpa using Fintype.card_of_bijective (w446253 hq e)

theorem w875621 (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → v725453 q r e = e / q ∧ v725453 q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → v725453 q r (e + 1) = v725453 q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (w942709 (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [w942709 r.2, w942709 r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

theorem w020657 (a : w889322 M) (e : ℕ) : a.pull q e = w498900 (v498322 e) fun r : Fin q => a (v725453 q r e) := by
  refine iInf_congr fun r => congrArg (v663963 · _) ?_
  ext j i
  simp [v918387, w996693, v498322, Fin.ext_iff]

theorem w872393 (hq : 0 < q) (a : w889322 M) (e : ℕ) : w553964 (a.pull q e) = ∑ r : Fin q, w553964 (a (v725453 q r e)) := by
  rw [w020657, w664505 (w446253 hq e)]

theorem w279342 (hq : 0 < q) {a a' : w889322 M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (v725453 q r e)).map (t.submatrix (v498322 e' r') (v498322 e r)) ≤ a' (v725453 q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [w020657, w020657]
  exact w412472 _ fun r' => w847935 (w446253 hq e) (h r')

theorem w700926 {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu w573381 => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, w573381]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m + 1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q * j + r - q * m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
      rw [mul_add] at this
      rw [ite_eq_right (by omega)]
      simp [h.ne']

theorem w605939 {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q) (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (w270753 f n).submatrix (v498322 n r) id = P.coeff r • w270753 u (v725453 q r n) := by
  ext i j
  exact (congrArg (coeff · _) (h j)).trans (w700926 hP (u j) i r.2)

theorem w317516 (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (w165934 (X ^ k : K[X]) e e').submatrix (v498322 e' r') (v498322 e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • w165934 (X ^ ((k + r) / q)) (v725453 q r e) (v725453 q r' e') := by
  refine w605939 (f := fun j => X ^ k * X ^ (v498322 e r j : ℕ)) (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [v498322, _root_.map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k + r) q
  rw [mul_add]
  omega

theorem w665057 (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (w165934 (expand K q u) e e').submatrix (v498322 e' r') (v498322 e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • w165934 u (v725453 q r e) (v725453 q r' e') := by
  refine w605939 (f := fun j => expand K q u * X ^ (v498322 e r j : ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [v498322, map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]
  ring

variable {a : w889322 M}

theorem w167751 (hq : 0 < q) (h : a.v813164) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (w165934 (X ^ k) e e') ≤ a.pull q e' := by
  refine w279342 hq fun r' r => ?_
  rw [w317516 hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine w487153 h fun j hj => (w942709 r'.2).2 ?_
    have := Nat.div_add_mod (k + r) q
    rw [w942709 r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, w679744]
    exact bot_le

theorem w688483 (hq : 0 < q) (h : a.v813164) : (a.pull q).v813164 := fun α β e => by
  have : w271316 α β e = α • w165934 (X ^ 1) e (e + 1) + β • w165934 (X ^ 0) e (e + 1) := by
    ext i j
    simp [w132857, w165934, add_mul, mul_assoc]
  rw [this]
  exact (v047842 _ _ _).trans (sup_le
    ((w605169 _ _ _).trans (w167751 hq h (by omega)))
    ((w605169 _ _ _).trans (w167751 hq h (by omega))))

theorem w831999 (hq : 0 < q) {u : K[X]} (h : w046221 a u 1) (e : ℕ) :
    (a.pull q (e + q)).v663963 (w165934 (expand K q u) e (e + q)) ≤ a.pull q e := by
  intro x hx
  rw [w020657] at hx ⊢
  refine (w410740 _).2 fun r => ?_
  rw [← h.comap_eq _ _ (w969921 r.2 e)]
  have hr : v089970 M.W ((w165934 (expand K q u) e (e + q)).submatrix (v498322 _ r) id) x ∈ (a _).1 :=
    (w410740 _).1 (v205885.1 hx) r
  rw [w242348 (w446253 hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [w665057] using hr
  · simp [w665057, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]

theorem w768673 (Λ : w143928 K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.w514851, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.w514851, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]

theorem w909904 (Λ : w143928 K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem w549745 (Λ : w143928 K) (h : a.v795985) : (a.pull Λ.q).v795985 := fun α β e h₀ => by
  have hmul := w688483 Λ.q_pos (w618261 h)
  refine le_antisymm ?_ (w122697.1 (hmul α β e))
  refine le_trans ?_ (w831999 Λ.q_pos (w046221.v957874 h (w909904 Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := w949625 α β
  rw [← w768673, ← pow_sub_one_mul hq.ne', ← w250377 _ (e' := e + 1) (by omega), ← v915491, w132857]
  refine v698166 _ (w122697.1 (w487153 hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q - 1) hl)
  omega

end w042289
end w904492
end w357961
