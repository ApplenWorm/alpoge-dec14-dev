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

private theorem w148765 {j j' r r' : ℕ} (hr : r < q) (hr' : r' < q) :
    q * j + r = q * j' + r' ↔ j = j' ∧ r = r' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hq : 0 < q := by omega
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div hq, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr', add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem w942709 {r : ℕ} (hr : r < q) {e j : ℕ} : j < v725453 q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, v725453, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul, mul_comm j]
  generalize q * j = m
  omega

theorem w969921 {r : ℕ} (hr : r < q) (e : ℕ) : v725453 q r (e + q) = v725453 q r e + 1 := by
  rw [v725453, v725453, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem w595774 {r : ℕ} (hr : r < q) (m : ℕ) : v725453 q r (q * m) = m := by
  rw [v725453, show q * m + q - 1 - r =
      (q - 1 - r) + q * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]

def v498322 (e : ℕ) (r : Fin q) (j : Fin (v725453 q r e)) : Fin e := ⟨q * j + r, (w942709 r.2).1 j.2⟩

theorem w446253 (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (v725453 q r e) => v498322 e p.1 p.2 := by
  refine ⟨fun ⟨r, j⟩ ⟨r', j'⟩ h => ?_, fun i => ?_⟩
  · obtain ⟨hj, hr⟩ := (w148765 r.2 r'.2).1 (congrArg Fin.val h)
    obtain rfl : r = r' := Fin.ext hr
    obtain rfl : j = j' := Fin.ext hj
    rfl
  · have hi : q * (i / q) + i % q < e := by rw [Nat.div_add_mod]; exact i.2
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (w942709 (Nat.mod_lt _ hq)).2 hi⟩⟩,
        Fin.ext (Nat.div_add_mod _ _)⟩

theorem w186403 (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, v725453 q r e = e := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ (w446253 hq e))

private theorem w765717 {r n : ℕ} (hr : r < q) (e : ℕ) (h : ∀ j, j < n ↔ q * j + r < e) : v725453
    q r e = n :=
  le_antisymm (not_lt.1 fun hc => lt_irrefl n ((h n).2 ((w942709 hr).1 hc)))
    (not_lt.1 fun hc => lt_irrefl _ ((w942709 hr).2 ((h _).1 hc)))

theorem w875621 (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → v725453 q r e = e / q ∧ v725453 q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → v725453 q r (e + 1) = v725453 q r e) := by
  have hd := Nat.div_add_mod e q
  have hm := Nat.mod_lt e hq
  refine ⟨fun h => ?_, fun h => w765717 r.2 _ fun j => ?_⟩
  · subst h
    refine ⟨w765717 hm e fun j => ?_, w765717 hm (e + 1) fun j => ?_⟩ <;>
      constructor <;> intro hj <;> nlinarith
  · rw [w942709 r.2]
    refine ⟨fun hj => by omega, fun hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hj
    · have hr : (r : ℕ) = e % q := by rw [← hj, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      exact absurd (Fin.ext hr) h

theorem w020657 (a : w889322 M) (e : ℕ) : a.pull q e = w498900 (v498322 e) fun r : Fin q =>
    a (v725453 q r e) := by
  unfold w889322.pull w498900
  congr 1
  funext r
  congr 1
  ext j i
  simp only [v918387, w996693, v498322]
  by_cases h : (i : ℕ) = q * j + r <;> simp [h, Fin.ext_iff]

theorem w872393 (hq : 0 < q) (a : w889322 M) (e : ℕ) : w553964 (a.pull q e) = ∑ r : Fin q,
    w553964 (a (v725453 q r e)) := by
  rw [w020657, w664505 (w446253 hq e)]

theorem w279342 (hq : 0 < q) {a a' : w889322 M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (v725453 q r e)).map (t.submatrix (v498322 e' r') (v498322 e r)) ≤
        a' (v725453 q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [w020657, w020657]
  exact w412472 _ fun r' => w847935 (w446253 hq e) fun r => h r' r

theorem w700926 {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  have hq : 0 < q := by omega
  rw [coeff_mul, Finset.sum_eq_single (r, q * j)]
  · rw [mul_comm q j, coeff_expand_mul hq]
  · rintro ⟨b, c⟩ hbc w713276
    replace hbc : b + c = q * j + r := by simpa using hbc
    by_cases hb : b < q
    · rw [coeff_expand hq]
      split_ifs with hd
      · obtain ⟨d, rfl⟩ := hd
        obtain ⟨h1, h2⟩ := (w148765 (j := d) (j' := j) hb hr).1 (by omega)
        exact absurd (by rw [h1, h2]) w713276
      · exact mul_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro h
    simp [add_comm] at h

theorem w605939 {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q)
    (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (w270753 f n).submatrix (v498322 n r) id = P.coeff r • w270753 u (v725453 q r n) := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, w270753, v498322, id, h]
  exact w700926 hP _ _ r.2

theorem w317516 (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (w165934 (X ^ k : K[X]) e e').submatrix (v498322 e' r') (v498322 e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • w165934 (X ^ ((k + r) / q)) (v725453 q r e)
          (v725453 q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, w165934, v498322]
  have hd := Nat.div_add_mod (k + r) q
  rw [show (X ^ k * X ^ (q * (j : ℕ) + r) : K[X]) =
      X ^ ((k + r) % q) * expand K q (X ^ ((k + r) / q) * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, _root_.map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_add]
    congr 1; omega]
  exact w700926 (by rw [natDegree_X_pow]; exact Nat.mod_lt _ hq) _ _ r'.2

theorem w665057 (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (w165934 (expand K q u) e e').submatrix (v498322 e' r') (v498322 e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • w165934 u (v725453 q r e) (v725453 q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, w165934, v498322]
  rw [show expand K q u * X ^ (q * (j : ℕ) + r) = X ^ (r : ℕ) * expand K q (u * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]; ring]
  exact w700926 (by rw [natDegree_X_pow]; exact r.2) _ _ r'.2

variable {a : w889322 M}

theorem w167751 (hq : 0 < q) (h : a.v813164) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (w165934 (X ^ k) e e') ≤ a.pull q e' := by
  refine w279342 hq fun r' r => ?_
  rw [w317516 hq, coeff_X_pow]
  split_ifs with ht
  · rw [one_smul]
    refine w487153 h fun j hj => ?_
    rw [natDegree_X_pow]
    refine (w942709 r'.2).2 ?_
    have h1 := (w942709 r.2).1 hj
    have hd := Nat.div_add_mod (k + r) q
    rw [ht, mul_add]
    omega
  · rw [zero_smul]
    refine w432579.2 fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := v501117.1 hx
    rw [w237600]
    exact zero_mem _

theorem w688483 (hq : 0 < q) (h : a.v813164) : (a.pull q).v813164 := by
  intro α β e
  have hs : w271316 α β e = α • w165934 (X ^ 1 : K[X]) e (e + 1) + β • w165934 (X ^ 0 : K[X]) e
      (e + 1) := by
    ext i j
    simp only [w271316, w165934, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← pow_add,
        coeff_X_pow]
    split_ifs <;> simp_all <;> omega
  rw [hs]
  refine (v047842 _ _ _).trans (sup_le ?_ ?_) <;>
    exact (w605169 _ _ _).trans (w167751 hq h (by omega))

theorem w831999 (hq : 0 < q) {u : K[X]} (h : w046221 a u 1) (e : ℕ) :
    (a.pull q (e + q)).v663963 (w165934 (expand K q u) e (e + q)) ≤ a.pull q e := by
  rw [w020657, w020657]
  refine w432579.2 fun x hx => (w410740 _).2 fun r => ?_
  have hx' := (w410740 _).1 (v205885.1 hx) r
  show x ∘ v498322 e r ∈ (a (v725453 q r e)).1
  rw [← h.comap_eq _ _ (w969921 r.2 e), v205885]
  convert hx' using 1
  rw [show v089970 M.W (w165934 (expand K q u) e (e + q)) x ∘ v498322 (e + q) r =
      v089970 M.W ((w165934 (expand K q u) e (e + q)).submatrix (v498322 (e + q) r) id) x from rfl,
    w242348 (w446253 hq e), Finset.sum_eq_single r]
  · rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, w665057,
      coeff_X_pow]
    simp
  · intro r'' _ w713276
    have hr : (r : ℕ) ≠ r'' := fun h => w713276 (Fin.ext h.symm)
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, w665057,
        coeff_X_pow]
    simp [hr]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem w768673 (Λ : w143928 K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.w514851, Λ.q_pos.ne']
  have hφ : Λ.φ α ≠ 0 := (map_ne_zero Λ.φ).2 hα
  have h1 : α * (-β / α) = -β := by field_simp
  have h2 : Λ.φ α * (-Λ.φ β / Λ.φ α) = -Λ.φ β := by field_simp
  rw [show C α * X + C β = C α * (X - C (-β / α))
      by rw [mul_sub, ← C_mul, h1, C_neg, sub_neg_eq_add],
    mul_pow, Λ.poly, ← C_pow, ← Λ.w514851 α]
  simp only [map_add, map_mul, expand_C, expand_X, map_div₀, map_neg]
  rw [mul_sub, ← C_mul, h2, C_neg, sub_neg_eq_add]

theorem w909904 (Λ : w143928 K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem w549745 (Λ : w143928 K) (h : a.v795985) : (a.pull Λ.q).v795985 := by
  intro α β e hαβ
  have hq := Λ.q_pos
  have hm : (a.pull Λ.q).v813164 := w688483 hq (w618261 h)
  refine le_antisymm ?_ (v750146.1 (hm α β e))
  have hl := w949625 α β
  have hT : w165934 ((C α * X + C β) ^ (Λ.q - 1)) (e + 1) (e + Λ.q) * w271316 α β e =
      w165934 (expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β))) e (e + Λ.q) := by
    rw [w132857, w250377 (p := C α * X + C β) _ (by omega),
        pow_sub_one_mul hq.ne', w768673]
  refine le_trans ?_ (w831999 hq (w046221.v957874 h (w909904 Λ hαβ)) e)
  rw [← hT, ← v915491]
  refine v698166 _ (v750146.1 (w487153 hm fun j hj => ?_))
  have := natDegree_pow_le_of_le (Λ.q - 1) hl
  omega

end w042289
end w904492
end w357961
