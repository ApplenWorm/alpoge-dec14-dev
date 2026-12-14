import P.M85531
import P.M24435
import P.M79974
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w399838.w764516.w844347
open Finset w399838.w693945
open w581521.w209888.w543396 (w427780 w646443 w857780 w276576 w521522 pp v387176)
variable {R d : ℕ}

open MvPolynomial Matrix in
theorem rel (w652651 : K.w047011) {σ : Type} [Fintype σ] (b : w524132 R) (n : Fintype.card σ ≤ R) (x w : σ → ℚ) (h : ∑ i, w i * x i ≠ 0) :
    ∃ y : σ → ℤ, (∀ i, |y i| ≤ A 1 R) ∧ 0 < ∑ i, w i * y i ∧ (∀ l : σ → ℤ, (∀ i, |l i| ≤ R) → ∑ i, l i * x i = 0 → ∑ i, l i * y i = 0) ∧
      (∀ i j k, x i + x j = x k → y i + y j = y k) ∧ ∀ i j, x i = x j → y i = y j := by
  classical
  have o : 1 ≤ R := le_trans (by norm_num) b
  have i : ∀ l x : σ → ℚ, (fun i => (l i : ℂ)) ⬝ᵥ (fun i => (x i : ℂ)) = ((∑ i, l i * x i : ℚ) : ℂ) := fun l x => by simp [dotProduct]
  have j : ∀ x : σ → ℚ, eval (fun i => (x i : ℂ)) (∑ i, C (w i : ℂ) * X i) = ((∑ i, w i * x i : ℚ) : ℂ) := fun x => by simp
  obtain ⟨y, ⟨w223984, y2⟩, w501625⟩ := (w652651 σ R ((fun (l : σ → ℤ) i => ((l i : ℚ) : ℂ)) '' {l | (∀ i, |l i| ≤ R) ∧ ∑ i, l i * x i = 0}) b n (by
    rintro _ ⟨l, t, rfl⟩ j
    exact (show w123946 R ((l j.1 : ℚ) : ℂ) by rw [Rat.cast_intCast]; exact w060607.w511838 (t.1 _) o))).2 (∑ i, C (w i : ℂ) * X i)
    (totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add]; exact o))
    ⟨x, by rintro _ ⟨l, t, rfl⟩; exact (i _ _).trans (by rw [t.2, Rat.cast_zero]), by rw [j]; exact_mod_cast h⟩
  obtain ⟨y, rfl⟩ : ∃ w : σ → ℤ, y = fun t => (w t : ℚ) := ⟨_, funext fun t => (Rat.coe_int_num_of_den_eq_one (y2 t).1).symm⟩
  replace y2 : ∀ t, |y t| ≤ A 1 R := fun t => by exact_mod_cast (show |(y t : ℚ)| ≤ A 1 R from (y2 t).2)
  rw [j, Rat.cast_ne_zero] at w501625
  have w822701 : ∀ l : σ → ℤ, (∀ i, |l i| ≤ R) → ∑ i, l i * x i = 0 → ∑ i, l i * y i = 0 := fun l p q => by
    have := (i _ _).symm.trans (w223984 _ ⟨l, ⟨p, q⟩, rfl⟩)
    exact_mod_cast this
  have w372155 : ∀ (i j k : σ) (ε : ℤ), ε = 0 ∨ ε = 1 → x i + ε * x j = x k → y i + ε * y j = y k := fun i j k ε p q => by
    have b : 65536 ≤ R := b
    have := w822701 (fun t => (if t = i then 1 else 0) + (if t = j then ε else 0) - if t = k then 1 else 0)
      (fun t => abs_le.2 (by split_ifs <;> omega)) (by simp [add_mul, sub_mul, sum_add_distrib, q])
    simpa [add_mul, sub_mul, sum_add_distrib, sub_eq_zero] using this
  have w556408 : ∀ i j k, x i + x j = x k → y i + y j = y k := fun i j k q => by simpa using w372155 i j k 1 (.inr rfl) (by simpa using q)
  have w620099 : ∀ i j, x i = x j → y i = y j := fun i j q => by simpa using w372155 i i j 0 (.inl rfl) (by simpa using q)
  obtain c | c := lt_or_gt_of_ne w501625
  · refine ⟨-y, by simpa using y2, by simpa using c, by simpa using w822701, fun i j k q => ?_, by simpa using w620099⟩
    simp only [Pi.neg_apply, ← w556408 i j k q, neg_add]
  · exact ⟨y, y2, c, w822701, w556408, w620099⟩

theorem w828337 (w652651 : K.w047011) (b : w524132 R) (n : d ≤ R) (T : Set (Fin d × Fin d × Fin d)) : ∃ (m s : ℕ) (e : Fin d → Fin d → ℕ),
    s ≤ A 4 R ∧ (∀ a j, e a j ≤ A 4 R) ∧ 0 < m ∧
    (∀ a b c, (a, b, c) ∈ T → ∀ j, e c j + s = e a j + e b j) ∧ (∀ π, w646443 T π → ∀ a j, e (π a) (π j) = e a j) ∧
    ∀ v : Fin d → ℂ, (∀ a b c, (a, b, c) ∈ T → v a + v b = v c) → ∀ a, ∑ j, e a j * v j = ∑ j, s * v j + m * v a := by
  classical
  obtain ⟨m, s, e, m0, e1, e2, w694113⟩ := w427780 T
  obtain ⟨y, w223984, y2, w501625, w822701, w372155⟩ := rel w652651 (σ := Option (Fin d × Fin d)) (w641148 b (j := 2)) (by
      simpa using ad b (v665522 b (j := 0) n n) (w220534 b (a := 1) (by norm_num))) (fun o => o.elim m fun p => e p.1 p.2 - s)
    (fun o => o.elim 1 fun _ => 0) (by simpa [Fintype.sum_option] using m0.ne')
  replace w223984 : ∀ i, |y i| ≤ A 3 R := fun i => (w223984 i).trans_eq (congrArg _ w400815)
  replace y2 : 0 < y none := by simpa [Fintype.sum_option] using y2
  obtain ⟨m', hm⟩ := Int.eq_ofNat_of_zero_le y2.le
  obtain ⟨e', he⟩ : ∃ e : Fin d → Fin d → ℕ, ∀ a j, (e a j : ℤ) = A 3 R + y (some (a, j)) :=
    ⟨fun a j => Int.toNat _, fun a j => Int.toNat_of_nonneg (by linarith [(abs_le.1 (w223984 (some (a, j)))).1])⟩
  refine ⟨m', A 3 R, e', w743159 (by norm_num), fun a j => le_trans ?_ (ad b (j := 3) le_rfl le_rfl), by omega, fun a b c t j => ?_,
    fun π t a j => Int.natCast_inj.1 ?_, fun v h a => ?_⟩
  · have := he a j
    have := (abs_le.1 (w223984 (some (a, j)))).2
    omega
  · have := w822701 (some (a, j)) (some (b, j)) (some (c, j)) (by
      have : (e c j + s : ℚ) = e a j + e b j := by exact_mod_cast e1 a b c t j
      simp only [Option.elim]; linarith)
    have := he a j
    have := he b j
    have := he c j
    omega
  · rw [he, he, w372155 (some (π a, π j)) (some (a, j)) (by simp only [Option.elim, e2 π t])]
  have k : ∑ j, y (some (a, j)) • v j - y none • v a = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by_contra fun z => by
    have s1 : ∀ u : Fin d → ℚ, ∑ j, ((y (some (a, j)) : ℚ) - if j = a then (y none : ℚ) else 0) * u j =
      ∑ j, y (some (a, j)) * u j - y none * u a := fun u => by simp [sub_mul]
    obtain ⟨u, u1, w780697, -, w991243, -⟩ := rel w652651 b ((Fintype.card_fin d).trans_le n) (fun j => φ (v j)) _ ((s1 _).trans_ne (by
      simp only [map_sub, map_sum, map_zsmul] at z
      simpa only [zsmul_eq_mul] using z))
    have t := w694113 (fun j => u j) (fun a b c t => by exact_mod_cast w991243 a b c (by rw [← map_add, h a b c t])) a
    have t' : ∑ j, (e a j : ℚ) * u j = ∑ j, s * u j + m * u a := by exact_mod_cast t
    have := w501625 (fun o => o.elim (-u a) fun p => if p.1 = a then u p.2 else 0) (by
      have l : (A 1 R : ℤ) ≤ A 2 R := Nat.cast_le.2 (w743159 (by norm_num))
      rintro (_ | p)
      · simpa using (u1 a).trans l
      · simp only [Option.elim]
        split_ifs
        exacts [(u1 _).trans l, by simp]) (by
      simp [Fintype.sum_option, Fintype.sum_prod_type, mul_sub, mul_comm (u _ : ℚ), t'])
    rw [s1] at w780697
    simp only [Fintype.sum_option, Fintype.sum_prod_type, Option.elim, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq',
      mem_univ, ite_true, mul_comm (u _)] at this
    have u4 : 0 < ∑ j, y (some (a, j)) * u j - y none * u a := by exact_mod_cast w780697
    linarith
  simp only [zsmul_eq_mul, hm, Int.cast_natCast, sub_eq_zero] at k
  simp only [← Int.cast_natCast (R := ℂ) (e' _ _), he, Int.cast_add, Int.cast_natCast, add_mul, sum_add_distrib, k]

open Polynomial
variable {K : Type} [CommRing K] {k a c : ℕ} {p : ℕ → K → Prop} {u v : K}
structure w675108 (k : ℕ) (p : ℕ → K → Prop) : Prop where
  mono : ∀ {a b u}, p a u → a ≤ b → p b u
  zero : p 0 0
  one : p 0 1
  neg : ∀ {a u}, p a u → p a (-u)
  add : ∀ {a u v}, p a u → p a v → p (a + 1) (u + v)
  mul : ∀ {a u v}, p a u → p a v → p (k * a + k) (u * v)
theorem w675108.v078602 (h : w675108 k p) {ι : Type} (s : Finset ι) {f : ι → K} (t : ∀ i, p a (f i)) : p (a + #s) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact h.mono h.zero (Nat.zero_le _)
  | cons i s n ih => rw [sum_cons, card_cons]; exact h.add (h.mono (t i) le_self_add) ih
theorem w675108.v665522 (h : w675108 1 p) {b : ℕ} (t : p a u) (t' : p b v) (l : a < c := by omega) (l' : b < c := by omega) : p c (u * v) :=
  h.mono (h.mul (h.mono t (le_max_left a b)) (h.mono t' (le_max_right a b))) (by omega)
theorem w675108.v121055 (h : w675108 k p) (t : p a u) (t' : p a v) : p (a + 1) (u - v) := sub_eq_add_neg u v ▸ h.add t (h.neg t')
theorem w675108.v227210 (h : w675108 1 p) {ι : Type} (s : Finset ι) {f : ι → K} (t : ∀ i, p a (f i)) : p (a + #s) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact h.mono h.one (Nat.zero_le _)
  | cons i s n ih => rw [prod_cons, card_cons]; exact h.v665522 (t i) ih
theorem w675108.v780494 (h : w675108 1 p) {f : Fin d → K} (t : ∀ i, p a (f i)) : p (a + d) (∏ i, f i) := by simpa using h.v227210 univ t
theorem w675108.pow (h : w675108 1 p) (t : p a u) (n : ℕ) : p (a + n) (u ^ n) := by simpa using h.v780494 (d := n) fun _ => t
theorem w675108.v947633 (h : w675108 k p) (t : p a u) (s : Prop) [Decidable s] : p a (if s then 1 else u) := by
  split_ifs; exacts [h.mono h.one a.zero_le, t]
theorem w675108.v616128 (h : w675108 k p) (l : k ≤ 6) : w675108 1 fun n => p (12 ^ n) := by
  have o : ∀ n, 1 ≤ 12 ^ n := fun n => Nat.one_le_pow _ _ (by norm_num)
  refine ⟨fun t l => h.mono t (Nat.pow_le_pow_right (by norm_num) l), h.mono h.zero (Nat.zero_le _), h.mono h.one (Nat.zero_le _),
    h.neg, fun {a _ _} s t => h.mono (h.add s t) ?_, fun {a _ _} s t => h.mono (h.mul s t) ?_⟩
  · have := o a; rw [pow_succ]; omega
  · have := o a; have := Nat.mul_le_mul_right (12 ^ a) l; rw [one_mul, pow_succ]; omega
def w925012 (p : ℕ → K → Prop) (c : ℕ) (V : K[X]) : Prop := V.natDegree ≤ c ∧ ∀ i, p c (V.coeff i)
theorem w675108.C (h : w675108 k p) (t : p a u) : w925012 p a (C u) := ⟨(natDegree_C u).trans_le a.zero_le, fun i => by
  rw [coeff_C]; split_ifs; exacts [t, h.mono h.zero a.zero_le]⟩
theorem w675108.X (h : w675108 k p) : w925012 p 1 X := ⟨natDegree_X_le, fun _ => coeff_X (R := K) ▸ h.v947633 (h.mono h.zero zero_le_one) _⟩
theorem w675108.w384715 (h : w675108 k p) : w675108 (k + 2) (w925012 p) := by
  refine ⟨fun t l => ⟨t.1.trans l, fun i => h.mono (t.2 i) l⟩, C_0 (R := K) ▸ h.C h.zero, C_1 (R := K) ▸ h.C h.one,
    fun {_ u} t => ⟨(natDegree_neg u).trans_le t.1, fun i => coeff_neg u i ▸ h.neg (t.2 i)⟩, fun {a u v} s t => ⟨(natDegree_add_le_of_degree_le s.1 t.1).trans
      a.le_succ, fun i => coeff_add u v i ▸ h.add (s.2 i) (t.2 i)⟩, fun {a u v} s t => ?_⟩
  have l := natDegree_mul_le_of_le s.1 t.1
  rw [add_mul]
  refine ⟨by omega, fun i => ?_⟩
  obtain z | z := le_or_gt i (a + a)
  · rw [coeff_mul]
    exact h.mono (h.v078602 _ fun x => h.mul (s.2 _) (t.2 _)) (by rw [Nat.card_antidiagonal]; omega)
  · rw [coeff_eq_zero_of_natDegree_lt (l.trans_lt z)]
    exact h.mono h.zero (Nat.zero_le _)
theorem w675108.v115716 (h : w675108 1 p) {r : Fin d → K} {z x : K} {e : Fin d → Fin d → ℕ} {s E : ℕ} (hr : ∀ j, p 0 (r j)) (hz : p 0 z) (hx : p 0 x)
    (he : ∀ a j, e a j ≤ E) (hs : s ≤ E) (l : E + 3 * d + 9 ≤ c) : p c (w857780 r z x e) ∧ p c (w276576 r z s) ∧ p c (w521522 r z e s) := by
  have P : ∀ n, (∀ j, n j ≤ E) → p (2 + E + d) (pp r z n) := fun n t => h.v780494 fun j =>
    h.mono (h.pow (h.add (h.mono h.one zero_le_one) (h.v665522 hz (hr j))) _) (Nat.add_le_add_left (t j) _)
  have G : ∀ x a, p 0 x → p (1 + d) (v387176 r x a) := fun x a t => h.v780494 fun j => h.v947633 (h.v121055 t (hr j)) _
  have Q : p (3 + E + 2 * d) (w276576 r z s) := h.v665522 (P _ fun _ => hs) (h.v780494 fun a => G _ a (hr a))
  refine ⟨h.mono (h.v078602 (a := 4 + E + 2 * d) _ fun a => h.v665522 (h.v665522 (c := 3 + E + 2 * d) (P _ (he a)) (h.v780494 fun b => h.v947633 (G _ b (hr b)) _))
    (G x a hx)) (by rw [card_fin]; omega), h.mono Q (by omega), h.v665522 Q (h.v780494 fun a => h.v780494 fun b => h.v947633 (h.v121055 (P _ (he a)) (P _ (he b))) _)⟩

def w219439 (c : ℕ) (u : MvPolynomial (Fin d) ℤ) : Prop := ∀ (B : ℕ) (r : Fin d → ℂ), (∀ i, ‖r i‖ ≤ B) → ‖MvPolynomial.aeval r u‖ ≤ (B + 2) ^ c
theorem o097893 : w675108 2 (w219439 (d := d)) := by
  have o : ∀ B : ℕ, (2 : ℝ) ≤ B + 2 := fun B => le_add_of_nonneg_left B.cast_nonneg
  have m : ∀ (B : ℕ) {a b : ℕ}, a ≤ b → (B + 2 : ℝ) ^ a ≤ (B + 2) ^ b := fun B _ _ => pow_le_pow_right₀ (one_le_two.trans (o B))
  refine ⟨fun t l B r h => (t B r h).trans (m B l), fun B r _ => by simp, fun B r _ => by simp, fun t B r h => by
    rw [map_neg, norm_neg]; exact t B r h, fun s t B r h => ?_, fun s t B r h => ?_⟩
  · rw [map_add, pow_succ]
    exact (norm_add_le_of_le (s B r h) (t B r h)).trans ((mul_two _).symm.trans_le (mul_le_mul_of_nonneg_left (o B) (by positivity)))
  · rw [map_mul, norm_mul]
    exact (mul_le_mul (s B r h) (t B r h) (norm_nonneg _) (by positivity)).trans ((pow_add ..).ge.trans (m B (by omega)))
theorem w260096 (b : w524132 R) (n : d ≤ R) {e : Fin d → Fin d → ℕ} {s : ℕ} (he : ∀ a j, e a j ≤ A 4 R) (hs : s ≤ A 4 R) :
    w925012 (w925012 w219439) (12 ^ A 6 R) (w857780 (C ∘ C ∘ MvPolynomial.X) (C X) X e) ∧ w925012 w219439 (12 ^ A 6 R) (w276576 (C ∘ (MvPolynomial.X : Fin d → _)) X s) ∧
      (w521522 (C ∘ MvPolynomial.X) (X : (MvPolynomial (Fin d) ℤ)[X]) e s).natDegree ≤ 12 ^ A 6 R := by
  have l : A 4 R + 3 * d + 9 ≤ A 6 R := ad b (ad b le_rfl (v665522 b (w220534 b (by norm_num)) (v381367 n))) (w220534 b (by norm_num))
  have x : ∀ j : Fin d, w219439 1 (MvPolynomial.X j) := fun j B r h => by
    rw [MvPolynomial.aeval_X, pow_one]; exact (h j).trans (le_add_of_nonneg_right zero_le_two)
  have u := ((o097893 (d := d)).w384715.v616128 (by norm_num)).v115716 (r := C ∘ MvPolynomial.X) (fun j => o097893.C (x j)) o097893.X o097893.X he hs l
  exact ⟨(((o097893 (d := d)).w384715.w384715.v616128 le_rfl).v115716 (r := C ∘ C ∘ MvPolynomial.X) (fun j => o097893.w384715.C (o097893.C (x j))) (o097893.w384715.C o097893.X) o097893.w384715.X he hs l).1,
    u.2.1, u.2.2.1⟩
end w399838.w764516.w844347
