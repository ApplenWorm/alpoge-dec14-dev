import P.M19410
import Q.M31110
import Mathlib

section

noncomputable section
namespace w439130.V.v748001
open w357961 w357961.w560388.w846893 MvPolynomial

section w727006
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem w251555 : Monotone (w714333 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => w606670.2 fun d hd => (w606670.1 hQ d hd).trans hab

theorem w386298 (c : K) : algebraMap K S c ∈ w714333 p K n x 0 := by
  classical
  refine ⟨C c, w606670.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [v957260]
    · exact absurd rfl hd
  · simp

theorem w732725 : (1 : S) ∈ w714333 p K n x 0 := by
  simpa using w386298 p K n x 1

theorem w346921 {a b : ℝ} {y z : S} (hy : y ∈ w714333 p K n x a)
    (hz : z ∈ w714333 p K n x b) :
    y * z ∈ w714333 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, w294710 hQ hR, by simp⟩

theorem w115614 {a : ℝ} {y : S} (hy : y ∈ w714333 p K n x a) (e : ℕ) :
    y ^ e ∈ w714333 p K n x (e * a) := by
  induction e with
  | zero => simpa using w732725 p K n x
  | succ e ih =>
    have h := w346921 p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem w421733 {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ w714333 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ w714333 p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w251555 p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ w714333 p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using w732725 p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact w346921 p K n x (w115614 p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem w825008 (v : v973332 fun _ : η => n) :
    (X v : v129527 K fun _ : η => n) ∈ w271546 p (fun _ : η => n) K 1 (w269440 p v) :=
  w606670.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [v957260, Finsupp.weight_single]

theorem w870894 (l : η) : w130144 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, w825008 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem w663776 (m : ℤ) : w130144 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
      zero_div]
  exact w386298 p K n x _

def w565369 : w548559.w560912 S where
  F z := (w714333 p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using w732725 p K n x
  mul := fun ha hb => by
    have h := w346921 p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem w404653 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    w130144 p K n x c a ↔ w548559.w265716 (w565369 p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end w727006

theorem w953084 : w800262 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨w251555 p K n x, w732725 p K n x, fun a b y z => w346921 p K n x,
    w870894 p K n x, w663776 p K n x, fun c a b ha hb => ?_,
        fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (w404653 p K n x hn).1 ha
      have hb' := (w404653 p K n x hn).1 hb
      exact ⟨(w404653 p K n x hn).2 (ha'.add hb'), (w404653 p K n x hn).2 ha'.v480196⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (w404653 p K n x hn).1 ha
      have hb' := (w404653 p K n x hn).1 hb
      exact (w404653 p K n x hn).2 ((ha'.mul hb').v712382 (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine w421733 p K n x (fun v : v973332 fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * w269440 p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : v973332 fun _ : η' => n => (c : ℝ) * w269440 p v) d =
          c * v957260 p 1 d := by
        rw [v957260, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (w606670.1 hQ d hd) (Nat.cast_nonneg c)

end w439130.V.v748001

end

end

section

namespace w439130.V.v748001
open w357961 w357961.w560388.w846893 Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w892657 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem w540952 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem w721464 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius),
          Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem w998058 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

def w130215 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def w089507 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem w652039 (a : WittVector p S) (j : ℕ) : w130215 a j + w089507 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [w130215, w089507, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [w130215, w089507, WittVector.coeff_mk]; split_ifs <;> simp

theorem w049379 (a : WittVector p S) (j : ℕ) :
    w089507 a j = (⇑WittVector.verschiebung)^[j] ((w089507 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [w089507, WittVector.coeff_mk, hi]

theorem w149545 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      w130215 y j + (⇑WittVector.verschiebung)^[j] ((w089507 y j).shift j + e) := by
    rw [iterate_map_add, ← w049379, ← add_assoc, w652039]
  rw [hsum, WittVector.coeff_add_of_disjoint, w540952,
      WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [w130215, w089507, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (w892657 _ hi)
    · exact Or.inl (by simp [w130215, WittVector.coeff_mk, hi])

theorem w814017 (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero,
                     WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero,
                       WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero,
                      WittVector.mul_coeff_zero, hp]

theorem w233931 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (w130215 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have w522544 : (w089507 θ j).coeff 0 = 0 := by simp [w089507, WittVector.coeff_mk, hj]
  have hd : ((w089507 θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, w089507, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (w130215 θ j) (w089507 θ j)
  have key : g.eval θ = g.eval (w130215 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (w130215 θ j) + k * w089507 θ j) *
        (w089507 θ j).shift j) := by
    rw [← w721464, ← w049379]
    conv_lhs => rw [← w652039 θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (w130215 θ j) + k * w089507 θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, w522544, mul_zero, add_zero]
    exact w814017 _ (by simp [w130215, WittVector.coeff_mk, hj])
  rw [key, w149545, WittVector.mul_coeff_zero,
      w998058, hd, hw]

end Witt

def w474531 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * w474531 G c j

theorem w726324 (G c : ℕ) : Monotone (w474531 G c) :=
  monotone_nat_of_le_succ fun j => by
    show w474531 G c j ≤ 2 * c + (G + 1) * w474531 G c j
    nlinarith [Nat.zero_le (w474531 G c j), Nat.zero_le G]

end w439130.V.v748001

end

section

noncomputable section
namespace w439130.V.v748001
open Polynomial

variable {S : Type} [CommRing S]

theorem w551158 {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => eval ϑ (X - C (Θ j)))
      (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring

theorem w427165 {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp, C_sub]
    ring

theorem w250599 (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1),
        (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have h1 : a.eval θ = (taylor ϑ a).eval (θ - ϑ) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range' (show (taylor ϑ a).natDegree < M + 1 by rw [natDegree_taylor]; omega),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    show e ^ M = e ^ (M - j) * e ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
  ring

theorem w442619 {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S)
    (ε : Fin N → S)
    (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η) (h0 : η ≠ 0) (j : ℕ)
    (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have w448513 : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [w448513] at hη
  have w547309 : (∏ i, (ϑ - Θ i)) ≠ 0 := by
    rintro h
    exact h0 (by rw [← hη, h, zero_mul])
  have w728137 : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have w593734 : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0) *
        (-η) ^ (N - j) := by
    rw [← coeff_C_mul, w728137, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C (fun i => ϑ - Θ i) A, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have w362322 : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A,
          (ϑ - Θ i) else 0 := by
    rw [← taylor_coeff, taylor_apply, w427165, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C (fun i => ϑ - Θ i) A, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  obtain ⟨s, h1, h2⟩ : ∃ s : S, (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      s * (-η) ^ (N - j) ∧
      (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := ⟨_, w593734, w362322⟩
  apply mul_left_cancel₀ w547309
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [h1, h2, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη

theorem v523684 : v413340 := by
  intro S _ _ N Θ ϑ u W η ε _ h0
  have h1 : ∀ i, ε i * (ϑ - Θ i) = η := fun i => w551158 Θ ϑ u i
  exact ⟨h1, fun j hj => w442619 Θ ϑ u η ε rfl h1 h0 j hj,
    fun M a i ha => w250599 a M ha ϑ (Θ i) (ε i) η (h1 i)⟩

end w439130.V.v748001

end

end
