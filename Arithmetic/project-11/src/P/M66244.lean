import P.M53904
import P.M60500

open MvPolynomial

noncomputable section
namespace w439130.w286904
open w357961.w560388.w846893

namespace w811957

variable {m : ℕ}

def v724479 (l : Fin 2) (j : Fin (m + 1)) : v973332 (w158898 2 (m + 1)) := ⟨(l, j), j.2⟩

def w609123 (b : v174850 (w158898 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (v724479 l j)

def w624915 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : v174850 (w158898 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem w142148 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    w609123 (w624915 c α c' α') 0 = Fin.cons c α := rfl

theorem w361816 (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    w609123 (w624915 c α c' α') 1 = Fin.cons c' α' := rfl

theorem w572144 (b : v174850 (w158898 2 (m + 1))) :
    w609123 b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl

theorem w667148 {b b' : v174850 (w158898 2 (m + 1))} (h : ∀ l, w609123 b l = w609123 b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem w783321 (b : v174850 (w158898 2 (m + 1))) :
    b = w624915 (w609123 b 0 0) (Fin.tail (w609123 b 0))
      (w609123 b 1 0) (Fin.tail (w609123 b 1)) := by
  refine w667148 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (w609123 b 0)).symm
  · exact (Fin.cons_self_tail (w609123 b 1)).symm

theorem w976097 (b : v174850 (w158898 2 (m + 1))) {c c' : ℕ} (hc : c = w609123 b 0 0)
    (hc' : c' = w609123 b 1 0) :
    w624915 c (Fin.tail (w609123 b 0)) c' (Fin.tail (w609123 b 1)) = b := by
  subst hc hc'
  exact (w783321 b).symm

theorem w344183 {M : Type*} [AddCommMonoid M] (w : v973332 (w158898 2 (m + 1)) → M)
    (b : v174850 (w158898 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), w609123 b l j • w (v724479 l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem w189159 (p : ℕ) (b : v174850 (w158898 2 (m + 1))) (l : Fin 2) :
    w731930 p b l = ∑ j : Fin (m + 1), w609123 b l j * p ^ (j : ℕ) := by
  rw [w731930, w344183]
  fin_cases l <;> simp [v724479]

theorem w284523 (p : ℕ) (b : v174850 (w158898 2 (m + 1))) (l : Fin 2) :
    w731930 p b l = w609123 b l 0 + v645221 p (Fin.tail (w609123 b l)) := by
  rw [w189159, Fin.sum_univ_succ, v645221]
  simp [Fin.tail, mul_comm]

theorem w892454 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    w731930 p (w624915 c α c' α') 0 = c + v645221 p α ∧
      w731930 p (w624915 c α c' α') 1 = c' + v645221 p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [w284523, w142148, w361816, Fin.cons_zero,
      Fin.tail_cons]

theorem w655753 (p : ℕ) (b : v174850 (w158898 2 (m + 1))) :
    w287677 p m b = v739766 p (Fin.tail (w609123 b 0)) + v739766 p (Fin.tail (w609123 b 1)) := by
  rw [w287677, w344183, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [v739766, Fin.tail, v724479, mul_comm]

theorem w941136 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    w287677 p m (w624915 c α c' α') = v739766 p α + v739766 p α' := by
  rw [w655753, w142148, w361816, Fin.tail_cons,
    Fin.tail_cons]

theorem w445574 (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : v174850 (w158898 2 (m + 1))) :
    v957260 p ω b = (ω 0 * w731930 p b 0 + ω 1 * w731930 p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [v957260, w344183, w189159, w189159, Fin.sum_univ_two]
  simp only [w269440, w158898, v724479, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring

theorem w873143 {w675108 w530770 c s u e0 : ℕ} (hcs : c = w675108 + w530770 + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * w675108 + (c + u)) : w675108 + (e0 + 2) * (w530770 + s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem w703044 (a : v174850 dep) (t : K) : monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem w935111 {A : Type*} (f : v129527 K dep →ₗ[K] v129527 K dep) (u : A →₀ K) (g : A → v174850 dep)
    (b : v174850 dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w703044, map_smul, coeff_smul, smul_eq_mul]

theorem w182281 (f : v129527 K dep →ₗ[K] v129527 K dep) (Q : v129527 K dep) {b : v174850 dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [w703044, map_smul, coeff_smul, smul_eq_mul] at w713276
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul w713276)⟩

end Linear

private def w594536 (p N : ℕ) (x : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) : v174850 (w158898 2 (m + 1)) :=
  w624915 x.1 x.2.1 (N * p ^ m - x.1 - v645221 p x.2.1 - v645221 p x.2.2) x.2.2

private def w313988 (p D i N : ℕ) (x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    v174850 (w158898 2 (m + 1)) :=
  w624915 (D * p ^ m + i * p ^ m + x.1.2) x.2.1
    (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.2) - v645221 p x.2.2) x.2.2

private def v538031 (p m D i : ℕ) {q : ℕ} (c : Fin q × (w135607 p m D i ⊕ w875754 p m D i)) : ℕ :=
  Sum.elim (fun x => v739766 p x.1.2.1 + v739766 p x.1.2.2) (fun x => v739766 p x.1.2.1 + v739766 p x.1.2.2)
    c.2

private def v545523 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m D i N : ℕ) {q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (w135607 p m D i ⊕ w875754 p m D i)) (a : w937576 p m N) : K :=
  Sum.elim
    (fun x => (w586601 p K m (B' c.1) (monomial (w594536 p N a.1) 1)).coeff (w594536 p N x.1))
    (fun x => (w667821 p K m (x.1.1.1 + 2) (w586601 p K m (B' c.1)
      (monomial (w594536 p N a.1) 1))).coeff (w313988 p D i N x.1)) c.2

private theorem w144788 (w725415 : w430389) {p m q D i N : ℕ} {T : ℝ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hT : 0 < T) (hm : 1 ≤ m) (hi : 1 ≤ i) (w080981 : w111917 q m D i N T) :
    ∑' c : Fin q × (w135607 p m D i ⊕ w875754 p m D i), v455516 p m T ^ v538031 p m D i c <
      ∑' a : w937576 p m N, v455516 p m T ^ (v739766 p a.1.2.1 + v739766 p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (w725415 q p m D i N T hq hp hT hm hi w080981)
  rw [ENNReal.tsum_prod', tsum_congr fun _ => Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [v538031, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private theorem w702281 (hframe : w380513) (w003287 : w362693) {p : ℕ}
    [Fact p.Prime] {K : Type} [Field K] [CharP K p] {D i N q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (w135607 p m D i ⊕ w875754 p m D i)) (a : w937576 p m N)
    (h : v545523 p K m D i N B' c a ≠ 0) :
    v538031 p m D i c ≤ v739766 p a.1.2.1 + v739766 p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [v538031, Sum.elim_inl, w594536, w941136] using hx
  · obtain ⟨b, hb, hx⟩ :=
      w182281 (w667821 p K m (x.1.1.1 + 2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((w003287 p K m (x.1.1.1 + 2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [v538031, Sum.elim_inr, w594536, w313988, w941136] using hx'

section Poly
variable {K : Type} [Field K] {p N : ℕ}

private def w686271 (p N : ℕ) (u : w937576 p m N →₀ K) : v129527 K (w158898 2 (m + 1)) :=
  u.sum fun a t => monomial (w594536 p N a.1) t

private theorem w741051 :
    Function.Injective fun a : w937576 p m N => w594536 p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => w609123 b 0) h
  have h1 := congrArg (fun b => w609123 b 1) h
  simp only [w594536, w142148, w361816, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))

private theorem w002479 (u : w937576 p m N →₀ K) (a : w937576 p m N) :
    (w686271 p N u).coeff (w594536 p N a.1) = u a := by
  rw [w686271, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ w713276 => by simp [coeff_monomial, w741051.ne w713276]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem w538202 {u : w937576 p m N →₀ K} (hu : u ≠ 0) : w686271 p N u ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (w002479 u a).symm)

private theorem w793059 {u : w937576 p m N →₀ K} {b : v174850 (w158898 2 (m + 1))}
    (hb : b ∈ (w686271 p N u).support) : w731930 p b 0 + w731930 p b 1 = N * p ^ m := by
  rw [mem_support_iff, w686271, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl : w594536 p N a.1 = b := by
    by_contra w713276
    exact ha (by simp [coeff_monomial, w713276])
  obtain ⟨h0, h1⟩ := w892454 p a.1.1 a.1.2.1
    (N * p ^ m - a.1.1 - v645221 p a.1.2.1 - v645221 p a.1.2.2) a.1.2.2
  rw [w594536, h0, h1]
  have := a.2
  omega

end Poly

section Bounds
variable {K : Type} [Field K] {p D i N : ℕ} {Q : v129527 K (w158898 2 (m + 1))}

private theorem w199939 [Fact p.Prime]
    (hiso : ∀ b ∈ Q.support, w731930 p b 0 + w731930 p b 1 = N * p ^ m) : Q ∈ w548977 p _ K 1 N := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine w423200.2 fun b hb => ?_
  have h : (w731930 p b 0 : ℝ) + w731930 p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b hb
  have hp' : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [w445574 p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']

private theorem w333406 (hiso : ∀ b ∈ Q.support, w731930 p b 0 + w731930 p b 1 = N * p ^ m)
    (w800715 : ∀ x : w135607 p m D i, Q.coeff (w594536 p N x.1) = 0) :
    ∀ b ∈ Q.support, (D + i) * p ^ m ≤ w731930 p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [w284523] at hlt
  have h0 := w800715 ⟨(w609123 b 0 0, Fin.tail (w609123 b 0), Fin.tail (w609123 b 1)), hlt⟩
  have hc' : N * p ^ m - w609123 b 0 0 - v645221 p (Fin.tail (w609123 b 0)) -
      v645221 p (Fin.tail (w609123 b 1)) = w609123 b 1 0 := by
    rw [w284523, w284523] at hbt
    omega
  rw [w594536, w976097 b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0

private theorem w273498 [Fact p.Prime]
    (w800715 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ w731930 p b 0) : Q ∈ w360719 p _ K (w502878 {0}) (D + i) := by
  have hp : p.Prime := Fact.out
  refine w910113.2 fun b hb => ?_
  rw [w445574 p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [w502878, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    add_zero]
  exact_mod_cast w800715 b hb

private theorem w664069 (w003287 : w362693) [Fact p.Prime] [CharP K p]
    (hiso : ∀ b ∈ Q.support, w731930 p b 0 + w731930 p b 1 = N * p ^ m)
    (w800715 : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ w731930 p b 0)
    (w937357 : ∀ x : w875754 p m D i, (w667821 p K m (x.1.1.1 + 2) Q).coeff (w313988 p D i N x.1) = 0)
    {e : ℕ} (he : 1 ≤ e) : w311122 p K m e ((e - 1) * (D * p ^ m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := w182281 (w667821 p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (w003287 p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with w441559 | w441559
  · obtain rfl : e = 1 := by omega
    simpa using (w003287 p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
    have hlo : D * p ^ m + i * p ^ m ≤ w731930 p a 0 := by
      rw [← add_mul]
      exact w800715 a ha
    have hia := hiso a ha
    rw [← w572144] at hc ⊢
    obtain ⟨s, hs⟩ : ∃ s, w609123 b 0 0 = D * p ^ m + i * p ^ m + s :=
      ⟨w731930 p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [w284523 p b 0] at hlt
    have h0 := w937357 ⟨((e0, s), Fin.tail (w609123 b 0), Fin.tail (w609123 b 1)), w873143 hs hlt⟩
    have hb1 := w284523 p b 1
    have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - v645221 p (Fin.tail (w609123 b 1)) =
        w609123 b 1 0 := by
      omega
    rw [w313988, w976097 b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0

end Bounds

end w811957

open w811957

theorem w154520 : w387725 := by
  intro w725415 hframe w003287 p _ K _ _ m q D i N T B' hq hT hm hi w080981
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu0, hu⟩ := w548559.w701961 (k := K)
    (fun a : w937576 p m N => v739766 p a.1.2.1 + v739766 p a.1.2.2) (v538031 p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (w318325 hp.two_le hT)
    (w144788 w725415 hp.two_le hq hT hm hi w080981) (v545523 p K m D i N B')
    (w702281 hframe w003287 B')
  have hiso : ∀ v, ∀ b ∈ (w586601 p K m (B' v) (w686271 p N u)).support,
      w731930 p b 0 + w731930 p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := w182281 (w586601 p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact w793059 ha
  have w800715 v := w333406 (hiso v) fun x =>
    (w935111 (w586601 p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨w686271 p N u, w538202 hu0,
    w199939 fun b => w793059,
    fun v => ⟨w273498 (w800715 v), fun e he => ?_⟩⟩
  refine w664069 w003287 (hiso v) (w800715 v) (fun x => ?_) he
  exact (w935111 ((w667821 p K m (x.1.1.1 + 2)).comp (w586601 p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))

end w439130.w286904
