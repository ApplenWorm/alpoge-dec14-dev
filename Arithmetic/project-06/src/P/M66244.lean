import P.M53904

open MvPolynomial
open scoped ENNReal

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

theorem w667148 {b b' : v174850 (w158898 2 (m + 1))} (h : ∀ l, w609123 b l = w609123 b' l) : b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem w783321 (b : v174850 (w158898 2 (m + 1))) :
    b = w624915 (w609123 b 0 0) (Fin.tail (w609123 b 0)) (w609123 b 1 0) (Fin.tail (w609123 b 1)) := by
  refine w667148 fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (w609123 b 0)).symm
  · exact (Fin.cons_self_tail (w609123 b 1)).symm

theorem w344183 {M : Type*} [AddCommMonoid M] (w : v973332 (w158898 2 (m + 1)) → M) (b : v174850 (w158898 2 (m + 1))) :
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
    w731930 p (w624915 c α c' α') 0 = c + v645221 p α ∧ w731930 p (w624915 c α c' α') 1 = c' + v645221 p α' := by
  refine ⟨?_, ?_⟩ <;> simp only [w284523, w142148, w361816, Fin.cons_zero, Fin.tail_cons]

theorem w655753 (p : ℕ) (b : v174850 (w158898 2 (m + 1))) :
    w287677 p m b = v739766 p (Fin.tail (w609123 b 0)) + v739766 p (Fin.tail (w609123 b 1)) := by
  rw [w287677, w344183, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [v739766, Fin.tail, v724479, mul_comm]

theorem w941136 (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    w287677 p m (w624915 c α c' α') = v739766 p α + v739766 p α' := by
  rw [w655753, w142148, w361816, Fin.tail_cons, Fin.tail_cons]

theorem w445574 (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : v174850 (w158898 2 (m + 1))) :
    v957260 p ω b = (ω 0 * w731930 p b 0 + ω 1 * w731930 p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [v957260, w344183, w189159, w189159, Fin.sum_univ_two]
  simp only [w269440, w158898, v724479, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring


theorem w572144 (b : v174850 (w158898 2 (m + 1))) : w609123 b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := by
  simp [w609123, v724479]

theorem w976097 (b : v174850 (w158898 2 (m + 1))) {c c' : ℕ} (hc : c = w609123 b 0 0) (hc' : c' = w609123 b 1 0) :
    w624915 c (Fin.tail (w609123 b 0)) c' (Fin.tail (w609123 b 1)) = b := by
  subst hc hc'
  exact (w783321 b).symm

theorem w873143 {w675108 w530770 c s u e0 : ℕ} (hcs : c = w675108 + w530770 + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * w675108 + (c + u)) : w675108 + (e0 + 2) * (w530770 + s) < u := by
  subst hcs
  have he : e0 + 2 - 1 = e0 + 1 := rfl
  rw [he] at h
  nlinarith

section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w935111 {A : Type*} (f : v129527 K dep →ₗ[K] v129527 K dep) (u : A →₀ K) (g : A → v174850 dep) (b : v174850 dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b = u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (g a) (u a) = u a • monomial (g a) (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

theorem w182281 (f : v129527 K dep →ₗ[K] v129527 K dep) (Q : v129527 K dep) {b : v174850 dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  have hQ : f Q = ∑ a ∈ Q.support, Q.coeff a • f (monomial a 1) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [mem_support_iff, hQ, coeff_sum] at hb
  obtain ⟨a, ha, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [coeff_smul, smul_eq_mul] at w713276
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul w713276)⟩

end Linear

end w811957

open w811957

theorem w154520 : w387725 := by
  intro count frame w285464 p _ K _ _ m q D i N T B' hq hT hm hi w654594
  classical
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hy0 : 0 < v455516 p m T := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hy1 : v455516 p m T < 1 := by
    refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
    exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hT (pow_pos (Nat.cast_pos.2 hp.pos) m))
  let w848728 : w937576 p m N → v174850 (w158898 2 (m + 1)) := fun a =>
    w624915 a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - v645221 p a.1.2.1 - v645221 p a.1.2.2) a.1.2.2
  let M : Fin q × (w135607 p m D i ⊕ w875754 p m D i) → w937576 p m N → K := fun c a =>
    Sum.elim
      (fun x => (w586601 p K m (B' c.1) (monomial (w848728 a) 1)).coeff
        (w624915 x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - v645221 p x.1.2.1 - v645221 p x.1.2.2) x.1.2.2))
      (fun x => (w667821 p K m (x.1.1.1 + 2) (w586601 p K m (B' c.1) (monomial (w848728 a) 1))).coeff
        (w624915 (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - v645221 p x.1.2.2) x.1.2.2)) c.2
  let level : Fin q × (w135607 p m D i ⊕ w875754 p m D i) → ℕ := fun c =>
    Sum.elim (fun x => v739766 p x.1.2.1 + v739766 p x.1.2.2) (fun x => v739766 p x.1.2.1 + v739766 p x.1.2.2) c.2
  have w725415 : ∑' c, v455516 p m T ^ level c <
      ∑' a : w937576 p m N, v455516 p m T ^ (v739766 p a.1.2.1 + v739766 p a.1.2.2) := by
    refine lt_of_eq_of_lt ?_ (count q p m D i N T hq hp.two_le hT hm hi w654594)
    have hs : ∀ v : Fin q, ∑' s : w135607 p m D i ⊕ w875754 p m D i, v455516 p m T ^ level (v, s) =
        ∑' x : w135607 p m D i, v455516 p m T ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) +
          ∑' x : w875754 p m D i, v455516 p m T ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) := fun _ =>
      Summable.tsum_sum ENNReal.summable ENNReal.summable
    rw [ENNReal.tsum_prod', tsum_congr hs, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hM : ∀ c a, M c a ≠ 0 → level c ≤ v739766 p a.1.2.1 + v739766 p a.1.2.2 := by
    rintro ⟨v, x | x⟩ a h
    · have hb := mem_support_iff.2 h
      have := (frame p K m (B' v) (w848728 a) _ hb).2
      show v739766 p x.1.2.1 + v739766 p x.1.2.2 ≤ _
      simpa only [w848728, w941136] using this
    · have hb := mem_support_iff.2 h
      obtain ⟨b', hb', hb⟩ := w182281 (w667821 p K m (x.1.1.1 + 2)).toLinearMap _ hb
      have h1 := ((w285464 p K m (x.1.1.1 + 2) b').1 _ hb).2.2
      have h2 := (frame p K m (B' v) (w848728 a) b' hb').2
      show v739766 p x.1.2.1 + v739766 p x.1.2.2 ≤ _
      simpa only [w848728, w941136] using h1.trans h2
  obtain ⟨u, hu0, hu⟩ := w548559.w701961 (k := K) (fun a : w937576 p m N => v739766 p a.1.2.1 + v739766 p a.1.2.2)
    level hy0 hy1 w725415 M hM
  set P : v129527 K (w158898 2 (m + 1)) := u.sum fun a t => monomial (w848728 a) t with hP
  have hcoeff : ∀ (f : v129527 K (w158898 2 (m + 1)) →ₗ[K] v129527 K (w158898 2 (m + 1))) b,
      (f P).coeff b = u.sum fun a t => t * (f (monomial (w848728 a) 1)).coeff b :=
    fun f b => w935111 f u w848728 b
  have w800715 : ∀ v (x : w135607 p m D i),
      (w586601 p K m (B' v) P).coeff
        (w624915 x.1.1 x.1.2.1 (N * p ^ m - x.1.1 - v645221 p x.1.2.1 - v645221 p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff (w586601 p K m (B' v)).toLinearMap _).trans (hu (v, .inl x))
  have w937357 : ∀ v (x : w875754 p m D i),
      (w667821 p K m (x.1.1.1 + 2) (w586601 p K m (B' v) P)).coeff
        (w624915 (D * p ^ m + i * p ^ m + x.1.1.2) x.1.2.1
          (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.1.2) - v645221 p x.1.2.2) x.1.2.2) = 0 := fun v x =>
    (hcoeff ((w667821 p K m (x.1.1.1 + 2)).comp (w586601 p K m (B' v))).toLinearMap _).trans (hu (v, .inr x))
  have w240662 : Function.Injective w848728 := by
    intro a a' h
    have h0 := congrArg (fun b => w609123 b 0) h
    have h1 := congrArg (fun b => w609123 b 1) h
    simp only [w848728, w142148, w361816, Fin.cons_inj] at h0 h1
    exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))
  have w184070 : ∀ b ∈ P.support, ∃ a, b = w848728 a := by
    intro b hb
    rw [mem_support_iff, show P.coeff b = _ from hcoeff LinearMap.id b, Finsupp.sum] at hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    refine ⟨a, ?_⟩
    by_contra w713276
    simp [coeff_monomial, Ne.symm w713276] at ha
  have hP0 : P ≠ 0 := by
    obtain ⟨a0, ha0⟩ : ∃ a, u a ≠ 0 := by
      by_contra h
      push Not at h
      exact hu0 (Finsupp.ext h)
    intro h
    have := hcoeff LinearMap.id (w848728 a0)
    rw [LinearMap.id_apply, h, Finsupp.sum, Finset.sum_eq_single a0] at this
    · simp at this
      exact ha0 this.symm
    · intro a _ w713276
      simp [coeff_monomial, w240662.ne w713276]
    · intro h'
      simp [Finsupp.notMem_support_iff.1 h']
  have hiso : ∀ b ∈ P.support, w731930 p b 0 + w731930 p b 1 = N * p ^ m := by
    intro b hb
    obtain ⟨a, rfl⟩ := w184070 b hb
    obtain ⟨h0, h1⟩ := w892454 p a.1.1 a.1.2.1 (N * p ^ m - a.1.1 - v645221 p a.1.2.1 - v645221 p a.1.2.2) a.1.2.2
    simp only [w848728]
    rw [h0, h1]
    have := a.2
    omega
  have w615936 : ∀ v, ∀ b ∈ (w586601 p K m (B' v) P).support, w731930 p b 0 + w731930 p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := w182281 (w586601 p K m (B' v)).toLinearMap P hb
    rw [(frame p K m (B' v) a b hb).1]
    exact hiso a ha
  have w379276 : ∀ v, ∀ b ∈ (w586601 p K m (B' v) P).support, (D + i) * p ^ m ≤ w731930 p b 0 := by
    intro v b hb
    by_contra hlt
    push Not at hlt
    have hbt := w615936 v b hb
    rw [w284523] at hlt
    have h0 := w800715 v ⟨(w609123 b 0 0, Fin.tail (w609123 b 0), Fin.tail (w609123 b 1)), hlt⟩
    have hc' : N * p ^ m - w609123 b 0 0 - v645221 p (Fin.tail (w609123 b 0)) - v645221 p (Fin.tail (w609123 b 1)) = w609123 b 1 0 := by
      rw [w284523, w284523] at hbt
      omega
    rw [w976097 b rfl hc'] at h0
    exact (mem_support_iff.1 hb) h0
  refine ⟨P, hP0, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [w548977, mem_restrictSupport_iff]
    intro b hb
    have h' : (w731930 p b 0 : ℝ) + w731930 p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b (Finset.mem_coe.1 hb)
    show v957260 p 1 b = N
    rw [w445574 p hp0]
    simp only [Pi.one_apply, one_mul]
    rw [h']
    field_simp
  · rw [w360719, mem_restrictSupport_iff]
    intro b hb
    have h := w379276 v b (Finset.mem_coe.1 hb)
    show _ ≤ v957260 p (w502878 {0}) b
    rw [w445574 p hp0, le_div_iff₀ (by positivity)]
    simp [w502878]
    exact_mod_cast h
  · intro e he b hb
    obtain ⟨a, ha, hb'⟩ := w182281 (w667821 p K m e).toLinearMap _ hb
    obtain ⟨hc, h1, -⟩ := (w285464 p K m e a).1 b hb'
    rcases Nat.lt_or_ge e 2 with w441559 | w441559
    · obtain rfl : e = 1 := by omega
      simpa using (w285464 p K  m 1 a).2 b hb'
    · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
      have hlo : D * p ^ m + i * p ^ m ≤ w731930 p a 0 := by
        rw [← add_mul]
        exact w379276 v a ha
      have hia := w615936 v a ha
      rw [← w572144] at hc ⊢
      obtain ⟨s, hs⟩ : ∃ s, w609123 b 0 0 = D * p ^ m + i * p ^ m + s :=
        ⟨w731930 p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
      by_contra hlt
      push Not at hlt
      rw [w284523 p b 0] at hlt
      have w618899 := w873143 hs hlt
      have h0 := w937357 v ⟨((e0, s), Fin.tail (w609123 b 0), Fin.tail (w609123 b 1)), w618899⟩
      dsimp only at h0
      have hb1 := w284523 p b 1
      have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - v645221 p (Fin.tail (w609123 b 1)) = w609123 b 1 0 := by
        omega
      rw [w976097 b hs.symm hc'] at h0
      exact (mem_support_iff.1 hb) h0

end w439130.w286904
