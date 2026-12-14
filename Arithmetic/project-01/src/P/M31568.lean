module
public import P.M53790
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w827278 : w912376 0 (1 : w034115 g) := by
  simpa using w817499 (g := g) 1

private theorem w739420 (d : ℕ) : w677134 d (0 : w951984 g) :=
  ⟨0, 0, 1, one_ne_zero, w583883 _, w827278, by rw [zero_mul, map_zero]⟩

private theorem w057219 {ι : Type*} (t : Finset ι) {d : ℕ} {x : ι → w951984 g}
    (hx : ∀ i ∈ t, w677134 d (x i)) : w677134 d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w739420 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private def w653948 (g : ℕ) : Subring (Polynomial (w951984 g)) where
  carrier := {P | ∀ n, w677134 n (P.coeff n)}
  mul_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_mul]
    refine w057219 _ fun p hp => ?_
    have h := (hP p.1).mul (hQ p.2)
    rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at h
  one_mem' n := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h
      have h1 := w016911 (g := g) w827278
      rwa [map_one] at h1
    · exact w739420 n
  add_mem' {P Q} hP hQ n := by
    rw [Polynomial.coeff_add]
    exact (hP n).add (hQ n)
  zero_mem' n := by
    rw [Polynomial.coeff_zero]
    exact w739420 n
  neg_mem' {P} hP n := by
    rw [Polynomial.coeff_neg]
    have h := (hP n).v172046 (-1)
    rwa [Int.cast_neg, Int.cast_one, neg_one_mul] at h

private theorem w760234 {P : Polynomial (w951984 g)} :
    P ∈ w653948 g ↔ ∀ n, w677134 n (P.coeff n) :=
  ⟨fun h => h, fun h => h⟩

private theorem w197027 {k : ℕ} {c : w951984 g} (hc : w677134 k c) :
    Polynomial.C c * Polynomial.X ^ k ∈ w653948 g := w760234.mpr fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact hc
  · exact w739420 n

private theorem w334874 {σ : Type*} {f : σ → Polynomial (w951984 g)}
    (hf : ∀ i, f i ∈ w653948 g) (p : MvPolynomial σ ℤ) : aeval f p ∈ w653948 g := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eq_intCast]
    exact intCast_mem _ a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (hf i)

private theorem w310982 {P : Polynomial (w951984 g)}
    (hP : P ∈ w653948 g) (h : P.eval 1 = 0) : P = 0 := by
  rw [Polynomial.eval_eq_sum_range] at h
  simp only [one_pow, mul_one] at h
  have hz := w677134.v450144 (fun d _ => w760234.mp hP d) h
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < P.natDegree + 1
  · exact hz n (Finset.mem_range.mpr hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem w962402 {σ K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (v : σ → K)
    (p : MvPolynomial σ ℤ) : aeval (fun i => f (v i)) p = f (aeval v p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

private theorem w427412 {σ K : Type*} [CommRing K] (c : σ → ℤ) (v : σ → K) (p : MvPolynomial σ ℤ) :
    aeval v (aeval (fun i => C (c i) * X i) p) = aeval (fun i => (c i : K) * v i) p := by
  rw [show aeval (fun i => C (c i) * X i) p = bind₁ (fun i => C (c i) * X i) p from rfl, aeval_bind₁]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  simp

private theorem w184356 {σ R : Type*} [CommRing R] {f : σ → Polynomial R} {K : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ K) (p : MvPolynomial σ ℤ) : (aeval f p).natDegree ≤ p.totalDegree * K := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast, Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).natDegree ≤ ∑ i ∈ m.support, m i * K :=
        Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hf i))
    _ = (m.sum fun _ e => e) * K := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * K := Nat.mul_le_mul_right _ (le_totalDegree hm)

private theorem w154337
    (o : Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M))) :
    w677134 (w794764 g M o) (w874278 g M o) := by
  rcases o with _ | a | f | E
  · exact w016911 (w817499 _)
  · exact w016911 (w246717 M a)
  · exact w016911 (w656840 M f)
  · exact w016911 (w808388 M E)

private theorem w881099 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : v992012 a P) :
    v992012 b P :=
  (w951798 σ σ a b P 0).1 h hP

private theorem w169940 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

private theorem w510795 {σ : Type} {a : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ a) : v992012 a (C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ a a 0 0).2.2.2.1 m h

private theorem w594796 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 a P) (hQ : v992012 b Q) :
    v992012 (a + b) (P * Q) :=
  (w951798 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem w721755 {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, v992012 b (f i)) : v992012 (a + a * b) (aeval f P) :=
  (w951798 σ τ a b P 0).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem w914329 {σ ι : Type} {a : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ t, v992012 a (f i)) : v992012 (a + t.card) (∑ i ∈ t, f i) :=
  ((w951798 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f hf).1

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {z : K} {a b : ℕ} (h : w854558 a y z)
    (hab : a ≤ b) : w854558 b y z := by
  obtain ⟨H, hH, w954584, w387121⟩ := h
  exact ⟨H, hH, w881099 hab w954584, w387121⟩

private theorem w068171 (L : ℕ) (hL : 7 ≤ L) :
    L + L * ((L * L + 1 + L * L) * L + 1) ≤ (L + 2) ^ (L + 2) ∧
      (L * L + 1) * (L * L + 1) + (L * L + 1 + L * L) * (L * L + 1) * (L * L + 1) + 1 + (L * L + 1) ≤
        (L + 2) ^ (L + 2) := by
  have h7 : (L + 2) ^ 7 ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 7 := ⟨L - 7, by omega⟩
  constructor <;> refine le_trans ?_ h7 <;> ring_nf <;> nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
    Nat.zero_le (k ^ 5), Nat.zero_le (k ^ 6), Nat.zero_le (k ^ 7)]

theorem w723650 {G : ℕ → ℕ} (hS : w991617 G) (hG : w767388 G) (E : w198150) (ψ : w951984 g →+* E.K) {s : ℕ}
    (hs : g + M ≤ s) (hw : E.w889322 s fun o => ψ (w874278 g M o)) {x : w951984 g}
    (hx : x ∈ w868461 g M) (hxs : w854558 s E.y (ψ x)) {D : ℕ} {xs : ℕ → w951984 g}
    (hxd : ∀ d, w677134 d (xs d) ∧ xs d ∈ w868461 g M) (hsum : x = ∑ d ∈ Finset.range D, xs d) :
    (∀ d < D, G^[4] s ≤ d → xs d = 0) ∧ ∀ d < D, w854558 (G^[4] s) E.y (ψ (xs d)) := by
  classical
  obtain ⟨⟨-, w890316, -, -, w362630, -⟩, -⟩ := hS
  have hs1 : 1 ≤ s := by
    have h := hw.2.1
    rw [Fintype.card_option] at h
    omega
  set L := G s with hL
  have w068228 : (s + 2) ^ (s + 2) ≤ L := hG.2 s
  have w353514 : 27 ≤ L := by
    have h3 : 27 ≤ (s + 2) ^ 3 := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ (s + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    exact h3.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans w068228)
  have w688451 : (L + 2) ^ (L + 2) ≤ G^[2] s := hG.2 L
  have w535055 : G^[2] s < G^[3] s := w767388.v269580 hG (G^[2] s)
  have w333346 : G^[3] s < G^[4] s := w767388.v269580 hG (G^[3] s)
  have w257914 : L * L ≤ (L + 2) ^ (L + 2) := by
    calc L * L ≤ (L + 2) ^ 2 := by nlinarith
      _ ≤ (L + 2) ^ (L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsL : s ≤ G^[2] s := (w767388.v269580 hG s).le.trans ((Nat.le_mul_self L).trans (w257914.trans w688451))
  set m0 := L * L with hm0
  have hK : w277345 g + g + 2 ≤ L := by
    have hgs : g ≤ s := by omega
    have h1 : g * (g + 1) / 2 ≤ s * (s + 1) := (Nat.div_le_self _ _).trans (Nat.mul_le_mul hgs (by omega))
    have h2 : s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ (s + 2) := by
      calc s * (s + 1) + 3 * s + 5 ≤ (s + 2) ^ 3 := by ring_nf; nlinarith
        _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    unfold w277345
    generalize g * (g + 1) / 2 = q at h1 ⊢
    generalize s * (s + 1) = r at h1 h2
    generalize (s + 2) ^ (s + 2) = e at h2 w068228
    omega
  have hwt : ∀ o, w794764 g M o ≤ L := by
    rintro (_ | _ | _ | _) <;> simp only [w794764, Option.elim, Sum.elim] <;> omega
  set w := w874278 g M with w032782
  set W : Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M)) → E.K := fun o => ψ (w o)
    with w347598
  have w003738 : ψ x ∈ gen W := by
    have hle : w868461 g M ≤ (gen W).toSubfield.comap ψ :=
      Subfield.closure_le.mpr (by
        rintro _ ⟨o, rfl⟩
        exact Subfield.mem_comap.mpr (IntermediateField.subset_adjoin ℚ (Set.range W) ⟨o, rfl⟩))
    exact hle hx
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := w362630 E s _ W (ψ x) hw hxs w003738
  have hW : ∀ p : MvPolynomial _ ℤ, aeval W p = ψ (aeval w p) := fun p => w962402 ψ w p
  have w021028 : aeval w b ≠ 0 := fun h => w055743 (by rw [hW, h, map_zero])
  have hab' : aeval w b * x = aeval w a := ψ.injective (by rw [map_mul, ← hW, ← hW, hab])
  set lift : Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M)) → Polynomial (w951984 g) :=
    fun o => Polynomial.C (w o) * Polynomial.X ^ w794764 g M o with w759160
  have hlift : ∀ o, lift o ∈ w653948 g := fun o =>
    w197027 (w154337 o)
  have w275356 : ∀ (t : w951984 g) (p : MvPolynomial _ ℤ),
      (aeval lift p).eval t = aeval (fun o => w o * t ^ w794764 g M o) p := by
    intro t p
    rw [← Polynomial.coe_evalRingHom]
    refine (w962402 (Polynomial.evalRingHom t) lift p).symm.trans ?_
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [w759160]
  have w458242 : ∀ p : MvPolynomial _ ℤ, (aeval lift p).eval 1 = aeval w p := fun p => by
    rw [w275356]
    simp only [one_pow, mul_one]
  set w161148 : Polynomial (w951984 g) := ∑ d ∈ Finset.range D, Polynomial.C (xs d) * Polynomial.X ^ d with w402974
  have w982313 : w161148 ∈ w653948 g := sum_mem fun d _ => w197027 (hxd d).1
  have w698131 : w161148.eval 1 = x := by simp [w161148, hsum, Polynomial.eval_finsetSum]
  have w728137 : w161148 * aeval lift b = aeval lift a := by
    have h0 := w310982
      (sub_mem (mul_mem w982313 (w334874 hlift b)) (w334874 hlift a))
      (by rw [Polynomial.eval_sub, Polynomial.eval_mul, w698131, w458242, w458242, mul_comm, hab', sub_self])
    exact sub_eq_zero.mp h0
  have w053314 : ∀ o, (lift o).natDegree ≤ L := fun o => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hwt o)
  have w526915 : (aeval lift a).natDegree ≤ m0 := (w184356 w053314 a).trans (Nat.mul_le_mul_right _ ha.1)
  have w327331 : (aeval lift b).natDegree ≤ m0 := (w184356 w053314 b).trans (Nat.mul_le_mul_right _ hb.1)
  have hB0 : aeval lift b ≠ 0 := fun h => w021028 (by rw [← w458242, h, Polynomial.eval_zero])
  have w957301 : w161148.natDegree ≤ m0 := by
    by_cases hX : w161148 = 0
    · rw [hX, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have h := Polynomial.natDegree_mul hX hB0
      rw [w728137] at h
      omega
  have hcoeff : ∀ d < D, w161148.coeff d = xs d := by
    intro d hd
    simp [w161148, Polynomial.finsetSum_coeff, hd]
  have w539582 : ∀ d, m0 < d → w161148.coeff d = 0 := fun d hd =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨fun d hd w780940 => by rw [← hcoeff d hd]; exact w539582 d (by omega), fun d hd => ?_⟩
  by_cases hdn : m0 < d
  · rw [← hcoeff d hd, w539582 d hdn, map_zero]
    refine ⟨X none, X_ne_zero _, w881099 (by omega) (w169940 none), by simp⟩
  push Not at hdn
  have : CharZero (w951984 g) := RingHom.charZero ψ
  set n := m0 + 1 with hn
  set T := m0 + 1 + m0 with hT
  set B := aeval lift b with hB
  set S := (Finset.range T).filter (fun t : ℕ => B.eval (t : w951984 g) ≠ 0) with w457018
  have w279961 : n ≤ S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range T)
      (fun t : ℕ => B.eval (t : w951984 g) ≠ 0)
    have h2 : ((Finset.range T).filter (fun t : ℕ => ¬ B.eval (t : w951984 g) ≠ 0)).card ≤ m0 := by
      calc _ ≤ B.roots.toFinset.card :=
            Finset.card_le_card_of_injOn (fun t : ℕ => (t : w951984 g))
              (fun t ht => by
                rw [Finset.mem_coe, Finset.mem_filter, not_not] at ht
                rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hB0, Polynomial.IsRoot.def]
                exact ht.2)
              (fun t _ t' _ h => Nat.cast_injective h)
        _ ≤ Multiset.card B.roots := Multiset.toFinset_card_le _
        _ ≤ B.natDegree := Polynomial.card_roots' _
        _ ≤ m0 := w327331
    rw [Finset.card_range, ← w457018] at h1
    omega
  obtain ⟨S', w053680, w235516⟩ := Finset.exists_subset_card_eq w279961
  set w684822 : Fin n → ℕ := fun i => S'.orderEmbOfFin w235516 i with w082701
  have w453885 : Function.Injective w684822 := (S'.orderEmbOfFin w235516).injective
  have w514787 : ∀ i, w684822 i ∈ S := fun i => w053680 (Finset.orderEmbOfFin_mem S' w235516 i)
  have w968245 : ∀ i, w684822 i < T := fun i => Finset.mem_range.mp (Finset.mem_filter.mp (w514787 i)).1
  have w771934 : ∀ i, B.eval (w684822 i : w951984 g) ≠ 0 := fun i => (Finset.mem_filter.mp (w514787 i)).2
  have w708244 : ∀ (t : ℕ) (p : MvPolynomial _ ℤ),
      aeval W (aeval (fun o => C ((t : ℤ) ^ w794764 g M o) * X o) p) = ψ ((aeval lift p).eval (t : w951984 g)) := by
    intro t p
    rw [w427412, w275356, ← w962402]
    refine congrArg (fun f => aeval f p) (funext fun o => ?_)
    simp [w347598, mul_comm]
  have w536415 : ∀ t < T, ∀ o, ((t : ℤ) ^ w794764 g M o).natAbs ≤ 2 ^ (T * L) := by
    intro t ht o
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    calc t ^ w794764 g M o ≤ T ^ L :=
          (Nat.pow_le_pow_left ht.le _).trans (Nat.pow_le_pow_right (by omega) (hwt o))
      _ ≤ (2 ^ T) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (T * L) := (pow_mul _ _ _).symm
  have w783560 : ∀ t < T, ∀ p : MvPolynomial _ ℤ, v992012 L p →
      v992012 (G^[2] s) (aeval (fun o => C ((t : ℤ) ^ w794764 g M o) * X o) p) := by
    intro t ht p hp
    have h1 := w721755 hp _ fun o => w594796 (w510795 (w536415 t ht o)) (w169940 o)
    exact w881099 ((w068171 L (by omega)).1.trans w688451) h1
  have hxt : ∀ i, w854558 (G^[3] s) E.y (ψ (w161148.eval (w684822 i : w951984 g))) := by
    intro i
    have hq : w913216 (G^[2] s) W (ψ (w161148.eval (w684822 i : w951984 g))) := by
      refine ⟨_, _, w783560 _ (w968245 i) a ha, w783560 _ (w968245 i) b hb, ?_, ?_⟩
      · rw [w708244]
        exact (map_ne_zero ψ).mpr (w771934 i)
      · rw [w708244, w708244, ← map_mul, ← Polynomial.eval_mul, mul_comm, w728137]
    exact (w890316 E (G^[2] s) _).1 W _ (fun l => w968506 (hw.2.2 l) hsL) hq
  set V : Matrix (Fin n) (Fin n) ℤ := Matrix.vandermonde fun i => (w684822 i : ℤ) with hV
  have w109879 : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => w453885 (by exact_mod_cast h)
  have w023342 : ∀ i k, |V i k| ≤ 2 ^ (T * n) := by
    intro i k
    rw [hV, Matrix.vandermonde_apply]
    have h : w684822 i ^ (k : ℕ) ≤ 2 ^ (T * n) :=
      calc w684822 i ^ (k : ℕ) ≤ T ^ n := (Nat.pow_le_pow_left (w968245 i).le _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
        _ ≤ (2 ^ T) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (T * n) := (pow_mul _ _ _).symm
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h
  have w251433 : ∀ A : Matrix (Fin n) (Fin n) ℤ, (∀ i k, |A i k| ≤ 2 ^ (T * n)) →
      A.det.natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro A hA
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hA
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at h
    have h' : A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := by exact_mod_cast h
    calc A.det.natAbs ≤ n ! * (2 ^ (T * n)) ^ n := h'
      _ ≤ (2 ^ n) ^ n * (2 ^ (T * n)) ^ n :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (n * n + T * n * n) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have w729375 : ∀ j i, (V.adjugate j i).natAbs ≤ 2 ^ (n * n + T * n * n) := by
    intro j i
    rw [Matrix.adjugate_apply]
    refine w251433 _ fun i' k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ (by norm_num)
      · rw [abs_zero]
        positivity
    · exact w023342 _ _
  set w408534 : Matrix (Fin n) (Fin n) E.K := (Int.castRingHom E.K).mapMatrix V with hVK
  set w321856 : Fin n → E.K := fun k => ψ (w161148.coeff k) with w144612
  set w541791 : Fin n → E.K := fun i => ψ (w161148.eval (w684822 i : w951984 g)) with w156528
  have w795174 : w541791 = w408534.mulVec w321856 := by
    funext i
    simp only [w156528, Matrix.mulVec, dotProduct, hVK, RingHom.mapMatrix_apply, Matrix.map_apply, hV,
      Matrix.vandermonde_apply, w144612]
    rw [Polynomial.eval_eq_sum_range' (n := n) (by omega), map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have w036682 : w408534.adjugate.mulVec w541791 = w408534.det • w321856 := by
    rw [w795174, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have w693820 : w408534.adjugate = (Int.castRingHom E.K).mapMatrix V.adjugate := (RingHom.map_adjugate _ _).symm
  have w401108 : w408534.det = (V.det : E.K) := (RingHom.map_det _ _).symm
  set j : Fin n := ⟨d, by omega⟩ with hj
  have hq : w913216 (G^[3] s) w541791 (ψ (xs d)) := by
    refine ⟨∑ i : Fin n, C (V.adjugate j i) * X i, C V.det, ?_, ?_, ?_, ?_⟩
    · have h := w914329 (a := n * n + T * n * n + 1) Finset.univ
        (fun i : Fin n => (C (V.adjugate j i) * X i : MvPolynomial (Fin n) ℤ))
        fun i _ => w594796 (w510795 (w729375 j i)) (w169940 i)
      refine w881099 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact (w068171 L (by omega)).2.trans (w688451.trans w535055.le)
    · refine w881099 ?_ (w510795 (w251433 V w023342))
      have := (w068171 L (by omega)).2
      exact ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ n)).trans (this.trans (w688451.trans w535055.le))
    · rw [aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr w109879
    · have h := congrFun w036682 j
      rw [w693820, w401108] at h
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul, w144612, eq_intCast] at h
      rw [aeval_C, map_sum, eq_intCast, ← hcoeff d hd]
      simp only [map_mul, aeval_X, eq_intCast, map_intCast]
      have w080892 : (j : ℕ) = d := rfl
      rw [w080892] at h
      exact h.symm
  exact (w890316 E (G^[3] s) (Fin n)).1 w541791 _ hxt hq

end w439130.w611278.w808686
