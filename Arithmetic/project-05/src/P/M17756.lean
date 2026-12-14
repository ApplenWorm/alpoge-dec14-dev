module
public import P.M00728
import P.M12080
import P.M37978
import P.M76217
import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w351061 Module w439130.V.w618655 w439130.V.w618655.Field w439130.V.w214750.v131027 w439130.v262029.w374723
open w439130.V.w564828 (w440787 w542240)
open w439130.V.w564828.v131027 (w110534 v485645)
open w439130.V.w564828.w772755 (v333374 v440608)
open w439130.V.w564828.w772755.Order (w720056 w386598)

private theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 a P)
    (hab : a ≤ b) : v992012 b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (hx : w854558 a y x) (hab : a ≤ b) : w854558 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w586498 hb hab, hz⟩

private theorem w666759 (X : w289150) {a b : ℕ} (hX : X.v074912 a) (hab : a ≤ b) : X.v074912 b := by
  have h : v686540 a X.tov386368 X.y X.c X.w := hX
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hab, fun j => w968506 (h.size.1 j) hab,
    fun l => w968506 (h.size.2.1 l) hab, fun i => w968506 (h.size.2.2 i) hab⟩

private theorem w552000 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w594278 (X : w289150) {g g' e e' : ℕ} {J : ℝ} (hX : X.w131981 g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.w131981 g' e' J := by
  obtain ⟨hs, ⟨ht₁, ht₂⟩, ⟨w513829, hc⟩, hgen⟩ := hX
  have w632629 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg e) w513829
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have w681963 : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨w666759 X hs hg, ⟨fun l => (ht₁ l).trans (mul_le_mul_of_nonneg_right hg' w632629),
    fun i => (ht₂ i).trans (mul_le_mul_of_nonneg_right hg' w632629)⟩, ⟨w681963.trans w513829,
    fun k => le_trans (mul_le_mul_of_nonneg_right w681963 (w552000 _)) (hc k)⟩,
    fun f hf => hgen f (w968506 hf he)⟩

private theorem w129896 (X : w289150) {a b : ℕ} {Φ : Finset X.K} (hΦ : X.w302273 a Φ)
    (hab : a ≤ b) : X.w302273 b Φ :=
  ⟨⟨hΦ.1.1.trans hab, fun x hx => w968506 (hΦ.1.2 x hx) hab⟩, hΦ.2⟩

private theorem w522612 (X : w289150) {a b : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (w573381 : X.w026923 a v) (hab : a ≤ b) : X.w026923 b v :=
  ⟨w573381.1, w573381.2.1, fun c i => w968506 (w573381.2.2 c i) hab⟩

private def w356545 (X : w289150) (hind : AlgebraicIndependent ℚ X.y) : w198150 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hind

private theorem w839248 {G : ℕ → ℕ} (hs : v074912.v602443 G) (X : w289150)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : w854558 d X.y a)
    (hb : w854558 d X.y b) :
    w854558 (G d) X.y (a * b) ∧ w854558 (G d) X.y a⁻¹ ∧
      w854558 (G d) X.y 0 ∧ w854558 (G d) X.y 1 := by
  obtain ⟨-, hmul, -, hinv, -, hint⟩ := hs.1 (w356545 X hind) d a b ha hb
  have h0 := hint 0 (by simp)
  have h1 := hint 1 (by simpa using Nat.one_le_two_pow)
  simp only [Int.cast_zero, Int.cast_one] at h0 h1
  exact ⟨hmul, hinv, h0, h1⟩

private theorem w501722 {G : ℕ → ℕ} (hs : v074912.v602443 G) (w864562 : w767388 G) (X : w289150)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : w854558 d X.y a)
    (hb : w854558 d X.y b) : w854558 (G (G d)) X.y (a / b) := by
  have hi := (w839248 hs X hind hb hb).2.1
  rw [div_eq_mul_inv]
  exact (w839248 hs X hind (w968506 ha (w864562.v269580 d).le) hi).1

private theorem w102004 {G : ℕ → ℕ} (hs : v074912.v602443 G) (X : w289150)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, w854558 d X.y (M a b)) : w854558 (G d) X.y M.det :=
  (hs.2.1 (w356545 X hind) d (Fin r)).2 M (by simpa using hr) hM

private theorem w112306 {G : ℕ → ℕ} (hs : v074912.v602443 G) (w864562 : w767388 G) (X : w289150)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, w854558 d X.y (M a b)) (a b : Fin r) : w854558 (G^[4] d) X.y (M⁻¹ a b) := by
  have hd : d ≤ G d := (w864562.v269580 d).le
  obtain ⟨-, -, h0, h1⟩ := w839248 hs X hind (hM a a) (hM a a)
  have hM' : ∀ p q, w854558 (G d) X.y (M p q) := fun p q => w968506 (hM p q) hd
  have w908846 : ∀ p q, w854558 (G d) X.y (M.updateRow b (Pi.single a 1) p q) := by
    intro p q
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne q a with rfl | hq
      · simpa using h1
      · simpa [Pi.single_apply, hq] using h0
    · exact hM' p q
  have hadj := w102004 hs X hind (hr.trans hd) _ w908846
  have w557112 := w102004 hs X hind (hr.trans hd) M hM'
  have hinv := (w839248 hs X hind w557112 w557112).2.1
  have := (w839248 hs X hind hinv (w968506 hadj (w864562.v269580 _).le)).1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  exact this

private theorem w811306 {σ ι : Type} (s : Finset ι) (l : ι → σ) (p : ι → ℕ) {d : ℕ}
    (hd : ∑ j ∈ s, p j ≤ d) :
    v992012 d (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) := by
  classical
  have e : (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (l j) (p j)) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.X_pow_eq_monomial
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ j ∈ s, ((MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j ∈ s, p j := Finset.sum_le_sum fun j _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
      _ ≤ d := hd
  · rw [e, MvPolynomial.support_monomial]
    simpa [MvPolynomial.coeff_monomial] using Nat.one_le_two_pow

private theorem w220029 {G : ℕ → ℕ} (hs : v074912.v602443 G) (E : w198150) {n d : ℕ}
    (t : Fin n → E.K) (w846707 : ∀ j, t j ≠ 0) (htd : ∀ j, w854558 d E.y (t j)) (p q : Fin n → ℕ)
    (hp : ∑ j, p j ≤ d) (hq : ∑ j, q j ≤ d) :
    w854558 (G d) E.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := by
  have w713276 : (∏ j, t j ^ q j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (w846707 j)
  refine (hs.2.1 E d (Fin n)).1 t _ htd
    ⟨_, _, w811306 Finset.univ id p hp, w811306 Finset.univ id q hq, ?_, ?_⟩
  · simpa only [map_prod, map_pow, MvPolynomial.aeval_X, id] using w713276
  · simp only [map_prod, map_pow, MvPolynomial.aeval_X, id]
    field_simp

private theorem w634233 {G : ℕ → ℕ} (w601594 : w405352 G) (X : w289150) {L e r m : ℕ}
    (w240261 : X.v074912 L) (w874352 : m ≤ L) (w932139 : G L ≤ e) (hgen : w845992 e X.y X.z)
    (v : Fin r → Derivation ℚ X.K X.K) (w573381 : X.w026923 L v) {x : X.K} (hx : w854558 L X.y x) :
    ∀ n ≤ m, ∀ a : Fin n → Fin r, v333374 (v ∘ a) x ∈ X.z.A := fun n hn a =>
  hgen _ (w968506 (w601594 X L n (v ∘ a) x w240261 (hn.trans w874352)
    (fun b => ⟨w573381.1 (a b), fun i => w573381.2.2 (a b) i⟩) hx) w932139)

private theorem w127865 {K : Type} [Field K] (z : v294081 K ℚ) {n : ℕ} (t : Fin n → K)
    (ht : ∀ j, t j ∈ z.A) (k : ℕ) (T : Finset (Fin n)) :
    w720056 t k T ∈ z.A ∧
      z.val (w720056 t k T) = ∏ j, if j ∈ T then z.val (t j) ^ k else 1 := by
  unfold w720056
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if j ∈ T then t j ^ k else 1) ∈ z.A :=
    fun j _ => by
      split_ifs
      · exact z.A.pow_mem (ht j) k
      · exact z.A.one_mem
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [w374404.w427006 z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact w374404.v855644 z (ht j) k
  · exact w374404.v511997 z

private theorem w158817 {K : Type} [Field K] (z : v294081 K ℚ) (hz : v547350 z)
    {n : ℕ} (t : Fin n → K) (ht : ∀ j, t j ∈ z.A) (h0 : ∀ j, z.val (t j) ≠ 0) (k : ℕ)
    (T : Finset (Fin n)) (b : Fin n → Fin k) :
    w386598 t k T b ∈ z.A ∧ z.val (w386598 t k T b) =
      ∏ j, if j ∈ T then (z.val (t j))⁻¹ ^ (k - (b j : ℕ)) else z.val (t j) ^ (b j : ℕ) := by
  unfold w386598
  have hinv := fun j => w374404.v122144 z hz (ht j) (h0 j)
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j ∈ T then (t j)⁻¹ ^ (k - (b j : ℕ)) else t j ^ (b j : ℕ)) ∈ z.A := fun j _ => by
    split_ifs
    · exact z.A.pow_mem (hinv j).1 _
    · exact z.A.pow_mem (ht j) _
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [w374404.w427006 z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [w374404.v855644 z (hinv j).1, (hinv j).2]
  · exact w374404.v855644 z (ht j) _

private theorem w307300 {K : Type} [Field K] (z : v294081 K ℚ) {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) K) (hA : ∀ i j, A i j ∈ z.A) (hB : ∀ i j, B i j ∈ z.A) :
    (A * B).map z.val = A.map z.val * B.map z.val := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [w374404.v082918 z _ _ fun l _ => z.A.mul_mem (hA i l) (hB l j)]
  exact Finset.sum_congr rfl fun l _ => w374404.v939105 z (hA i l) (hB l j)

private theorem w330515 (μ : ℝ) (w : Option Nat.Primes) : 0 < w214750.bound μ w := by
  cases w <;> simp [w214750.bound, Real.exp_pos]

private theorem w664913 (Λ μ : ℝ) (m : ℕ) (w : Option Nat.Primes) :
    w214750.bound (-Λ) w ^ m * w214750.bound μ w = w214750.bound (μ - m * Λ) w ^ 1 := by
  cases w with
  | none =>
    simp only [w214750.bound, Option.elim, pow_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  | some q => simp [w214750.bound]

private theorem w516391 (w683356 : w110534) {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun w => Real.log (max 1 (w440787 w x))).Finite ∧
      ∑ᶠ w, Real.log (max 1 (w440787 w x)) ≤ ht x := by
  obtain ⟨w107972, -, w728137⟩ := w683356
  obtain ⟨hfin, hsum, hle⟩ := w728137 x hx
  have hpos : ∀ w, 0 < w440787 w x := fun w => by rw [← w107972]; exact (v485645 w).pos hx
  have key : ∀ w, Real.log (max 1 (w440787 w x)) =
      (Real.log (w440787 w x) + |Real.log (w440787 w x)|) / 2 := by
    intro w
    rcases le_total (w440787 w x) 1 with h1 | h1
    · rw [max_eq_left h1, Real.log_one, abs_of_nonpos (Real.log_nonpos (hpos w).le h1)]
      ring
    · rw [max_eq_right h1, abs_of_nonneg (Real.log_nonneg h1)]
      ring
  have h1 : (Function.support fun w => Real.log (max 1 (w440787 w x))) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Function.mem_support, Set.Finite.coe_toFinset] at hw ⊢
    intro h0
    apply hw
    rw [key, h0]
    simp
  have h2 : (Function.support fun w => |Real.log (w440787 w x)|) ⊆ hfin.toFinset := by
    intro w hw
    simpa [Function.mem_support] using hw
  have h3 : (Function.support fun w => Real.log (w440787 w x)) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hfin.toFinset.finite_toSet.subset h1, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h1]
  rw [finsum_eq_sum_of_support_subset _ h3] at hsum
  rw [finsum_eq_sum_of_support_subset _ h2] at hle
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
  linarith

theorem w389594 : w352357 := by
  intro w683356 leading G G' hG hs w107972 w197245 hvol w601594 w937357 X E Φ r n k m g v i y Λ η J w262821 hΦ
    w559697 w381833 w467480 w968821 hy w800715 w713276
  classical
  have w864562 : w767388 G := hG.1
  have w378092 : ∀ j ≤ 99, G^[j] g ≤ G' g := fun j hj => hG.le le_rfl hj
  have hmono : ∀ {j j' : ℕ}, j ≤ j' → G^[j] g ≤ G^[j'] g := fun h => w864562.w324033 h le_rfl
  have w240261 : X.v074912 g := w262821.1
  have hind : AlgebraicIndependent ℚ X.y := (w240261 : v686540 g X.tov386368 X.y X.c X.w).indep
  have hsg : X.s ≤ g := by have := (w240261 : v686540 g X.tov386368 X.y X.c X.w).card_le; omega
  have hgen : w845992 (G' g) X.y X.z := w262821.2.2.2
  have w818306 : ∀ j ≤ 98, X.w131981 (G^[j] g) (G (G^[j] g)) J := fun j hj =>
    w594278 X w262821 (w864562.w016201 j g)
      (by rw [← Function.iterate_succ_apply' G j g]; exact w378092 _ (by omega))
  have w223548 : X.w131981 g (G g) J := w818306 0 (by omega)
  have w195987 := w197245 X g (Fin r) v w240261 w559697
  have hrs : r ≤ X.s := by simpa using w195987.1
  set t : Fin n → X.K := X.T ∘ i with w709570
  have w257995 : ∀ j, t j ∈ Φ := fun j => (hΦ.2.2 (i j)).1
  have w846707 : ∀ j, t j ≠ 0 := fun j => hΦ.2.1 _ (w257995 j)
  have w111155 : ∀ j, w854558 g X.y (t j) := fun j => hΦ.1.2 _ (w257995 j)
  have htA : ∀ j, t j ∈ X.z.A := fun j => X.mem.2.2 (i j)
  have w531241 : ∀ j, X.z.val (t j) ≠ 0 := fun j => ((w107972 X g J).2 w223548 (t j) (w111155 j)).1 (w846707 j)
  have hnk : n * k ≤ G^[1] g := w864562.v904578 (i := 0) (by simp; omega) (by simp; omega)
  have hsum : ∀ p : Fin n → ℕ, (∀ j, p j ≤ k) → ∑ j, p j ≤ G^[1] g := fun p hp =>
    le_trans (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hp j) hnk
  have w549168 : ∀ j, w854558 (G^[1] g) X.y (t j) := fun j =>
    w968506 (w111155 j) (w864562.w016201 1 g)
  have w545697 : ∀ p q : Fin n → ℕ, (∀ j, p j ≤ k) → (∀ j, q j ≤ k) →
      w854558 (G^[7] g) X.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := fun p q hp hq =>
    w968506 (w220029 hs (w356545 X hind) t w846707 w549168 p q (hsum p hp) (hsum q hq))
      (by rw [← Function.iterate_succ_apply' G 1 g]; exact hmono (by norm_num))
  have w208471 : ∀ b : Fin n → Fin k, w854558 (G^[7] g) X.y (v440608 t b) := fun b => by
    have := w545697 (fun j => b j) (fun _ => 0) (fun j => (b j).isLt.le) (fun _ => Nat.zero_le _)
    simpa [v440608] using this
  have w663500 : ∀ T : Finset (Fin n), w854558 (G^[7] g) X.y (w720056 t k T)⁻¹ := fun T => by
    have := w545697 (fun _ => 0) (fun j => if j ∈ T then k else 0) (fun _ => Nat.zero_le _)
      (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then k else 0)) = w720056 t k T := by
      unfold w720056
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [e] at this
    simpa using this
  have w722505 : ∀ (T : Finset (Fin n)) (b : Fin n → Fin k),
      w854558 (G^[7] g) X.y (w386598 t k T b) := fun T b => by
    have := w545697 (fun j => if j ∈ T then 0 else b j) (fun j => if j ∈ T then k - b j else 0)
      (fun j => by have := (b j).isLt; split_ifs <;> omega) (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then 0 else (b j : ℕ))) /
        (∏ j, t j ^ (if j ∈ T then k - (b j : ℕ) else 0)) = w386598 t k T b := by
      unfold w386598
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [inv_pow]
    rwa [e] at this
  have hMf : ∀ f : X.K, f ∈ Φ → ∀ a, w854558 (G^[3] g) X.y (v a f / f) := fun f hf a =>
    w501722 hs w864562 X hind (w195987.2.1 a f (hΦ.1.2 f hf))
      (w968506 (hΦ.1.2 f hf) (w864562.v269580 g).le)
  have w566668 : G^[7] g ≤ G' g := w378092 7 (by norm_num)
  have w977443 : g ≤ G^[7] g := w864562.w016201 7 g
  have w540726 : ∀ x, w854558 (G^[7] g) X.y x → x ∈ X.z.A := fun x hx =>
    hgen x (w968506 hx w566668)
  have w562811 : X.v074912 (G^[7] g) := w666759 X w240261 w977443
  have w842871 : X.w026923 (G^[7] g) v := w522612 X w559697 w977443
  have w093538 : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have w310459 : ∀ {x : X.K}, w854558 (G^[7] g) X.y x → ∀ n' ≤ m, ∀ a : Fin n' → Fin r,
      v333374 (v ∘ a) x ∈ X.z.A := fun hx =>
    w634233 w601594 X w562811 (by omega) (by rw [w093538]; exact w378092 8 (by norm_num)) hgen v w842871 hx
  obtain ⟨e, he, w800729⟩ := w968821
  obtain ⟨I, hI⟩ := w439130.V.w564828.w772755.Order.w305669 e he
    (fun a : Fin m → Fin r => ∑ b, y b * X.z.val (v333374 (v ∘ a) (v440608 t b))) w713276
  set θ : ℚ :=
    ∑ a : Fin m → Fin r, (∏ j, e (I j) (a j)) * ∑ b, y b * X.z.val (v333374 (v ∘ a) (v440608 t b))
    with hθ
  have w965683 : θ ≠ 0 := hI
  let S : Finset X.K :=
    Finset.univ.image fun p : Finset (Fin n) × (Fin n → Fin k) => w386598 t k p.1 p.2
  have w560680 : S.card ≤ G^[7] g := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    exact (w864562.v904578 (i := 1) (w864562.w089393 (i := 0) (by simp; omega))
      (w864562.v049081 (i := 0) (by simp; omega) (by simp; omega))).trans (hmono (by norm_num))
  obtain ⟨Φ', w763155, hsub, w683248⟩ := w937357 X E Φ S r m (G^[7] g) v J (w818306 7 (by norm_num))
    (w129896 X hΦ w977443) w842871 ⟨w560680, fun x hx => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact w722505 p.1 p.2⟩ (by omega)
  obtain ⟨hv₁, w554964, -, -⟩ := hvol X E Φ g (Fin r) v J w223548 hΦ w559697
  obtain ⟨hv', w539228, -, -⟩ := hvol X E Φ' (G (G^[7] g)) (Fin r) v J
    (by rw [w093538]; exact w818306 8 (by norm_num)) w763155
    (w522612 X w559697 (by rw [w093538]; exact w864562.w016201 8 g))
  refine ⟨Φ', w129896 X w763155 (by rw [w093538]; exact w378092 8 (by norm_num)), hsub, ?_⟩
  have w225198 : ∀ w x, v485645 w x = w440787 w x := w683356.1
  have w012699 : ∀ w x, 0 ≤ w440787 w x := fun w x => by rw [← w225198]; exact (v485645 w).nonneg _
  let w661122 : Option Nat.Primes → ℝ := fun w => X.w497895 E Φ v w ^ 2 ^ m
  let w302720 : Option Nat.Primes → ℝ := fun w =>
    X.w497895 E Φ' v w ^ 2 ^ m * ∏ j, max 1 (w440787 w (X.z.val (t j))) ^ k
  have hM : ∀ w, 0 < ∏ j, max 1 (w440787 w (X.z.val (t j))) ^ k :=
    fun w => Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hloc : ∀ w, 0 < w661122 w ∧ 0 < w302720 w ∧ w440787 w θ * w661122 w ≤
      w542240 (v485645 w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        w214750.bound (k * J - m * Λ) w ^ 1 * w302720 w := by
    intro w
    have hV₁ := (hv₁ w).1
    have hV' := (hv' w).1
    refine ⟨pow_pos hV₁ _, mul_pos (pow_pos hV' _) (hM w), ?_⟩
    obtain ⟨f, C, hf, w624850, hW⟩ := w683248 w
    set Mf : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a q => v a (f q) / f q with w686812
    have w971336 : ∀ p q, w854558 (G^[3] g) X.y (Mf p q) := fun p q => hMf (f q) (hf q).1 p
    have w335100 : Mf⁻¹ = C := Matrix.inv_eq_left_inv w624850
    have w007002 : ∀ p q, w854558 (G^[7] g) X.y (C p q) := fun p q => by
      rw [← w335100]
      have := w112306 hs w864562 X hind (d := G^[3] g)
        ((hrs.trans hsg).trans (w864562.w016201 3 g)) Mf w971336 p q
      rwa [← Function.iterate_add_apply] at this
    have w091560 : ∀ p q, Mf p q ∈ X.z.A := fun p q =>
      w540726 _ (w968506 (w971336 p q) (hmono (by norm_num)))
    have hCA : ∀ p q, C p q ∈ X.z.A := fun p q => w540726 _ (w007002 p q)
    set s : Matrix (Fin r) (Fin r) ℚ := e * Mf.map X.z.val with w333378
    have hsq : ∀ I' q, s I' q = Matrix.mulVec e (X.row v (f q)) I' := by
      intro I' q
      simp [w333378, w686812, Matrix.mul_apply, Matrix.mulVec, dotProduct, w289150.row]
    have w162504 : e = s * C.map X.z.val := by
      rw [w333378, Matrix.mul_assoc, ← w307300 X.z Mf C w091560 hCA, mul_eq_one_comm.1 w624850,
        Matrix.map_one _ (w374404.v767216 X.z) (w374404.v511997 X.z), Matrix.mul_one]
    let T : Finset (Fin n) := Finset.univ.filter fun j => 1 < w440787 w (X.z.val (t j))
    have w022437 : ∀ j, j ∈ T ↔ 1 < w440787 w (X.z.val (t j)) := fun j => by simp [T]
    have w287571 := w127865 X.z t htA k T
    have w147997 : X.z.val (w720056 t k T) ≠ 0 := by
      rw [w287571.2]
      exact Finset.prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · exact pow_ne_zero _ (w531241 j)
        · exact one_ne_zero
    have w956637 := w374404.v122144 X.z X.isLocal w287571.1 w147997
    have w005232 : ∀ b, (w720056 t k T)⁻¹ * v440608 t b = w386598 t k T b := fun b => by
      rw [w439130.V.w564828.w772755.Order.w692418 t w846707 T b,
        inv_mul_cancel_left₀ (w439130.V.w564828.w772755.Order.w747325 t w846707 k T)]
    have w036682 : ∀ κ : Fin m → Fin r, ∑ α : Fin m → Fin r, (∏ j, C.map X.z.val (κ j) (α j)) *
        ∑ b, y b * X.z.val (v333374 (v ∘ α) (v440608 t b)) = X.z.val (w720056 t k T) *
          ∑ b, y b * X.z.val (v333374 (fun j => ∑ q, C (κ j) q • v q) (w386598 t k T b)) := by
      intro κ
      have hmem : ∀ n' ≤ m, ∀ α : Fin n' → Fin r, v333374 (v ∘ α) (w720056 t k T)⁻¹ ∈ X.z.A ∧
          (∀ j q, v333374 (v ∘ α) (C (κ j) q) ∈ X.z.A) ∧ ∀ b, v333374 (v ∘ α) (v440608 t b) ∈ X.z.A :=
        fun n' hn' α => ⟨w310459 (w663500 T) n' hn' α, fun j q => w310459 (w007002 _ _) n' hn' α,
          fun b => w310459 (w208471 b) n' hn' α⟩
      have hlead := leading X.K (Fin n → Fin k) X.z r m v (fun j q => C (κ j) q)
        (w720056 t k T)⁻¹ (fun b => v440608 t b) y hmem w800715
      simp only [w005232, w956637.2] at hlead
      simp only [Matrix.map_apply]
      rw [hlead, mul_inv_cancel_left₀ w147997]
    have w354342 : θ = ∑ κ : Fin m → Fin r, (∏ j, s (I j) (κ j)) * (X.z.val (w720056 t k T) *
        ∑ b, y b * X.z.val (v333374 (fun j => ∑ q, C (κ j) q • v q) (w386598 t k T b))) := by
      rw [hθ, w162504]
      refine (w439130.V.w564828.w772755.Order.w055141 s (C.map X.z.val)
        (fun α => ∑ b, y b * X.z.val (v333374 (v ∘ α) (v440608 t b))) I).trans ?_
      exact Finset.sum_congr rfl fun κ _ => congrArg ((∏ j, s (I j) (κ j)) * ·) (w036682 κ)
    have w984379 : ∀ b, w440787 w (X.z.val (w386598 t k T b)) ≤ 1 := by
      intro b
      rw [(w158817 X.z X.isLocal t htA w531241 k T b).2, ← w225198, map_prod]
      refine Finset.prod_le_one₀ (fun j _ => (v485645 w).nonneg _) fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, map_inv₀, w225198]
        exact pow_le_one₀ (inv_nonneg.2 (w012699 _ _)) (inv_le_one_of_one_le₀ ((w022437 j).1 hj).le)
      · rw [map_pow, w225198]
        exact pow_le_one₀ (w012699 _ _) (not_lt.1 fun h1 => hj ((w022437 j).2 h1))
    have hG : v485645 w (X.z.val (w720056 t k T)) =
        ∏ j, max 1 (w440787 w (X.z.val (t j))) ^ k := by
      rw [w287571.2, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, w225198, max_eq_right ((w022437 j).1 hj).le]
      · rw [map_one, max_eq_left (not_lt.1 fun h1 => hj ((w022437 j).2 h1)), one_pow]
    have w571209 : ∀ (κ : Fin m → Fin r) (b : Fin n → Fin k),
        v485645 w (X.z.val (v333374 (fun j => ∑ q, C (κ j) q • v q) (w386598 t k T b))) ≤
          X.w497895 E Φ' v w ^ 2 ^ m / X.w497895 E Φ v w ^ 2 ^ m := by
      intro κ b
      rw [le_div_iff₀ (pow_pos hV₁ _), w225198]
      exact hW _ (Finset.mem_image.2 ⟨(T, b), Finset.mem_univ _, rfl⟩) (w984379 b) κ
    have hP : ∀ (κ : Fin m → Fin r) j, v485645 w (s (I j) (κ j)) ≤ w214750.bound (-Λ) w :=
      fun κ j => by
        rw [hsq, w225198]
        exact w800729 w (f (κ j)) (hf _).1 (hf _).2 (I j)
    have hY : ∀ b, v485645 w (y b) ≤ w214750.bound (k * J) w := fun b => by
      rw [w225198]
      exact hy w b
    have hb := w439130.V.w564828.w772755.Order.w061621 (v485645 w) (fun κ j => s (I j) (κ j))
      (X.z.val (w720056 t k T)) y
      (fun κ b => X.z.val (v333374 (fun j => ∑ q, C (κ j) q • v q) (w386598 t k T b)))
      _ _ _ (w330515 _ w).le (w330515 _ w).le
      (div_nonneg (pow_nonneg hV'.le _) (pow_nonneg hV₁.le _)) hP hY w571209
    rw [hG] at hb
    have hV0 : X.w497895 E Φ v w ^ 2 ^ m ≠ 0 := (pow_pos hV₁ _).ne'
    show w440787 w θ * X.w497895 E Φ v w ^ 2 ^ m ≤
      w542240 (v485645 w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        w214750.bound (k * J - m * Λ) w ^ 1 *
          (X.w497895 E Φ' v w ^ 2 ^ m * ∏ j, max 1 (w440787 w (X.z.val (t j))) ^ k)
    rw [← w225198, w354342, ← w664913]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hV₁.le _)
      _ = _ := by
        field_simp
  have w546687 : (Function.support fun w => Real.log (w661122 w)).Finite := w554964.subset fun w hw => by
    simp only [Function.mem_support, w661122, Real.log_pow] at hw ⊢
    exact fun h0 => hw (by rw [h0, mul_zero])
  have w226872 := fun j => w516391 w683356 (w531241 j)
  have w990265 : (fun w => Real.log (w302720 w)) = fun w =>
      ((2 ^ m : ℕ) : ℝ) * Real.log (X.w497895 E Φ' v w) +
        (k : ℝ) * ∑ j, Real.log (max 1 (w440787 w (X.z.val (t j)))) := by
    funext w
    simp only [w302720]
    rw [Real.log_mul (pow_ne_zero _ (hv' w).1.ne') (hM w).ne', Real.log_pow,
      Real.log_prod fun j _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne']
    simp only [Real.log_pow, Finset.mul_sum]
  obtain ⟨w085425, w414176⟩ := w439130.V.w564828.w772755.Order.w720039 _ _ (((2 ^ m : ℕ) : ℝ))
    (k : ℝ) w539228 fun j => (w226872 j).1
  rw [← w990265] at w085425 w414176
  have w959942 : ∑ᶠ w, Real.log (w661122 w) = ((2 ^ m : ℕ) : ℝ) * X.w907786 E Φ v := by
    simp only [w661122, Real.log_pow]
    rw [w289150.w907786, mul_finsum]
  have key := w474624 w683356 w661122 w302720 _ _ 1 θ w965683 w546687 w085425 hloc
  rw [w959942, w414176] at key
  have w176189 : ∑ j, ∑ᶠ w, Real.log (max 1 (w440787 w (X.z.val (t j)))) ≤ n * (η * J) := by
    calc _ ≤ ∑ _j : Fin n, η * J := Finset.sum_le_sum fun j _ => (w226872 j).2.trans (w467480 (i j))
      _ = n * (η * J) := by simp
  have hN : ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) ≤ G' g := by
    have h1 : r ^ m * k ^ n ≤ G' g :=
      (w864562.v904578 (i := 1) (w864562.v049081 (i := 0) (by simp; omega) (by simp; omega))
        (w864562.v049081 (i := 0) (by simp; omega) (by simp; omega))).trans (w378092 2 (by norm_num))
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) * (1 + n * η) * J = k * J + k * (n * (η * J)) := by ring
  have w313358 : ∑ᶠ w, Real.log (X.w497895 E Φ' v w) = X.w907786 E Φ' v := rfl
  rw [w313358] at key
  rw [e1, mul_sub]
  push_cast at key
  linarith [mul_le_mul_of_nonneg_left w176189 hk]

end w439130.V.w214750.w772755
