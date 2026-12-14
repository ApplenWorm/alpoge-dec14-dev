module
public import P.M34407

@[expose] public section

namespace w439130.V.w618655.v074912
open MvPolynomial

variable {E : w198150} {G : ℕ → ℕ}

private theorem w968506 {g g' : ℕ} {x : E.K} (h : g ≤ g') (hx : w854558 g E.y x) :
    w854558 g' E.y x := by
  obtain ⟨H, hH, hb, hx⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem w701293 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    w854558 (g + 1) E.y (m : E.K) := by
  classical
  set H : MvPolynomial (Option E.τ) ℤ := X none - C m
  refine ⟨H, fun h => ?_, ⟨?_, ?_⟩, by simp [H]⟩
  · have := congrArg (fun p => p.coeff (Finsupp.single none 1)) h
    rw [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; omega)
  · calc ∑ a ∈ H.support, (H.coeff a).natAbs
        ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (H.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset ((support_sub _ _ _).trans ?_)
          rw [support_X, C_apply]
          exact Finset.union_subset (by simp) (support_monomial_subset.trans (by simp))
      _ = 1 + m.natAbs := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero)]
          rw [coeff_sub, coeff_sub, coeff_X, coeff_X, coeff_C, coeff_C]
          simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]
      _ ≤ 2 ^ (g + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := g); omega

section w175802

variable (hG : ∀ b, b ≤ G b) (hA : w353828 G) (h : ℕ)
include hG

private theorem w402494 {n m : ℕ} {x : E.K} (hnm : n ≤ m)
    (hx : w854558 (G^[n] h) E.y x) : w854558 (G^[m] h) E.y x :=
  w968506 (Function.monotone_iterate_of_id_le hG hnm h) hx

include hA

private theorem w129877 {n n' m : ℕ} {a b : E.K} (hn : n ≤ m) (hn' : n' ≤ m)
    (ha : w854558 (G^[n] h) E.y a) (hb : w854558 (G^[n'] h) E.y b) :
    w854558 (G^[m + 1] h) E.y (a + b) ∧ w854558 (G^[m + 1] h) E.y (a * b) := by
  have := hA E _ a b (w402494 hG h hn ha) (w402494 hG h hn' hb)
  rw [Function.iterate_succ_apply']
  exact ⟨this.1, this.2.1⟩

private theorem w634242 {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h0 : w854558 h E.y 0) (hf : ∀ i ∈ s, w854558 (G^[k] h) E.y (f i)) :
    w854558 (G^[k + s.card] h) E.y (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact w402494 hG h (Nat.zero_le _) h0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (w129877 hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).1

private theorem w907813 {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h1 : w854558 h E.y 1) (hf : ∀ i ∈ s, w854558 (G^[k] h) E.y (f i)) :
    w854558 (G^[k + s.card] h) E.y (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact w402494 hG h (Nat.zero_le _) h1
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, ← add_assoc]
    exact (w129877 hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).2

private theorem w722959 {ι : Type} {g : ℕ} (w : ι → E.K) {P : MvPolynomial ι ℤ}
    (hP : v992012 g P) (hw : ∀ l, w854558 h E.y (w l))
    (hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 h E.y (m : E.K)) :
    w854558 (G^[2 * g + 1 + 2 ^ g] h) E.y (aeval w P) := by
  have h1 : w854558 h E.y 1 := by exact_mod_cast hc 1 (by simp [Nat.one_le_two_pow])
  have hcard : P.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hP.2
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun d hd => Int.natAbs_pos.mpr (mem_support_iff.mp hd)
  rw [aeval_def, eval₂_eq]
  refine w402494 hG h (n := 2 * g + 1 + P.support.card) (by omega)
    (w634242 hG hA h _ _ (by exact_mod_cast hc 0 (by simp)) fun d hd => ?_)
  have w795580 : (d.sum fun _ e => e) ≤ g := (le_totalDegree hd).trans hP.1
  have hsupp : d.support.card ≤ g := by
    refine le_trans ?_ w795580
    rw [Finset.card_eq_sum_ones, Finsupp.sum]
    exact Finset.sum_le_sum fun l hl => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)
  have w462571 : ∀ l ∈ d.support, w854558 (G^[g] h) E.y (w l ^ d l) := fun l hl => by
    have hl : d l ≤ g := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans w795580
    simpa using w402494 hG h (by simpa using hl)
      (w907813 hG hA h (Finset.range (d l)) (fun _ => w l) (k := 0) h1
        fun _ _ => by simpa using hw l)
  have hcoeff : w854558 (G^[0] h) E.y (algebraMap ℤ E.K (P.coeff d)) := by
    simpa using hc _
      ((Finset.single_le_sum (fun a _ => Nat.zero_le (P.coeff a).natAbs) hd).trans hP.2)
  exact (w129877 hG hA h (m := 2 * g) (Nat.zero_le _) (by omega) hcoeff
    (w907813 hG hA h _ _ h1 w462571)).2

end w175802

private theorem w967015 {G' : ℕ → ℕ} (w513829 : v383889 1 G G') {g n : ℕ}
    (hn : n ≤ (g + 2) ^ (g + 2) + 1) : G^[n] g ≤ G' g := by
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (w513829.1.2 b)
  have hG : id ≤ G := fun b => by have := hlt b; simp only [id]; omega
  have w832365 : n ≤ G^[99] g := calc
    n ≤ G g + 1 := hn.trans (by have := w513829.1.2 g; omega)
    _ ≤ G^[2] g := by have := hlt (G g); simp only [Function.iterate_succ_apply',
        Function.iterate_zero_apply]; omega
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hG (by norm_num) g
  exact (Function.monotone_iterate_of_id_le hG w832365 g).trans (w513829.2 g)

private theorem w021947 {g n : ℕ} (hn : n ≤ (g + 2) ^ g) :
    2 * g + 3 + n ≤ (g + 2) ^ (g + 2) := by
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have h2 : (g + 2) ^ g * (2 * g + 4) ≤ (g + 2) ^ g * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  rw [pow_add]
  nlinarith

theorem w856862 : w935471 := by
  intro G G' w513829 hA E g ι
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (w513829.1.2 b)
  have hG : ∀ b, b ≤ G b := fun b => by have := hlt b; omega
  have hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (G g) E.y (m : E.K) := fun m hm =>
    w968506 (by have := hlt g; omega) (w701293 hm)
  have hlift : ∀ x : E.K, w854558 g E.y x → w854558 (G^[0] (G g)) E.y x :=
    fun x hx => w968506 (hG g) hx
  have hfin : ∀ (n : ℕ) (x : E.K), n + 1 ≤ (g + 2) ^ (g + 2) + 1 →
      w854558 (G^[n] (G g)) E.y x → w854558 (G' g) E.y x := fun n x hn hx =>
    w968506 (by rw [← Function.iterate_succ_apply]; exact w967015 w513829 hn) hx
  have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  refine ⟨fun w x hw ⟨a, b, ha, hb, w055743, hx⟩ => ?_, fun M hcard hM => ?_⟩
  · have hva := w722959 hG hA (G g) w ha (fun l => hlift _ (hw l)) hc
    have hvb := w722959 hG hA (G g) w hb (fun l => hlift _ (hw l)) hc
    have hinv : w854558 (G^[2 * g + 1 + 2 ^ g + 1] (G g)) E.y (aeval w b)⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (hA E _ _ _ hvb hvb).2.2.2.1
    have hx' : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact eq_div_of_mul_eq w055743 (by rw [mul_comm, hx])
    rw [hx']
    refine hfin _ _ ?_ (w129877 hG hA (G g) (Nat.le_succ _) le_rfl hva hinv).2
    have := w021947 (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) g)
    omega
  · have w728137 : ∀ σ : Equiv.Perm ι, w854558 (G^[g] (G g)) E.y (∏ i, M (σ i) i) := fun σ =>
      w402494 hG (G g) (by simpa using hcard)
        (w907813 hG hA (G g) _ _ (k := 0) (by exact_mod_cast hc 1 (by simp [hp]))
          fun i _ => hlift _ (hM _ _))
    have w997474 : ∀ σ : Equiv.Perm ι, w854558 (G^[0] (G g)) E.y ((σ.sign : ℤ) : E.K) :=
      fun σ => hc _ (by simp [hp])
    rw [Matrix.det_apply']
    have hfac : (Fintype.card ι).factorial ≤ (g + 2) ^ g :=
      (Nat.factorial_le hcard).trans
        ((Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) g))
    refine hfin (g + 1 + (Fintype.card ι).factorial) _ ?_ ?_
    · have := w021947 hfac
      omega
    · simpa [Fintype.card_perm] using w634242 hG hA (G g) Finset.univ _
        (by exact_mod_cast hc 0 (by simp)) fun σ _ =>
          (w129877 hG hA (G g) (Nat.zero_le g) le_rfl (w997474 σ) (w728137 σ)).2

end w439130.V.w618655.v074912
