module
public import P.M63776
import P.M35996
import P.M06258

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v518328
open MvPolynomial w439130.V.w618655
open Fintype (card)

private theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w450958.w586498 h hb, he⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 0 :=
  ⟨X none, X_ne_zero _, w450958.w721313 _, by simp⟩

private theorem w409677 {K : Type} [Field K] [CharZero K] {P : Polynomial K} {x : K} (hP : P ≠ 0)
    (hx : P.eval x = 0) : ∃ n, (Polynomial.derivative^[n] P).eval x = 0 ∧
      (Polynomial.derivative (Polynomial.derivative^[n] P)).eval x ≠ 0 := by
  have hm : 0 < P.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hP).2 hx
  obtain ⟨n, hn⟩ : ∃ n, P.rootMultiplicity x = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  refine ⟨n, Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  have h := Polynomial.eval_iterate_derivative_rootMultiplicity (p := P) (t := x)
  have h0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hP
  rw [hn, Function.iterate_succ_apply'] at h
  rw [hn] at h0
  rw [h, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h0

private theorem w731213 {G : ℕ → ℕ} (hG : w767388 G) (hA : v074912.w353828 G) (E : w198150) {g : ℕ}
    {P : Polynomial E.K} (hd : P.natDegree ≤ g) (hc : ∀ j, w854558 g E.y (P.coeff j)) (n k : ℕ) :
    w854558 (G^[3] g) E.y ((Polynomial.derivative^[n] P).coeff k) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul]
  by_cases hk : k + n ≤ g
  · have hc₁ : w854558 (G g) E.y (P.coeff (k + n)) := w968506 (hG.w016201 1 g) (hc _)
    have hc₂ : w854558 (G (G g)) E.y (P.coeff (k + n)) := w968506 (hG.w016201 2 g) (hc _)
    have hb : (((k + n).descFactorial n : ℕ) : ℤ).natAbs ≤ 2 ^ G g := by
      rw [Int.natAbs_natCast]
      calc (k + n).descFactorial n ≤ (k + n) ^ n := Nat.descFactorial_le_pow _ _
        _ ≤ (g + 2) ^ (g + 2) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ 2 ^ G g := Nat.lt_two_pow_self.le
    have h₁ := (hA E (G g) _ _ hc₁ hc₁).2.2.2.2.2 _ hb
    have h₂ := (hA E (G (G g)) _ _ h₁ hc₂).2.1
    rw [Int.cast_natCast] at h₂
    exact h₂
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact w968506 (by have := hG.w877084 3 g; omega) (w568469 _)

private abbrev v286256 (τ : Type) (g : ℕ) : Type := τ ⊕ (Fin (g + 1) ⊕ Unit)

private def w812800 {τ : Type} {g : ℕ} (k : Fin (g + 1)) (o : Option τ) : v286256 τ g :=
  o.elim (Sum.inr (Sum.inl k)) Sum.inl

private def equations {τ : Type} (g : ℕ) (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) :
    v286256 τ g → MvPolynomial (v286256 τ g) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (w812800 k) (R k))
    fun _ => ∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ))

private theorem w981588 {σ ι : Type} (f : σ → ι) (p : MvPolynomial σ ℤ) {l : ι}
    (hl : ∀ s, f s ≠ l) : pderiv l (rename f p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (vars_rename f p h)
  exact hl s hs

private theorem w828033 {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] {g : ℕ} (y : τ → K)
    (R : Fin (g + 1) → MvPolynomial (Option τ) ℤ) (Q : Polynomial K) (x : K) (pt : v286256 τ g → K)
    (hpy : ∀ t, pt (Sum.inl t) = y t) (hpq : ∀ k, pt (Sum.inr (Sum.inl k)) = Q.coeff k)
    (hpx : pt (Sum.inr (Sum.inr ())) = x) (w308868 : Q.natDegree < g + 1) (hQ : Q.eval x = 0)
    (hQ' : (Polynomial.derivative Q).eval x ≠ 0)
    (w221876 : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (R k) = 0)
    (hR1 : ∀ k : Fin (g + 1), aeval (fun o : Option τ => o.elim (Q.coeff k) y) (pderiv none (R k)) ≠ 0) :
    w991101 (Finset.univ.map Function.Embedding.inl) (equations g R) pt := by
  classical
  have hcomp : ∀ k, pt ∘ w812800 k = fun o : Option τ => o.elim (Q.coeff k) y := fun k => by
    funext o; cases o <;> simp [w812800, hpq, hpy]
  have hinj : ∀ k : Fin (g + 1), Function.Injective (w812800 (τ := τ) k) := fun k a b h => by
    cases a <;> cases b <;> simp_all [w812800]
  have hsum : aeval pt (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) :
      MvPolynomial (v286256 τ g) ℤ) = Q.eval x := by
    rw [Polynomial.eval_eq_sum_range' w308868, ← Fin.sum_univ_eq_sum_range]
    simp [hpq, hpx]
  have w197245 : aeval pt (pderiv (Sum.inr (Sum.inr ())) (∑ k : Fin (g + 1), X (Sum.inr (Sum.inl k)) *
      X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (v286256 τ g) ℤ)) = (Polynomial.derivative Q).eval x := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) _ w308868, ← Fin.sum_univ_eq_sum_range]
    simp [Derivation.leibniz, Derivation.leibniz_pow, hpq, hpx]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨fun i hi => ?_, fun v w573381 hd => ?_⟩
  · rcases i with t | k | u
    · exact absurd (by simp) hi
    · simp only [equations, Sum.elim_inr, Sum.elim_inl, aeval_rename, hcomp]
      exact w221876 k
    · simp only [equations, Sum.elim_inr]
      rw [hsum]
      exact hQ
  · have hT : ∀ t, v (Sum.inl t) = 0 := fun t => w573381 _ (by simp)
    have hc : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
      intro k
      have h := hd (Sum.inr (Sum.inl k)) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl k))] at h
      · simp only [equations, Sum.elim_inr, Sum.elim_inl] at h
        rw [show (Sum.inr (Sum.inl k) : v286256 τ g) = w812800 k none from rfl, pderiv_rename (hinj k),
          aeval_rename, hcomp] at h
        exact (mul_eq_zero.1 h).resolve_right (hR1 k)
      · intro l _ hl
        rcases l with t | k' | u
        · simp [hT t]
        · have hk : k' ≠ k := fun h => hl (by rw [h])
          simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [w981588 _ _ fun s => by cases s <;> simp [w812800, Ne.symm hk], map_zero, mul_zero]
        · simp only [equations, Sum.elim_inr, Sum.elim_inl]
          rw [w981588 _ _ fun s => by cases s <;> simp [w812800], map_zero, mul_zero]
      · simp
    have hx : v (Sum.inr (Sum.inr ())) = 0 := by
      have h := hd (Sum.inr (Sum.inr ())) (by simp)
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr ()))] at h
      · simp only [equations, Sum.elim_inr] at h
        rw [w197245] at h
        exact (mul_eq_zero.1 h).resolve_right hQ'
      · intro l _ hl
        rcases l with t | k | u
        · simp [hT t]
        · simp [hc k]
        · exact absurd rfl hl
      · simp
    funext l
    rcases l with t | k | u
    · exact hT t
    · exact hc k
    · exact hx

private theorem w714512 {K τ β : Type} [CommRing K] [Fintype τ] {a : ℕ} (p : τ ⊕ β → K) (x : K)
    (h : w854558 a (fun t : (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) => p t) x) :
    w854558 a (p ∘ Sum.inl) x := by
  classical
  obtain ⟨H, hH, hb, he⟩ := h
  let e : τ ≃ (Finset.univ.map Function.Embedding.inl : Finset (τ ⊕ β)) :=
    Equiv.ofBijective (fun t => ⟨Sum.inl t, by simp⟩) ⟨fun a b h => by simpa using h, fun ⟨i, hi⟩ => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hi
      exact ⟨t, rfl⟩⟩
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH ?_, w450958.w903527 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    have hf : ((fun o : Option τ => o.elim x (p ∘ Sum.inl)) ∘ Option.map e.symm) =
        fun o => o.elim x fun t => p t := by
      funext o
      cases o with
      | none => rfl
      | some t => exact congrArg p (congrArg Subtype.val (e.apply_symm_apply t))
    rw [hf]
    exact he

theorem w575562 : w082989 := by
  intro G G' hL hS E g P x hτ hP hd hc hx
  classical
  obtain ⟨hA, -, -, -, -, -, w925393, -, -, w553300, -, -⟩ := hS
  have hG : w767388 G := hL.1
  obtain ⟨n, hQ, hQ'⟩ := w409677 hP hx
  have w308868 : (Polynomial.derivative^[n] P).natDegree < g + 1 := by
    have := Polynomial.natDegree_iterate_derivative P n
    omega
  have hq := w731213 hG hA E hd hc n
  generalize Polynomial.derivative^[n] P = Q at hQ hQ' w308868 hq
  choose R hRb w221876 hR1 using fun k : Fin (g + 1) => w925393 E _ _ (hq k)
  have h4 : ∀ b, G (G^[3] b) = G^[4] b := fun b => (Function.iterate_succ_apply' G 3 b).symm
  have hcard : card (v286256 E.τ g) ≤ G^[4] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.w877084 1 g
    have h2 := hG.up (hG.v707039 h1 h1) (show 2 ≤ 4 by norm_num)
    simp only [v286256, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  have w700477 : ∀ i ∉ (Finset.univ.map Function.Embedding.inl : Finset (v286256 E.τ g)),
      v992012 (G^[4] g) (equations g R i) := by
    intro i hi
    rcases i with t | k | u
    · exact absurd (by simp) hi
    · exact w450958.w903527 (w450958.w586498 (h4 g).le (hRb k)) _
    · have w220495 : ∀ k ∈ (Finset.univ : Finset (Fin (g + 1))), v992012 (g + 1)
          (X (Sum.inr (Sum.inl k)) * X (Sum.inr (Sum.inr ())) ^ (k : ℕ) : MvPolynomial (v286256 E.τ g) ℤ) :=
        fun k _ => w450958.w586498 (by have := k.2; omega)
          (w450958.w248387 (w450958.w721313 _) (w450958.w266155 (w450958.w721313 _) k))
      have hs := w450958.w418337 _ _ w220495
      rw [Finset.card_univ, Fintype.card_fin] at hs
      refine w450958.w586498 ?_ hs
      have h1 : g + 1 ≤ G^[1] g := hG.w877084 1 g
      exact hG.up (hG.v707039 h1 h1) (show 2 ≤ 4 by norm_num)
  have hE := w553300 (G^[4] g) (v286256 E.τ g) E.K (Finset.univ.map Function.Embedding.inl) (equations g R)
    (Sum.elim E.y (Sum.elim (fun k : Fin (g + 1) => Q.coeff k) fun _ => x)) hcard w700477
    (w828033 E.y R Q x _ (fun _ => rfl) (fun _ => rfl) rfl w308868 hQ hQ' w221876 hR1) (Sum.inr (Sum.inr ()))
  have hy := w714512 _ x hE
  refine w968506 ?_ hy
  exact hL.le (Function.iterate_succ_apply' G 4 g).ge (by norm_num)

end w439130.V.w214750.v518328
