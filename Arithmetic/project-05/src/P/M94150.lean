module
public import P.M34581

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField Height MvPolynomial Module
open Fintype (card)

section w410055

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w390746 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem w900371 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [w390746 (P - Q) (support_sub σ P Q),
    w390746 P Finset.subset_union_left, w390746 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

private theorem w858201 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

private theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem w817619 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g Q) (i : σ) : v992012 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (w900371 _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [w858201, pow_succ]
    have := hP.2
    have := hQ.2
    omega

end w410055

section Quotients

variable {σ ν κ F : Type} [Field F]

private def v710062 : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem w868765 : Function.Injective (v710062 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

private def v973109 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

private theorem w850605 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    v973109 x u ∘ v710062 = x :=
  funext fun l => by cases l <;> rfl

private theorem w955525 (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (v973109 x u) (rename v710062 P) = aeval x P := by
  rw [aeval_rename, w850605]

private theorem w739252 (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (v973109 x u) (pderiv (v710062 l) (rename v710062 P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename w868765, w955525]

private theorem w190277 (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (v710062 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [v710062] at hl

private theorem w768872 [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, v973109 v v' l * aeval (v973109 x u) (pderiv l (rename v710062 P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, w190277, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (w739252 x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (w739252 x u (.inr j) P))

private def w063309 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename v710062 (ρ i))
    fun k => rename v710062 (q k) * X (.inr (.inr k)) - rename v710062 (p k)

private theorem w633123 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : v732650 ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    v732650 (w063309 ρ p q) (v973109 x u) fun s => v973109 (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (w955525 x u _).trans (hT.1 i)
    · simp only [w063309, Sum.elim_inr, map_sub, map_mul, w955525, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (v973109 x u) (pderiv (.inr j) (w063309 ρ p q i))
    have w206190 : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact w739252 x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, w063309, w190277]
    have w209487 : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, w063309, w190277, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [w955525]
    rw [← Matrix.fromBlocks_toBlocks M, w206190, h12, w209487, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (w768872 x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (v973109 x u) (pderiv l (w063309 ρ p q (.inr k))) =
          aeval (v973109 x u) (pderiv l (rename v710062 (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (v973109 x u) (pderiv l (rename v710062 (p k))) := by
        intro l
        simp only [w063309, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (v973109 x u)), map_zero,
          mul_ite, mul_one, mul_zero, w955525, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [v973109, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        w768872]
      simp only [v973109, Sum.elim_inr]
      linear_combination h

end Quotients

section w991617

private def w593426 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + g * G g) + 2

private theorem w654104 {G : ℕ → ℕ} (hG : w767388 G) (g d : ℕ) :
    w593426 G g + d ≤ G (G (g + d)) := by
  set a := G (g + d)
  have hb : g + d + 2 ≤ a := (Nat.le_self_pow (by omega) _).trans (hG.2 _)
  have hg : (g + 1) * (1 + g * G g) ≤ (a + 1) * (1 + a * a) :=
    Nat.mul_le_mul (by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (hG.1 (by omega : g ≤ g + d))) 1)
  calc w593426 G g + d ≤ (a + 2) ^ 3 := by
        unfold w593426
        nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem w028071 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b ≤ G b := by
  have : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun c => (Nat.le_mul_of_pos_left c two_pos).trans
    (w028071 hG c)) h b

private theorem w241343 {S U A d L C C' : ℝ} {g n : ℕ} (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hd : 0 ≤ d) (hL : 1 ≤ L) (hU : U ≤ g * A * (d + S)) (hn : (g + 1) * (1 + g * A) ≤ n + 1)
    (hC : C + d ≤ C') : 1 / (n + 1) * (S + U) + C * L ≤ 1 / (g + 1) * S + C' * L := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have h1 : 1 / (n + 1) * (S + U) ≤ 1 / (g + 1) * S + d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]
    have e : 1 / (g + 1) * S * ((g + 1) * (1 + g * A)) = S * (1 + g * A) := by
      field_simp
    have m : 1 / (g + 1) * S * ((g + 1) * (1 + g * A)) ≤ 1 / (g + 1) * S * (n + 1) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hn hd, mul_nonneg (mul_nonneg (Nat.cast_nonneg g) hA) hd]
  nlinarith [mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ L)]

end w991617

theorem w800121 : w703689 := by
  intro G G' hGG' w465117 hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hv'
  classical
  have hG := hGG'.1
  set n := w593426 G g
  have hgn : g + 1 ≤ n := by
    have := Nat.le_mul_of_pos_right (g + 1) (by positivity : 0 < 1 + g * G g)
    simp only [n, w593426]
    omega
  have w439582 : card (σ ⊕ (ν ⊕ κ)) ≤ n := by
    simp only [Fintype.card_sum] at hcard ⊢
    omega
  have w694965 : ∀ i, v992012 n (w063309 ρ p q i) := by
    rintro (i | k)
    · exact w586498 (by omega) (w903527 w868765 (hρ i))
    · exact w586498 hgn (w817619 (w903527 w868765 (hpq k).1)
        (w903527 w868765 (hpq k).2) _)
  rcases hF n σ (ν ⊕ κ) (w063309 ρ p q) w439582 w694965 F (v973109 x u) _
    (w633123 hT hu hv') with ⟨H, hH, hb, hz⟩ | hI
  · refine .inl ⟨H, hH, w586498 ?_ hb, hz⟩
    calc G n ≤ G^[3] g := hG.1 (w654104 hG g 0)
      _ ≤ G^[99] g := w496146 hG (by norm_num) g
      _ ≤ G' g := hGG'.2 g
  refine .inr fun a b ha hb => (hI (fun w s => .inr (.inr (a w s)))
    (fun w s => .inr (.inr (b w s))) ha hb).trans ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (v973109 x u l) =
      ∑ l, logHeight₁ (x l) + ∑ k, logHeight₁ (u k) := by
    simp only [Fintype.sum_sum_type, v973109, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have hk : ∀ k, logHeight₁ (u k) ≤ G g * (finrank ℚ F + ∑ l, logHeight₁ (x l)) := by
    intro k
    have h := w465117 g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [ht, ← Finset.sum_div] at h
    rw [div_le_iff₀ hd] at h
    calc _ ≤ _ := h
      _ = _ := by field_simp
  have hU : ∑ k, logHeight₁ (u k) ≤
      g * (G g : ℝ) * (finrank ℚ F + ∑ l, logHeight₁ (x l)) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]
    have : (card κ : ℝ) ≤ g := by
      simp only [Fintype.card_sum] at hcard
      exact_mod_cast (by omega : card κ ≤ g)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set d := finrank ℚ F
  have hC : G (n + d) + d ≤ G' (g + d) := by
    have h3 : G (n + d) ≤ G^[3] (g + d) := hG.1 (w654104 hG g d)
    have h0 : d ≤ G^[3] (g + d) := by
      have := w496146 hG (Nat.zero_le 3) (g + d)
      rw [Function.iterate_zero_apply] at this
      omega
    calc G (n + d) + d ≤ 2 * G^[3] (g + d) := by omega
      _ ≤ G^[4] (g + d) := (w028071 hG _).trans   (Function.iterate_succ_apply' G 3 _).ge
      _ ≤ G^[99] (g + d) := w496146 hG            (by norm_num) _
      _ ≤ G' (g + d) := hGG'.2 _
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [hsum]
  exact w241343 (by positivity) (by positivity) hd.le hL hU
    (by exact_mod_cast (by simp only [n, w593426]; omega)) (by exact_mod_cast hC)

end w439130.V.w618655.w798481
