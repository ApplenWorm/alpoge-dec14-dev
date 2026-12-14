import P.M67267

noncomputable section
namespace w439130.v861911.w428741
open MvPolynomial

private def w194094 {r D : ℕ} (α : Fin r → Fin (D + 1)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

private lemma w348457 {r D : ℕ} : Function.Injective (w194094 (r := r) (D := D)) := by
  intro α β h
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  simpa [w194094] using this

private def w340180 {F : Type} [Field F] {r D : ℕ} (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    MvPolynomial (Fin r) (Polynomial F) :=
  ∑ c, monomial (w194094 c.1) (Polynomial.monomial (c.2 : ℕ) (u c))

private lemma w579195 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((w340180 u).coeff α).coeff k = ∑ c, if w194094 c.1 = α ∧ (c.2 : ℕ) = k then u c else 0 := by
  unfold w340180
  rw [coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coeff_monomial]
  split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_monomial]

private lemma w984344 {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p]
    (u : ι → M) (h : ∀ a b, p a → p b → a = b) :
    (∑ c, if p c then u c else 0) = 0 ∨ ∃ c, (∑ c, if p c then u c else 0) = u c := by
  by_cases hc : ∃ c, p c
  · obtain ⟨c, hc⟩ := hc
    refine Or.inr ⟨c, ?_⟩
    rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (h b c hp hc)) (by simp), ite_eq_left hc]
  · exact Or.inl (Finset.sum_eq_zero fun c _ => ite_eq_right fun hp => hc ⟨c, hp⟩)

private lemma w339428 {r D : ℕ} (α : Fin r →₀ ℕ) (k : ℕ) (a b : (Fin r → Fin (D + 1)) × Fin (D + 1)) :
    (w194094 a.1 = α ∧ (a.2 : ℕ) = k) → (w194094 b.1 = α ∧ (b.2 : ℕ) = k) → a = b := by
  rintro ⟨h1, h2⟩ ⟨h3, h4⟩
  exact Prod.ext (w348457 (h1.trans h3.symm)) (Fin.ext (h2.trans h4.symm))

private lemma w659165 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((w340180 u).coeff α).coeff k = 0 ∨ ∃ c, ((w340180 u).coeff α).coeff k = u c := by
  rw [w579195]
  exact w984344 _ u (w339428 α k)

private lemma w732659 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (hu : u ≠ 0) : w340180 u ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hu
  intro h0
  apply hc
  have h := w579195 u (w194094 c.1) c.2
  rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (w339428 _ _ b c hp ⟨rfl, rfl⟩))
    (by simp), ite_eq_left ⟨rfl, rfl⟩, h0] at h
  simpa using h.symm

private def w675991 {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (c : (Fin r → Fin (D + 1)) × Fin (D + 1)) : MvPolynomial (Fin r) F :=
  (∏ i, f i ^ (c.1 i : ℕ)) * X j ^ (c.2 : ℕ)

private lemma w749458 {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    eval₂ (Polynomial.aeval (X j)).toRingHom f (w340180 u) = ∑ c, C (u c) * w675991 f j c := by
  unfold w340180 w675991
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [w194094, Polynomial.aeval_monomial, algebraMap_eq]
  ring

private lemma w414094 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (w795580 : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (w177551 r n + 1)) × Fin (w177551 r n + 1)) :
    (w675991 f j c).totalDegree ≤ w036954 r n := by
  unfold w675991 w036954
  have w009678 : (c.2 : ℕ) ≤ w177551 r n := Nat.lt_succ_iff.mp c.2.isLt
  have w728137 : (∏ i, f i ^ (c.1 i : ℕ)).totalDegree ≤ r * (w177551 r n * n) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin r)), (f i ^ (c.1 i : ℕ)).totalDegree ≤ w177551 r n * n := by
      intro i _
      exact (totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.lt_succ_iff.mp (c.1 i).isLt) (w795580 i))
    simpa using Finset.sum_le_sum this
  have hX : (X j ^ (c.2 : ℕ) : MvPolynomial (Fin r) F).totalDegree ≤ w177551 r n := by
    rw [totalDegree_X_pow]; exact w009678
  have hD : w177551 r n ≤ n * w177551 r n := Nat.le_mul_of_pos_left _ hn
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ r * (w177551 r n * n) + n * w177551 r n := Nat.add_le_add w728137 (hX.trans hD)
    _ = (r + 1) * n * w177551 r n := by ring

private lemma w134066 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (w795580 : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (w177551 r n + 1)) × Fin (w177551 r n + 1)) (γ : Fin r →₀ ℕ) (i : Fin r)
    (hi : w036954 r n < γ i) : (w675991 f j c).coeff γ = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ γ.support := Finsupp.mem_support_iff.mpr (by omega)
  exact (w414094 f j hn w795580 c).trans_lt
    (hi.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem))

private lemma w379168 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (w795580 : ∀ i, (f i).totalDegree ≤ n)
    (u : (Fin r → Fin (w177551 r n + 1)) × Fin (w177551 r n + 1) → F)
    (w344452 : (w062603 f j (w177551 r n) (w036954 r n)).mulVec u = 0) :
    ∑ c, C (u c) * w675991 f j c = 0 := by
  ext γ
  simp only [coeff_sum, coeff_C_mul]
  suffices hs : ∑ c, u c * (w675991 f j c).coeff γ = 0 by rw [hs]; simp
  by_cases w046396 : ∀ i, γ i ≤ w036954 r n
  · let γ' : Fin r → Fin (w036954 r n + 1) := fun i => ⟨γ i, Nat.lt_succ_of_le (w046396 i)⟩
    have hγ : Finsupp.equivFunOnFinite.symm (fun i => (γ' i : ℕ)) = γ := by
      ext i; simp [γ']
    have h := congrFun w344452 γ'
    simp only [Matrix.mulVec, dotProduct, w062603, Matrix.of_apply, Pi.zero_apply, hγ] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]; rfl
  · push Not at w046396
    obtain ⟨i, hi⟩ := w046396
    exact Finset.sum_eq_zero fun c _ => by rw [w134066 f j hn w795580 c γ i hi, mul_zero]

theorem w163902 : w127157 := by
  intro w528673 hKM w274997 F _ r n f a j hn w795580 w000881 w083319
  have hcard : Fintype.card (Fin r → Fin (w036954 r n + 1)) = w110606 r n := by
    simp [w110606]
  obtain ⟨m, u, hm, hu, w344452, w159613⟩ := hKM _ _ F (w062603 f j (w177551 r n) (w036954 r n)) (w528673 r n hn)
  have hP : eval₂ (Polynomial.aeval (X j)).toRingHom f (w340180 u) = 0 := by
    rw [w749458]; exact w379168 f j hn w795580 u w344452
  obtain ⟨α, hα, w432456⟩ := w274997 (Fin r) F f (X j) a (w340180 u) (w732659 u hu) w000881 w083319 hP
  refine ⟨(w340180 u).coeff α, hα, by simpa using w432456, fun k => ?_⟩
  rcases w659165 u α k with h | ⟨c, hc⟩
  · exact Or.inl h
  · rw [hc]
    rcases w159613 c with h | ⟨w581994, w270753, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, w581994, w270753, hcard ▸ hm, h⟩

end w439130.v861911.w428741
