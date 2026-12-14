module
public import P.M34407

public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

section Bounded
variable {σ : Type}

private def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w069857 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    w661807 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha, Int.natAbs_zero]

private theorem w983077 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w069857 (support_add (p := P) (q := Q)),
    w069857 (Finset.subset_union_left (s₂ := Q.support)),
    w069857 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem w502933 (m : σ →₀ ℕ) (c : ℤ) : w661807 (monomial m c) = c.natAbs := by
  classical
  unfold w661807
  rw [support_monomial]
  split_ifs with h <;> simp [h, coeff_monomial]

private theorem w396325 {β : Type} (s : Finset β) (f : β → MvPolynomial σ ℤ) :
    w661807 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w661807 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

private theorem w366653 (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  calc w661807 (P * Q)
      = w661807 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (w396325 _ _).trans <| Finset.sum_le_sum fun a _ => (w396325 _ _).trans
          (Finset.sum_le_sum fun b _ => (w502933 _ _).le)
    _ = w661807 P * w661807 Q := by
        simp only [w661807, Finset.sum_mul_sum, Int.natAbs_mul]

private theorem w002415 (a : ℕ) : v992012 a (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply]
  exact (w502933 0 1).trans_le Nat.one_le_two_pow

private theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w248387 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 a P)
    (hQ : v992012 b Q) :
    v992012 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w366653 P Q).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add 2 a b).symm)⟩

private theorem w524220 {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, v992012 a (f j)) : v992012 (s.card * a) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w002415 (σ := σ) 0
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, Nat.succ_mul, add_comm]
    exact w248387 (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem w418337 {β : Type} {a : ℕ} (s : Finset β) (f : β → MvPolynomial σ ℤ)
    (h : ∀ j ∈ s, v992012 a (f j)) : v992012 (a + s.card) (∑ j ∈ s, f j) := by
  refine ⟨(totalDegree_finsetSum s f).trans (Finset.sup_le fun j hj => (h j hj).1.trans
    (Nat.le_add_right a _)), (w396325 s f).trans ?_⟩
  calc ∑ j ∈ s, w661807 (f j) ≤ s.card * 2 ^ a :=
        Finset.sum_le_card_nsmul _ _ _ fun j hj => (h j hj).2
    _ ≤ 2 ^ s.card * 2 ^ a := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (a + s.card) := by rw [pow_add, mul_comm]

private theorem w903527 {τ : Type} {a : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : v992012 a P) : v992012 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem w766518 {a : ℕ} (i : σ) {k : ℕ} (hk : k ≤ a) :
    v992012 a (X i ^ k : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact hk, ?_⟩
  rw [X_pow_eq_monomial]
  exact (w502933 _ _).trans_le (Nat.one_le_two_pow)


end Bounded

section w647378

private theorem w994189 {K ι : Type} [Field K] [CharZero K] [Finite ι] (w : ι → K) :
    ∃ s : Finset ι, AlgebraicIndependent ℚ (fun i : s => w i) ∧
      ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : s => w i)) (w l) := by
  classical
  have := Fintype.ofFinite ι
  let T : Finset (Finset ι) := Finset.univ.filter fun s : Finset ι => AlgebraicIndepOn ℚ w ↑s
  have hT : ∀ s : Finset ι, s ∈ T ↔ AlgebraicIndepOn ℚ w ↑s := by simp [T]
  have h0 : (∅ : Finset ι) ∈ T := by
    rw [hT]
    simpa [AlgebraicIndepOn] using (algebraicIndependent_empty_iff ℚ K).2 (algebraMap ℚ K).injective
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image T Finset.card ⟨∅, h0⟩
  have hs' : AlgebraicIndepOn ℚ w (s : Set ι) := (hT s).1 hs
  refine ⟨s, hs', fun l => ?_⟩
  by_contra h
  by_cases hl : l ∈ s
  · exact h (isAlgebraic_algebraMap (⟨w l, Algebra.subset_adjoin ⟨⟨l, hl⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range fun i : s => w i)))
  · have hi : AlgebraicIndepOn ℚ w (insert l (s : Set ι)) :=
      hs'.insert (by rwa [Set.image_eq_range])
    have := hmax (insert l s) ((hT _).2 (by simpa using hi))
    rw [Finset.card_insert_of_notMem hl] at this
    omega

private theorem w340116 {K σ : Type} [Field K] [CharZero K] {v : σ → K}
    (w573381 : AlgebraicIndependent ℚ v) {a : K} {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0)
    (ha : aeval (fun o : Option σ => o.elim a v) H = 0) :
    IsIntegral (gen v) a ∧ (minpoly (gen v) a).natDegree ≤ H.totalDegree := by
  let φ : MvPolynomial σ ℤ →+* gen v :=
    (aeval (R := ℤ) fun i =>
      (⟨v i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩ : gen v)).toRingHom
  have w107972 : ∀ p, ((φ p : gen v) : K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on <;> simp_all [φ]
  have hφ : Function.Injective φ := by
    intro p q hpq
    have w512847 : AlgebraicIndependent ℤ v := w573381.restrictScalars (algebraMap ℤ ℚ).injective_int
    apply w512847
    simpa [w107972] using congrArg Subtype.val hpq
  set p := (optionEquivLeft ℤ σ H).map φ
  have hp0 : p ≠ 0 :=
    (Polynomial.map_ne_zero_iff hφ).2 ((optionEquivLeft ℤ σ).injective.ne (by simpa using hH))
  have hpa : Polynomial.aeval a p = 0 := by
    rw [← ha]
    clear ha hp0 hH
    induction H using MvPolynomial.induction_on with
    | C r => simp [p]
    | add P Q hP hQ => simp_all [p]
    | mul_X P o hP => cases o <;> simp_all [p, optionEquivLeft_X_none, optionEquivLeft_X_some]
  refine ⟨IsAlgebraic.isIntegral (show IsAlgebraic (gen v) a from ⟨p, hp0, hpa⟩), ?_⟩
  calc (minpoly (gen v) a).natDegree ≤ p.natDegree :=
        Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hp0 hpa)
    _ ≤ (optionEquivLeft ℤ σ H).natDegree := Polynomial.natDegree_map_le
    _ ≤ H.totalDegree := by rw [natDegree_optionEquivLeft]; exact degreeOf_le_totalDegree H none

private theorem w923875 {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) {D : ℕ} (hD : 0 < D)
    (hw : ∀ l, IsIntegral F (w l) ∧ (minpoly F (w l)).natDegree ≤ D) {a : K}
    (ha : a ∈ Algebra.adjoin F (Set.range w)) :
    a ∈ Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ)) := by
  classical
  set S := Submodule.span F (Set.range fun α : ι → Fin D => ∏ l, w l ^ (α l : ℕ))
  have w462571 : ∀ l n (α : ι → Fin D), w l ^ n * ∏ k ∈ Finset.univ.erase l, w k ^ (α k : ℕ) ∈ S := by
    intro l n α
    set q := minpoly F (w l)
    have hlt : (Polynomial.X ^ n %ₘ q).natDegree < D :=
      (Polynomial.natDegree_modByMonic_lt _ (minpoly.monic (hw l).1) (minpoly.ne_one _ _)).trans_le
        (hw l).2
    have hn : w l ^ n = Polynomial.aeval (w l) (Polynomial.X ^ n %ₘ q) := by
      rw [Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval F (w l))]; simp
    rw [hn, Polynomial.aeval_eq_sum_range' hlt, Finset.sum_mul, Finset.sum_range]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Function.update α l i, ?_⟩)
    dsimp only
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hmul : ∀ l, ∀ b ∈ S, w l * b ∈ S := by
    intro l b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨α, rfl⟩ := hb
      dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← mul_assoc, ← pow_succ']
      exact w462571 l _ α
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact S.add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact S.smul_mem r hb
  have w264725 : ∀ b ∈ S, a * b ∈ S := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hmul l
    | algebraMap r => intro b hb; rw [← Algebra.smul_def]; exact S.smul_mem r hb
    | add x y _ _ hx hy => intro b hb; rw [add_mul]; exact S.add_mem (hx b hb) (hy b hb)
    | mul x y _ _ hx hy => intro b hb; rw [mul_assoc]; exact hx _ (hy b hb)
  have h1 : (1 : K) ∈ S := Submodule.subset_span ⟨fun _ => ⟨0, hD⟩, by simp⟩
  simpa using w264725 1 h1

end w647378

section w991617

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x :=
  let ⟨H, hH, hb, h0⟩ := hx
  ⟨H, hH, w586498 h hb, h0⟩

private theorem w326829 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w913216 g w x) : w913216 g' w x :=
  let ⟨a, b, ha, hb, h0, h1⟩ := hx
  ⟨a, b, w586498 h ha, w586498 h hb, h0, h1⟩

private theorem w710187 {σ τ K : Type} [CommRing K] {w : τ → K} {f : σ → τ}
    (hf : Function.Injective f) {x : K} {g : ℕ} (hx : w913216 g (w ∘ f) x) :
    w913216 g w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := hx
  exact ⟨rename f a, rename f b, w903527 hf ha, w903527 hf hb,
    by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩

private theorem w910698 {ι μ K : Type} [Field K] [Fintype μ] {w : ι → K} {e d : ℕ}
    (c : μ → K) (m : μ → MvPolynomial ι ℤ) (hc : ∀ j, w913216 e w (c j))
    (hm : ∀ j, v992012 d (m j)) :
    w913216 (e + e * Fintype.card μ + d + Fintype.card μ) w (∑ j, c j * aeval w (m j)) := by
  classical
  choose a b ha hb h0 h1 using hc
  have w728137 : ∀ s : Finset μ, v992012 (e * Fintype.card μ) (∏ k ∈ s, b k) := fun s =>
    w586498 ((Nat.mul_le_mul_right e (Finset.card_le_univ s)).trans_eq (mul_comm _ _))
      (w524220 _ _ fun k _ => hb k)
  refine ⟨∑ j, a j * (∏ k ∈ Finset.univ.erase j, b k) * m j, ∏ j, b j, ?_, ?_, ?_, ?_⟩
  · exact w586498 (by rw [Finset.card_univ])
      (w418337 _ _ fun j _ => w248387 (w248387 (ha j) (w728137 _)) (hm j))
  · exact w586498 (by omega) (w728137 Finset.univ)
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  · rw [map_prod, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [map_mul, map_prod]
    linear_combination (∏ k ∈ Finset.univ.erase j, aeval w (b k)) * aeval w (m j) * h1 j

private theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)).trans_le (hG.2 b)

private theorem v312080 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g :=
  hG.1.monotone_iterate_of_le_map (w331226 hG g).le h

private theorem w401658 {G : ℕ → ℕ} (hG : w767388 G) {i g x y : ℕ} (hx : x ≤ G^[i] g)
    (hy : y ≤ G^[i] g) : x + y ≤ G^[i + 1] g ∧ x * y ≤ G^[i + 1] g ∧ x ^ y ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] g
  have w462571 : x ^ y ≤ G m :=
    ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
      (hG.2 m)
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)
  exact ⟨by nlinarith, by nlinarith, w462571⟩

private theorem w114545 {G : ℕ → ℕ} (hG : w767388 G) {i g x : ℕ} (hx : x ≤ G^[i] g) :
    G x ≤ G^[i + 1] g ∧ x + 1 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact ⟨hG.1 hx, hx.trans_lt (w331226 hG _)⟩

end w991617

theorem w180071 : w621287 := by
  intro G G' hGG' w890316 w531083 w694619 w951566 E g ι _ w x hw hx hxw
  classical
  have hG := hGG'.1
  obtain ⟨s, hs, halg⟩ := w994189 w
  let v : s → E.K := fun i => w i
  let E' : w198150 := { K := E.K, τ := s, y := v, indep := hs }
  have hcs : Fintype.card s ≤ g :=
    (Fintype.card_coe s).trans_le ((Finset.card_le_univ s).trans hw.2.1)
  have hsize : ∀ {h : ℕ} {a : E.K}, g ≤ h → w854558 h E.y a →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a → w854558 (G (h + 1)) v a := by
    intro h a hgh ha w461897
    refine w531083 E (h + 1) (Option s) (fun o => o.elim a v) ⟨by linarith [hw.1], ?_, ?_⟩ ?_
    · rw [Fintype.card_option]; omega
    · rintro (_ | i)
      · exact w968506 (Nat.le_succ h) ha
      · exact w968506 (by omega) (hw.2.2 i)
    · rw [hs.option_iff_transcendental]
      exact fun h => h w461897
  set D := G (g + 1) with w134855
  have w795580 : ∀ l, IsIntegral (gen v) (w l) ∧ (minpoly (gen v) (w l)).natDegree ≤ D := by
    intro l
    obtain ⟨H, hH, w954584, w152520⟩ := hsize le_rfl (hw.2.2 l) (halg l)
    exact (w340116 hs hH w152520).imp_right fun h => h.trans w954584.1
  have hD : 0 < D := (Nat.zero_le _).trans_lt (w331226 hG _)
  have hint : ∀ a ∈ Algebra.adjoin (gen v) (Set.range w),
      IsAlgebraic (Algebra.adjoin ℚ (Set.range v)) a := by
    intro a ha
    have : IsIntegral (gen v) a := Algebra.adjoin_le (S := integralClosure (gen v) E.K)
      (by rintro _ ⟨l, rfl⟩; exact (w795580 l).1) ha
    exact IntermediateField.isAlgebraic_adjoin_iff.1 this.isAlgebraic
  have w820820 : x ∈ Algebra.adjoin (gen v) (Set.range w) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (by rintro _ ⟨l, rfl⟩; exact (w795580 l).1.isAlgebraic)]
    have hle : gen w ≤ (IntermediateField.adjoin (gen v) (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin (gen v) (Set.range w))
    exact hle hxw
  let mon : (ι → Fin D) → MvPolynomial ι ℤ := fun α => ∏ l, X l ^ (α l : ℕ)
  let z : (ι → Fin D) → E.K := fun α => ∏ l, w l ^ (α l : ℕ)
  have w295639 : ∀ α, aeval w (mon α) = z α := fun α => by simp [mon, z]
  have w548664 : ∀ α, v992012 (g * D) (mon α) := fun α =>
    w586498 (Nat.mul_le_mul_right D (by rw [Finset.card_univ]; exact hw.2.1))
      (w524220 _ _ fun l _ => w766518 l (α l).2.le)
  set h2 := g * D + g with w004599
  have w451040 : g ≤ h2 := Nat.le_add_left g _
  have w501449 := w331226 hG h2
  have hz : ∀ α, w854558 (G (G h2 + 1)) v (z α) := by
    intro α
    refine hsize (w451040.trans w501449.le) ?_ (hint _ ?_)
    · exact (w890316 E h2 ι).1 w (z α) (fun l => w968506 w451040 (hw.2.2 l))
        ⟨mon α, 1, w586498 (Nat.le_add_right _ _) (w548664 α), w002415 _, by simp,
          by rw [map_one, one_mul, w295639]⟩
    · exact Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _
        (Algebra.subset_adjoin (Set.mem_range_self l)) _
  set h3 := G (G h2 + 1) with w331345
  set h4 := h3 + D ^ g with w334481
  have w333871 := w331226 hG (G h2 + 1)
  have w712354 : g ≤ h4 := by omega
  have hxv : w854558 h4 v x :=
    w968506 ((hG.1 (by omega : g + 1 ≤ G h2 + 1)).trans (Nat.le_add_right _ _))
      (hsize le_rfl hx (hint x w820820))
  have w393175 : Fintype.card (ι → Fin D) ≤ D ^ g := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hD hw.2.1
  obtain ⟨c, hc, hxc⟩ := w951566 E' h4 (gen v) (ι → Fin D) z x
    (fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    ⟨hcs.trans w712354, w393175.trans (Nat.le_add_left _ _),
      fun α => w968506 (Nat.le_add_right _ _) (hz α)⟩ hxv (w923875 w hD w795580 w820820)
  have w952994 := w331226 hG h4
  have hq : ∀ α, w913216 (G (G h4)) w (c α) := fun α =>
    w710187 Subtype.val_injective
      (w694619 E' (G h4) (c α) ((hcs.trans w712354).trans w952994.le) (hc α).1 (hc α).2)
  have hfin := w910698 c mon hq w548664
  rw [show ∑ α, c α * aeval w (mon α) = x by simp only [w295639]; exact hxc.symm] at hfin
  refine w326829 ?_ hfin
  have up : ∀ {y i j : ℕ}, y ≤ G^[i] g → i ≤ j → y ≤ G^[j] g := fun hy hij =>
    hy.trans (v312080 hG g hij)
  have a1 : g + 1 ≤ G^[1] g := (w114545 hG (i := 0) le_rfl).2
  have a2 : D ≤ G^[2] g := (w114545 hG a1).1
  have a3 : g * D ≤ G^[3] g := (w401658 hG (up (i := 0) le_rfl (by omega)) a2).2.1
  have w603827 : D ^ g ≤ G^[3] g := (w401658 hG a2 (up (i := 0) le_rfl (by omega))).2.2
  have w560602 : h2 ≤ G^[4] g := (w401658 hG a3 (up (i := 0) le_rfl (by omega))).1
  have w142267 : G h2 + 1 ≤ G^[6] g := (w114545 hG (w114545 hG w560602).1).2
  have w955566 : h4 ≤ G^[8] g := (w401658 hG (w114545 hG w142267).1 (up w603827 (by omega))).1
  have w506672 : G (G h4) ≤ G^[10] g := (w114545 hG (w114545 hG w955566).1).1
  have w466947 : Fintype.card (ι → Fin D) ≤ G^[10] g := up (w393175.trans w603827) (by omega)
  have w023742 : G (G h4) + G (G h4) * Fintype.card (ι → Fin D) ≤ G^[12] g :=
    (w401658 hG (up w506672 (by omega)) (w401658 hG w506672 w466947).2.1).1
  have w112723 := (w401658 hG w023742 (up a3 (by omega))).1
  exact ((w401658 hG w112723 (up w466947 (by omega))).1.trans (v312080 hG g (by omega))).trans
    (hGG'.2 g)

end w439130.V.w618655.v074912
