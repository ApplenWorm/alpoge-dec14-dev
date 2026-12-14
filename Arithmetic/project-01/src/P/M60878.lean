import P.M86899
import P.M76575
set_option autoImplicit false

open MvPolynomial Set

namespace w258468.w767456
variable {k L ι μ : Type} [Field k] [Field L] [Algebra k L] {B C : ℕ}

def w098129 (C : ℕ) (y : μ → L) (t : L) : Prop := ∃ Q : MvPolynomial μ ℤ, (Q.totalDegree ≤ C ∧ ∀ β, (Q.coeff β).natAbs ≤ C) ∧ aeval y Q = t

theorem v387518 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun σ => 4 * (σ + 2 + f σ + g (σ + f σ) + 1) ^ (σ + 2 + f σ + g (σ + f σ) + 1) := by
  have w857491 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have ad := Primrec.nat_add.to_comp
  have b := Computable.succ.comp (ad.comp (ad.comp (ad.comp Computable.id (Computable.const 2)) hf) (hg.comp (ad.comp Computable.id hf)))
  exact Primrec.nat_mul.to_comp.comp (Computable.const 4) (w857491.to_comp.comp b b)

theorem v281426 [Fintype ι] {P : MvPolynomial ι k} (h : P.totalDegree ≤ B) (c : Fintype.card ι ≤ B) : P.support.card ≤ (B + 1) ^ B := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : ι => Finset.range (B + 1)) (fun (α : ι →₀ ℕ) i => α i) (fun α m => ?_)
    fun _ _ _ _ e => Finsupp.ext (congrFun e)).trans (by simpa using Nat.pow_le_pow_right B.succ_pos c)
  exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
    (((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree _ _)).trans h)))

theorem w511153 {J : Type} [Fintype J] [Fintype ι] (P : J → MvPolynomial ι k) (h : ∀ j, (P j).totalDegree ≤ B) (c : Fintype.card ι ≤ B)
    (w175595 : Fintype.card J ≤ B) : ∃ S : Finset k, S.card ≤ (B + 1) ^ (B + 1) ∧ ∀ j α, (P j).coeff α ≠ 0 → (P j).coeff α ∈ S := by
  classical
  refine ⟨Finset.univ.biUnion fun j => (P j).support.image fun α => (P j).coeff α, (Finset.card_biUnion_le_card_mul _ _ _ fun j _ =>
    Finset.card_image_le.trans (v281426 (h j) c)).trans ?_, fun j α m => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (mem_support_iff.2 m)⟩⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ (w175595.trans B.le_succ)

theorem w566256 (S : Finset k) (h : S.card ≤ C) : ∃ κ : Fin C → k, ∀ a ∈ S, a ∈ range κ := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin C) (by simpa using h)
  exact ⟨Function.extend e Subtype.val 0, fun a m => ⟨e ⟨a, m⟩, e.injective.extend_apply _ _ _⟩⟩

variable (hC : (B + 1) ^ (B + 1) ≤ C) {κ : Fin C → k}
include hC
theorem v269580 : B < C := (Nat.le_self_pow B.succ_ne_zero _).trans hC

theorem val [Fintype ι] (c : Fintype.card ι ≤ B) (y : μ → L) (s : ι → μ) {P : MvPolynomial ι k} (h : P.totalDegree ≤ B)
    (m : ∀ α, P.coeff α ≠ 0 → P.coeff α ∈ range κ) : w098129 C (Sum.elim (algebraMap k L ∘ κ) y) (aeval (y ∘ s) P) := by
  classical
  have : Nonempty (Fin C) := ⟨⟨B, v269580 hC⟩⟩
  choose! t ht using m
  refine ⟨∑ α ∈ P.support, X (.inl (t α)) * rename (Sum.inr ∘ s) (monomial α 1), ⟨totalDegree_finsetSum_le fun α a =>
    (totalDegree_mul _ _).trans ?_, fun β => ?_⟩, ?_⟩
  · have := ((totalDegree_rename_le (Sum.inr (α := Fin C) ∘ s) (monomial α (1 : ℤ))).trans (totalDegree_monomial_le _ _)).trans
      ((le_totalDegree a).trans h)
    have := v269580 hC
    rw [totalDegree_X]
    omega
  · rw [coeff_sum]
    refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun α _ => ?_).trans ?_)
    · rw [rename_monomial, X, monomial_mul, coeff_monomial]
      split_ifs <;> simp
    · rw [smul_eq_mul, mul_one]
      exact (v281426 h c).trans ((Nat.pow_le_pow_right B.succ_pos B.le_succ).trans hC)
  · conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α a => ?_
    rw [map_mul, aeval_X, aeval_rename, aeval_monomial, aeval_monomial, map_one, one_mul, ← ht α (mem_support_iff.1 a)]
    rfl

theorem v784864 {n : ℕ} (c : n ≤ B) {y : Fin n → L} (i : AlgebraicIndependent k y) {t : L} {A : MvPolynomial (Fin (n + 1)) k} (w160042 : A ≠ 0)
    (h : A.totalDegree ≤ B) (m : ∀ α, A.coeff α ≠ 0 → A.coeff α ∈ range κ) (e : aeval (Fin.cons t y : Fin (n + 1) → L) A = 0) :
    ∃ a : Fin C → L, a ≠ 0 ∧ (∀ l, w098129 C (Sum.elim (algebraMap k L ∘ κ) y) (a l)) ∧ ∑ l, a l * t ^ (l : ℕ) = 0 := by
  have d : (finSuccEquiv k n A).natDegree < C := by
    rw [natDegree_finSuccEquiv]; exact ((degreeOf_le_totalDegree _ _).trans h).trans_lt (v269580 hC)
  have ev : ∀ A : MvPolynomial (Fin (n + 1)) k, (finSuccEquiv k n A).eval₂ (aeval y : _ →ₐ[k] L).toRingHom t =
      aeval (Fin.cons t y : Fin (n + 1) → L) A := fun A => by
    induction A using MvPolynomial.induction_on with
    | C a => simp [finSuccEquiv_apply]
    | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
      refine congrArg _ (Fin.cases ?_ (fun j => ?_) j)
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  refine ⟨fun l => aeval y ((finSuccEquiv k n A).coeff l), fun z => ?_, fun l => val hC (by simpa using c) y id ?_ fun α => ?_, ?_⟩
  · exact w160042 ((map_eq_zero_iff _ (finSuccEquiv k n).injective).1 (Polynomial.leadingCoeff_eq_zero.1
      (algebraicIndependent_iff.1 i _ (congrFun z ⟨_, d⟩))))
  · by_cases z : (finSuccEquiv k n A).coeff l = 0
    · rw [z, totalDegree_zero]; exact B.zero_le
    · exact (Nat.le_of_add_right_le (totalDegree_coeff_finSuccEquiv_add_le A l z)).trans h
  · rw [finSuccEquiv_coeff_coeff]; exact m _
  · rw [← e, ← ev, Polynomial.eval₂_eq_sum_range' _ d, Finset.sum_range]; rfl
omit hC

theorem w455305 (w : ι → L) (c : ℕ) : ∀ x ∈ Submodule.span k (insert 1 (range w)) ^ c, ∃ P : MvPolynomial ι k, P.totalDegree ≤ c ∧ aeval w P = x := by
  have l : Submodule.span k (insert 1 (range w)) ≤ (restrictTotalDegree ι k 1).map (aeval w : _ →ₐ[k] L).toLinearMap := Submodule.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval w)⟩, ⟨X i, (mem_restrictTotalDegree _ _ _).2 (by simp), aeval_X _ _⟩])
  induction c with
  | zero =>
    intro x m
    rw [pow_zero, Submodule.mem_one] at m
    obtain ⟨a, rfl⟩ := m
    exact ⟨MvPolynomial.C a, by simp, aeval_C _ _⟩
  | succ c ih =>
    intro x m
    rw [pow_succ] at m
    refine Submodule.mul_induction_on m (fun a ha b hb => ?_) fun a b ⟨P, p, e⟩ ⟨Q, q, f⟩ =>
      ⟨P + Q, (totalDegree_add _ _).trans (max_le p q), by rw [map_add, e, f]⟩
    obtain ⟨P, p, rfl⟩ := ih a ha
    obtain ⟨Q, q, rfl⟩ := l hb
    exact ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add p ((mem_restrictTotalDegree _ _ _).1 q)), map_mul _ _ _⟩

theorem v616128 {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] L) {n : ℕ} {y : Fin n → K} (h : IsTranscendenceBasis k y) (x : Fin (n + 1) → K) :
    ¬ AlgebraicIndependent k (j ∘ x) := fun i => by
  have := (AlgebraicIndependent.of_comp j i).cardinalMk_le_trdeg.trans h.cardinalMk_eq_trdeg.ge
  simp at this

theorem opt {n : ℕ} (y : Fin n → L) (t : L) {A : MvPolynomial (Fin (n + 1)) k} (w160042 : A ≠ 0) (h : A.totalDegree ≤ B)
    (e : aeval (Fin.cons t y : Fin (n + 1) → L) A = 0) :
    ∃ P ≠ (0 : MvPolynomial (Option (Fin n)) k), P.totalDegree ≤ B ∧ aeval (Option.elim · t y) P = 0 := by
  refine ⟨rename (_root_.finSuccEquiv n) A, (map_ne_zero_iff _ (rename_injective _ (Equiv.injective _))).2 w160042,
    (totalDegree_rename_le _ _).trans h, ?_⟩
  rw [aeval_rename, ← e]
  exact congrArg (fun x => aeval x A) (funext fun i => Fin.cases (by simp) (fun _ => by simp) i)

theorem v498322 {σ n : ℕ} {w : Fin σ → L} {Y : Set (Fin σ)} (hY : IsTranscendenceBasis k fun i : Y => w i) {z : Fin n → L}
    (hz : IsTranscendenceBasis k z) : n ≤ σ ∧ ∃ s : Fin n → Fin σ, IsTranscendenceBasis k (w ∘ s) := by
  obtain ⟨e⟩ := Cardinal.eq.1 (hz.cardinalMk_eq_trdeg.trans hY.cardinalMk_eq_trdeg.symm)
  exact ⟨by simpa using Fintype.card_le_of_injective _ (Subtype.val_injective.comp e.injective), Subtype.val ∘ e,
    (isTranscendenceBasis_equiv e (f := fun i : Y => w i)).2 hY⟩

theorem v706521 {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] L) {σ N n : ℕ} (hN : N ≤ σ) (hn : n ≤ σ) (hB : σ + 2 ≤ B) (α : Fin σ → k) (ξ : Fin N → L)
    (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k) (ha : ∀ i, (a i).totalDegree ≤ σ) (hb : b.totalDegree ≤ σ)
    (w277002 : aeval ξ b ≠ 0) (w : Fin σ → K) (hw : ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b) (s : Fin n → Fin σ) (i : AlgebraicIndependent k (w ∘ s))
    (rel : ∀ l, ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ B ∧ aeval (Fin.cons (w l) (w ∘ s) : Fin (n + 1) → K) A = 0)
    (f : Option (Fin n) → K) {d : K} (d0 : d ≠ 0)
    (hd : ∀ o : Option (Option (Fin n)), ∃ P : MvPolynomial (Fin σ) k, P.totalDegree ≤ B ∧ aeval w P = d * o.elim 1 f) :
    ∃ κ : Fin (4 * (B + 1) ^ (B + 1)) → k, range α ⊆ range κ ∧ (∀ l, (∃ c : Fin (4 * (B + 1) ^ (B + 1)) → L, c ≠ 0 ∧
      (∀ l, w098129 (4 * (B + 1) ^ (B + 1)) (Sum.elim (algebraMap k L ∘ κ) (j ∘ w ∘ s)) (c l)) ∧ ∑ e, c e * j (w l) ^ (e : ℕ) = 0) ∧
      ∃ t, t ≠ 0 ∧ w098129 (4 * (B + 1) ^ (B + 1)) (Sum.elim (algebraMap k L ∘ κ) ξ) t ∧
        w098129 (4 * (B + 1) ^ (B + 1)) (Sum.elim (algebraMap k L ∘ κ) ξ) (t * j (w l))) ∧
      ∀ o, ∃ t, t ≠ 0 ∧ w098129 (4 * (B + 1) ^ (B + 1)) (Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s))) t ∧
        w098129 (4 * (B + 1) ^ (B + 1)) (Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s))) (t * j (f o)) := by
  classical
  choose A w160042 dA eA using rel
  choose P w237790 w188036 using hd
  have d1 : ∀ o : Option (Fin σ), (o.elim b a).totalDegree ≤ B := fun o => by
    cases o
    exacts [hb.trans (by omega), (ha _).trans (by omega)]
  obtain ⟨S₁, c1, m1⟩ := w511153 _ d1 (by simp; omega) (by simp; omega)
  obtain ⟨S₂, c2, w066881⟩ := w511153 _ dA (by simp; omega) (by simp; omega)
  obtain ⟨S₃, w915672, w894543⟩ := w511153 _ w237790 (by simp; omega) (by simp; omega)
  have l := v269580 (B := B) le_rfl
  have hC : (B + 1) ^ (B + 1) ≤ 4 * (B + 1) ^ (B + 1) := by omega
  obtain ⟨κ, hκ⟩ := w566256 (C := 4 * (B + 1) ^ (B + 1)) ((Finset.univ.image α ∪ S₁) ∪ (S₂ ∪ S₃)) (by
    have := Finset.card_image_le (s := Finset.univ) (f := α)
    rw [Finset.card_fin] at this
    refine (Finset.card_union_le _ _).trans ((add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)).trans ?_)
    omega)
  simp only [Finset.mem_union] at hκ
  have v1 := fun o => val hC (by simp; omega) ξ id (d1 o) fun β m => hκ _ (.inl (.inr (m1 o β m)))
  have v3 : ∀ o : Option (Option (Fin n)), w098129 _ (Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s))) (j (d * o.elim 1 f)) := fun o => by
    rw [← w188036, comp_aeval_apply]
    exact val hC (by simp; omega) (j ∘ Sum.elim w (w ∘ s)) .inl (w237790 o) fun β m => hκ _ (.inr (.inr (w894543 o β m)))
  refine ⟨κ, range_subset_iff.2 fun l => hκ _ (.inl (.inl (Finset.mem_image_of_mem _ (Finset.mem_univ l)))), fun l =>
    ⟨v784864 hC (by omega) (i.map' j.injective) (w160042 l) (dA l) (fun β m => hκ _ (.inr (.inl (w066881 l β m)))) ?_, _, w277002, v1 none, ?_⟩,
    fun o => ⟨j d, (_root_.map_ne_zero j).2 d0, mul_one d ▸ v3 none, map_mul j d _ ▸ v3 (some o)⟩⟩
  · rw [← Fin.comp_cons j, ← map_zero j, ← eA l, comp_aeval_apply]; rfl
  · rw [hw, mul_div_cancel₀ _ w277002]; exact v1 (some l)

open w803620 w740347.w196953.J in
theorem w683317 {n m : ℕ} {D₀ D : Fin n → Derivation k L L} {g J : L} (h : GT.v703907 D₀ m g) (e : ∀ u, w707046 D u = J * w707046 D₀ u) :
    w161820 D m (fun _ => 1) (g * J ^ m) := fun O d => by
  obtain ⟨a, u, rfl⟩ := h O d.1 d.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [e, mul_assoc, ← mul_pow, map_mul, map_pow, mul_comm J]
  exact mul_le_mul' (O.valuation_le_one a) le_rfl

open w803620 w740347.w196953.J IntermediateField in
theorem w996675 (rel : w258468.w243048) (w413370 : w258468.w989175) (w045350 : w258468.w550765) (w676138 : w803620.w846000) (w840570 : w803620.w931621) (wd : w341306.w618655.w903617) : w258468.w604155 := by
  obtain ⟨c₁, h₁, rel⟩ := rel
  obtain ⟨c₂, h₂, w413370⟩ := w413370
  refine ⟨_, v387518 h₁ h₂, fun σ => ⟨by have := v269580 (B := σ + 2 + c₁ σ + c₂ (σ + c₁ σ)) le_rfl; omega, ?_⟩⟩
  rintro k _ _ _ N hN X α cut ⟨L, _, _, ξ, a, b, W, gen, ha, hb, hW, w492572, w499190⟩
  have w072722 := rel σ k N hN X L ξ a b cut gen ha hb
  obtain ⟨w, top, hw⟩ : ∃ w : Fin σ → W, adjoin k (range w) = ⊤ ∧ ∀ i, W.val (w i) = aeval ξ (a i) / aeval ξ b := by
    subst hW
    exact ⟨_, w023148.gen _, fun _ => rfl⟩
  have w277002 : aeval ξ b ≠ 0 := fun z => w492572 (hW.trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [z, div_zero]; exact zero_mem _)))
  have w173738 : ¬ Algebra.IsAlgebraic k W := fun _ => w492572 (eq_bot_of_isAlgClosed_of_isAlgebraic W)
  refine ⟨W, L, inferInstance, inferInstance, inferInstance, inferInstance, W.val, ξ, ?_⟩
  generalize W.val = j at hw
  obtain ⟨n, z, D₀, m, g, w317680, du, m0, hm, w586492, w575353, r1⟩ := w499190
  have fg : v021549 k W := w023148.v704198 top
  obtain ⟨Y, hY⟩ := w023148.v072991 w top
  obtain ⟨hn, s, ty⟩ := v498322 hY w317680
  obtain ⟨D, w357546, -⟩ := (w676138 k W fg (Fin n) _ ty).1
  obtain ⟨w847787, w513829⟩ := (w676138 k W fg (Fin n) z w317680).2 _ D w357546
  replace w513829 := w513829 D₀ ⟨fg, w317680, fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply⟩
  have w113447 : ∀ o : Option (Fin n), w161820 D m (fun _ => 1) (o.elim g (fun i => g * z i) * w707046 D z ^ m) := fun o =>
    w683317 (by cases o; exacts [w575353, r1 _]) w513829
  have w085608 := mul_ne_zero w586492 (pow_ne_zero m w847787)
  have w398963 : ∀ θ ∈ v657442 k w, ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c₁ σ ∧
      aeval (Fin.cons θ (w ∘ s) : Fin (n + 1) → W) A = 0 := fun θ w885046 => by
    have sp : ∀ x ∈ v657442 k w, j x ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) := fun x h =>
      (Submodule.span_le (p := (Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b)).comap j.toLinearMap)).2 (range_subset_iff.2 fun i =>
        show j (w i) ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) from Submodule.subset_span ⟨i, (hw i).symm⟩) h
    obtain ⟨A, w160042, dA, eA⟩ := w072722 (n + 1) (by simpa using hn) (j ∘ Fin.cons θ (w ∘ s))
      (Fin.cases (sp _ w885046) fun i => sp _ (Submodule.subset_span ⟨s i, rfl⟩)) (v616128 j ty _)
    exact ⟨A, w160042, dA, (_root_.map_eq_zero j).1 ((comp_aeval_apply _ j A).trans eA)⟩
  obtain ⟨d, d0, hd⟩ := w413370 (σ + c₁ σ) σ (by omega) m (by omega) k W fg (Fin n) _ D w357546 w (range_comp_subset_range _ _) top fun θ w885046 =>
    let ⟨_, w160042, dA, eA⟩ := w398963 θ w885046
    opt _ _ w160042 (dA.trans (Nat.le_add_left _ _)) eA
  obtain ⟨κ, hα, h1, h2⟩ := v706521 (B := σ + 2 + c₁ σ + c₂ (σ + c₁ σ)) j hN hn (by omega) α ξ a b ha hb w277002 w hw s ty.1
    (fun l => (w398963 _ (Submodule.subset_span ⟨l, rfl⟩)).imp fun A h => ⟨h.1, h.2.1.trans (by omega), h.2.2⟩)
    (fun o => o.elim g (fun i => g * z i) * w707046 D z ^ m) d0 fun o => (w455305 w _ _ (hd _ fun O w726233 => by
      rcases o with _ | o
      · have := (w840570 k W fg (Fin n) _ D w357546 O w726233).1.pow m
        rw [mul_one, one_pow, ← pow_mul, Fintype.card_fin] at this
        exact this.mono ((pow_le_pow_left' (w942054 (range_comp_subset_range _ _)) _).trans
          (pow_le_pow_right' (w017923 _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))))
      · exact (w113447 o O w726233).mono (one_le_pow_of_one_le' (w017923 _ _) _))).imp fun P h => ⟨h.1.trans (by omega), h.2⟩
  have w972854 : ∀ {μ : Type} [Fintype μ] {C : ℕ} {y : μ → L} {t : L}, w098129 C y t → w341306.w618655.Val C y t := fun ⟨Q, h, e⟩ =>
    ⟨Q, (wd _ Q _).1 h.1 h.2, e⟩
  have h3 := fun l => (h1 l).imp (fun ⟨c, c0, v, e⟩ => (⟨c, c0, fun l => w972854 (v l), e⟩ : w341306.w618655.w851393 _ _ _))
    fun ⟨t, t0, v, v'⟩ => (⟨t, t0, w972854 v, w972854 v'⟩ : w341306.w618655.w787591 _ _ _)
  refine ⟨κ, n, hn, m, hm, Sum.elim w (w ∘ s), fun o => o.elim g (fun i => g * z i) * w707046 D z ^ m,
    ⟨top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range Sum.inl (Sum.elim w (w ∘ s))))), ty, ?_,
      ⟨Nat.pos_of_ne_zero fun e => w173738 (w317680.isEmpty_iff_isAlgebraic.1 ⟨fun i => by have := i.2; omega⟩), m0, (_root_.map_ne_zero j).2 w085608,
        Sum.forall.2 ⟨h3, fun i => h3 (s i)⟩, fun o => let ⟨t, t0, v, v'⟩ := h2 o; ⟨t, t0, w972854 v, w972854 v'⟩⟩,
      fun o p => w045350 k W fg (Fin n) _ D w357546 m _ p (w113447 o)⟩, hα, gen⟩
  convert w317680.1 using 2 with i
  exact (div_eq_iff w085608).2 (show g * z i * w707046 D z ^ m = _ by ring)

end w258468.w767456
