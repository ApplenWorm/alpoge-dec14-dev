import Mathlib
set_option autoImplicit false

open MvPolynomial ChevalleyThm.MvPolynomialC PrimeSpectrum

namespace w258468.w144492
variable {k : Type} [Field k] {N σ : ℕ}

theorem v387518 : Computable fun σ : ℕ => (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1) := by
  have w857491 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have t : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 * x.2.2.2 * (x.1 + 2) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
  have r := Primrec.nat_rec' (f := fun σ : ℕ => σ + 1) (g := fun σ : ℕ => ((σ + 1) ^ σ + 1 + (σ + 1), 1))
    (h := fun (σ : ℕ) (y : ℕ × ℕ × ℕ) => (y.2.1 * y.2.2 * (σ + 2), (y.2.1 * y.2.2 * (σ + 2)) ^ (y.2.1 * y.2.2 * (σ + 2)) * y.2.2))
    Primrec.succ ((Primrec.nat_add.comp (Primrec.succ.comp (w857491.comp Primrec.succ Primrec.id)) Primrec.succ).pair (Primrec.const 1))
    (t.pair (Primrec.nat_mul.comp (w857491.comp t t) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
  have e : ∀ K D n : ℕ, (n.rec (motive := fun _ => ℕ × ℕ) (K, 1) fun _ y => (y.1 * y.2 * D, (y.1 * y.2 * D) ^ (y.1 * y.2 * D) * y.2)) =
      (numBound K (fun _ => D) n, degBound K (fun _ => D) n) := fun K D n => by
    induction n with
    | zero => rw [numBound_zero, degBound_zero]; rfl
    | succ n ih =>
      rw [degBound_succ, numBound_succ]
      exact congrArg (fun y : ℕ × ℕ => (y.1 * y.2 * D, (y.1 * y.2 * D) ^ (y.1 * y.2 * D) * y.2)) ih
  exact ((Primrec.nat_mul.comp Primrec.succ (Primrec.snd.comp r)).of_eq fun σ =>
    congrArg (fun y : ℕ × ℕ => (σ + 1) * y.2) (e ((σ + 1) ^ σ + 1 + (σ + 1)) (σ + 2) (σ + 1))).to_comp

theorem mono (K : ℕ) (D : ℕ → ℕ) : Monotone (degBound K D) := monotone_nat_of_le_succ fun n => by
  rw [degBound_succ]
  exact Nat.le_mul_of_pos_left _ Nat.pow_self_pos

theorem w312980 (T : Set (MvPolynomial (Fin N) k)) (h : ∀ A ∈ T, A.totalDegree ≤ σ) : ∃ n ≤ (σ + 1) ^ N, ∃ g : Fin n → MvPolynomial (Fin N) k,
    (∀ i, g i ∈ T) ∧ ∀ x, (∀ i, eval x (g i) = 0) → ∀ A ∈ T, eval x A = 0 := by
  let b := fun w : Fin N → Fin (σ + 1) => monomial (Finsupp.equivFunOnFinite.symm fun i => (w i : ℕ)) (1 : k)
  have l : Submodule.span k T ≤ Submodule.span k (Set.range b) := Submodule.span_le.2 fun A m => by
    rw [A.as_sum]
    refine sum_mem fun α a => ?_
    rw [← mul_one (A.coeff α), ← smul_eq_mul, ← smul_monomial]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨α i, Nat.lt_succ_of_le
      (((monomial_le_degreeOf i a).trans (degreeOf_le_totalDegree _ _)).trans (h A m))⟩, by simp [b]⟩)
  have := Module.Finite.span_of_finite k (Set.finite_range b)
  have := Submodule.finiteDimensional_of_le l
  obtain ⟨g, m, e, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k T
  refine ⟨_, ((Submodule.finrank_mono l).trans (finrank_range_le_card b)).trans_eq (by simp), g, m, fun x z A a => ?_⟩
  exact (Submodule.span_le (p := LinearMap.ker (aeval x : _ →ₐ[k] k).toLinearMap)).2 (Set.range_subset_iff.2 z) (e.ge (Submodule.subset_span a))

theorem w029846 (b : MvPolynomial (Fin N) k) (P : MvPolynomial (Fin (N + 1)) k) : ∃ (n : ℕ) (Q : MvPolynomial (Fin N) k),
    ∀ (M : Type) [Field M] [Algebra k M] (x : Fin (N + 1) → M), aeval (x ∘ Fin.succ) b * x 0 = 1 →
      aeval x P * aeval (x ∘ Fin.succ) b ^ n = aeval (x ∘ Fin.succ) Q := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun M _ _ x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n, Q, h⟩ := hp
    obtain ⟨n', Q', h'⟩ := hq
    exact ⟨n + n', Q * b ^ n' + Q' * b ^ n, fun M _ _ x e => by
      simp only [map_add, map_mul, map_pow, ← h M x e, ← h' M x e]; ring⟩
  | mul_X p i hp =>
    obtain ⟨n, Q, h⟩ := hp
    refine Fin.cases ⟨n + 1, Q, fun M _ _ x e => ?_⟩ (fun j => ⟨n, Q * X j, fun M _ _ x e => ?_⟩) i
    · rw [map_mul, aeval_X, ← h M x e]; linear_combination aeval x p * aeval (x ∘ Fin.succ) b ^ n * e
    · rw [map_mul, map_mul, aeval_X, aeval_X, ← h M x e, mul_right_comm]; rfl

theorem w209979 {P : MvPolynomial (Fin N) k} (h : P.totalDegree ≤ σ) : P.degrees ≤ σ • Finset.univ.val := Multiset.le_iff_count.2 fun i => by
  rw [← degreeOf_def, Multiset.count_nsmul, Multiset.count_univ, mul_one]
  exact (degreeOf_le_totalDegree _ _).trans h

theorem w995356 {P : MvPolynomial (Fin N) k} (h : P.totalDegree ≤ σ) : (rename Fin.succ P * X 0).totalDegree ≤ σ + 1 :=
  (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans h) (totalDegree_X _).le)

theorem v537254 [IsAlgClosed k] (hN : N ≤ σ) (T : Set (MvPolynomial (Fin N) k)) (hT : ∀ A ∈ T, A.totalDegree ≤ σ) {L : Type} [Field L] [Algebra k L]
    (ξ : Fin N → L) (h : ∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 ↔ ∀ x ∈ {x | ∀ A ∈ T, eval x A = 0}, eval x P = 0)
    (b : MvPolynomial (Fin N) k) (hb : b.totalDegree ≤ σ) (w277002 : aeval ξ b ≠ 0) {s : ℕ} (hs : s ≤ σ + 1) (a : Fin s → MvPolynomial (Fin N) k)
    (ha : ∀ i, (a i).totalDegree ≤ σ) (dep : ¬ AlgebraicIndependent k fun i => aeval ξ (a i) / aeval ξ b) :
    ∃ A ≠ (0 : MvPolynomial (Fin s) k), A.totalDegree ≤ (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1) ∧
      aeval (fun i => aeval ξ (a i) / aeval ξ b) A = 0 := by
  obtain ⟨n, hn, g, w894435, w683415⟩ := w312980 T hT
  let f : MvPolynomial (Fin s) k →ₐ[k] MvPolynomial (Fin (N + 1)) k := aeval fun i => rename Fin.succ (a i) * X 0
  let G : Fin (n + 1) → MvPolynomial (Fin (N + 1)) k := Fin.cons (rename Fin.succ b * X 0 - 1) fun i => rename Fin.succ (g i)
  obtain ⟨U, hU, w116464⟩ := chevalley_mvPolynomial_mvPolynomial f (n + 1) ((σ + 1) • Finset.univ.val) {⟨1, n + 1, G⟩}
    (fun C m => by rw [Finset.mem_singleton.1 m]) (fun C m => by
      rw [Finset.mem_singleton.1 m]
      exact Fin.cases (w209979 ((totalDegree_sub _ _).trans (max_le (w995356 hb) (by simp)))) fun i =>
        w209979 ((totalDegree_rename_le _ _).trans ((hT _ (w894435 i)).trans σ.le_succ))) fun i => w209979 (by rw [aeval_X]; exact w995356 (ha i))
  have w542968 : ∀ q : PrimeSpectrum _, q ∈ ConstructibleSetData.toSet {⟨1, n + 1, G⟩} ↔ ∀ i, G i ∈ q.asIdeal := fun q => by
    simp [ConstructibleSetData.toSet, BasicConstructibleSetData.toSet, Set.range_subset_iff]
  let w005195 : Fin (N + 1) → L := Fin.cons (aeval ξ b)⁻¹ ξ
  have w160708 : ∀ A, aeval w005195 (f A) = aeval (fun i => aeval ξ (a i) / aeval ξ b) A := fun A => by
    rw [comp_aeval_apply]
    exact congrArg (fun y => aeval y A) (funext fun i => by rw [map_mul, aeval_rename, aeval_X, div_eq_mul_inv]; rfl)
  have e1 : aeval (w005195 ∘ Fin.succ) b * w005195 0 = 1 := mul_inv_cancel₀ w277002
  obtain ⟨C, w922812, c1, c2⟩ := Set.mem_iUnion₂.1 (hU.le ⟨⟨RingHom.ker (aeval w005195 : _ →ₐ[k] L), RingHom.ker_isPrime _⟩, (w542968 _).2 (Fin.cases
    (show aeval w005195 (rename Fin.succ b * X 0 - 1) = 0 by rw [map_sub, map_mul, aeval_rename, aeval_X, e1, map_one, sub_self])
    fun i => (aeval_rename _ _ _).trans ((h _).2 fun x m => m _ (w894435 i))), rfl⟩)
  by_cases z : ∀ i, C.g i = 0
  · obtain ⟨q, w246276, eq⟩ := hU.ge (Set.mem_iUnion₂.2 ⟨C, w922812, show (⊥ : PrimeSpectrum _) ∈ C.toSet from ⟨Set.range_subset_iff.2 z,
      fun x => c2 (Set.singleton_subset_iff.2 ((show C.f = 0 from x (Set.mem_singleton _)) ▸ zero_mem _))⟩⟩)
    refine absurd (algebraicIndependent_iff.2 fun A hA => ?_) dep
    suffices f A ∈ q.asIdeal from (congrArg PrimeSpectrum.asIdeal eq).le this
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) q.asIdeal]
    intro x hx
    have w507285 := fun i => hx _ ((w542968 q).1 w246276 i)
    have e2 : aeval (x ∘ Fin.succ) b * x 0 = 1 := by
      have : aeval x (rename Fin.succ b * X 0 - 1) = 0 := w507285 0
      rwa [map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero] at this
    obtain ⟨m, Q, hQ⟩ := w029846 b (f A)
    have q0 := (h Q).1 ((hQ L w005195 e1).symm.trans (by rw [w160708, hA, zero_mul])) (x ∘ Fin.succ)
      (w683415 _ fun i => (aeval_rename Fin.succ x (g i)).symm.trans (w507285 i.succ))
    exact (mul_eq_zero.1 ((hQ k x e2).trans q0)).resolve_right (pow_ne_zero _ (left_ne_zero_of_mul_eq_one e2))
  obtain ⟨i, hi⟩ := not_forall.1 z
  refine ⟨C.g i, hi, Finset.sup_le fun α m => ?_, (w160708 _).symm.trans (c1 ⟨i, rfl⟩)⟩
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => (monomial_le_degreeOf j m).trans ((w116464 C w922812).2 i j)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  refine Nat.mul_le_mul hs ((degBound_le_degBound (add_le_add (Nat.succ_le_succ (hn.trans (Nat.pow_le_pow_right σ.succ_pos hN))) hs) _
    fun j _ => ?_).trans (mono _ _ (Nat.succ_le_succ hN)))
  have := Nat.mul_le_mul_left (σ + 1) (Multiset.nodup_iff_count_le_one.1 ((Finset.univ (α := Fin (N + 1))).nodup.map Fin.val_injective) j)
  rw [Multiset.map_nsmul, Multiset.count_nsmul]
  omega

theorem v044035 [IsAlgClosed k] (hN : N ≤ σ) (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L)
    (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (c : ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ σ) ∧ X = {x | ∀ A ∈ T, eval x A = 0})
    (h : ∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (ha : ∀ i, (a i).totalDegree ≤ σ) (hb : b.totalDegree ≤ σ)
    (s : ℕ) (hs : s ≤ Fintype.card (Fin σ) + 1) (l : Fin s → L)
    (hl : ∀ i, l i ∈ Submodule.span k (Set.range fun i => aeval ξ (a i) / aeval ξ b)) (dep : ¬ AlgebraicIndependent k l) :
    ∃ A ≠ (0 : MvPolynomial (Fin s) k), A.totalDegree ≤ (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1) ∧
      aeval l A = 0 := by
  obtain ⟨T, hT, rfl⟩ := c
  rw [Fintype.card_fin] at hs
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hl i)
  by_cases w277002 : aeval ξ b = 0
  · obtain rfl : (fun _ => aeval ξ (0 : MvPolynomial (Fin N) k) / aeval ξ (1 : MvPolynomial (Fin N) k)) = l :=
      funext fun i => by simp [← hc, w277002]
    exact v537254 hN T hT ξ h 1 (by simp) (by simp) hs (fun _ => 0) (by simp) dep
  · obtain rfl : (fun i => aeval ξ (∑ j, c i j • a j) / aeval ξ b) = l := funext fun i => by
      simp only [← hc, map_sum, map_smul, Finset.sum_div, smul_div_assoc]
    exact v537254 hN T hT ξ h b hb w277002 hs _ (fun i => totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans (ha j)) dep

end w258468.w144492
