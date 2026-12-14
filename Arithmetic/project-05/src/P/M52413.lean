module
public import P.M62262

@[expose] public section

noncomputable section

namespace w387988

open MvPolynomial w804548 w207825

section w738162
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def w418377 (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) : Polynomial K :=
  aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)) G

private theorem w633623 (G : MvPolynomial (Fin 2) F) (u v : Fin 2 → K) (t : K) :
    (w418377 G u v).eval t = aeval (u + t • v) G := by
  have h := congrArg (fun φ => φ G) (MvPolynomial.comp_aeval
    (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
    ((Polynomial.aeval t).restrictScalars F))
  have hf : (fun e => (Polynomial.aeval t).restrictScalars F
      (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))) = u + t • v := by
    funext e
    change Polynomial.aeval t _ = _
    rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, mul_comm]
  simp only [AlgHom.coe_comp, Function.comp_apply] at h
  rw [hf] at h
  rw [w418377, ← Polynomial.coe_aeval_eq_eval, ← h]
  rfl

private theorem w240450 {G : MvPolynomial (Fin 2) F} {n : ℕ}
    (hG : G.IsHomogeneous n) (u v : Fin 2 → K) :
    (w418377 G u v).natDegree ≤ n ∧ (w418377 G u v).coeff n = aeval v G := by
  have hl : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).natDegree ≤ 1 := by
    intro e; compute_degree
  have hc : ∀ e, (Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e)).coeff 1 = v e := by
    intro e; simp
  have key : ∀ m ∈ G.support, (aeval (fun e => Polynomial.C (u e) + Polynomial.X *
      Polynomial.C (v e)) (monomial m (G.coeff m))).natDegree ≤ n ∧
      (aeval (fun e => Polynomial.C (u e) + Polynomial.X * Polynomial.C (v e))
        (monomial m (G.coeff m))).coeff n = aeval v (monomial m (G.coeff m)) := by
    intro m hm
    have hn := hG.degree_eq_sum_deg_support hm
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
      Fin.sum_univ_two] at hn
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two,
      Polynomial.algebraMap_apply]
    have hp0 := Polynomial.natDegree_pow_le_of_le (m 0) (hl 0)
    have hp1 := Polynomial.natDegree_pow_le_of_le (m 1) (hl 1)
    refine ⟨?_, ?_⟩
    · rw [hn]
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      simpa using Nat.add_le_add hp0 hp1
    · rw [hn, Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le
        (by simpa using hp0) (by simpa using hp1)]
      have e0 := Polynomial.coeff_pow_of_natDegree_le (m := m 0) (hl 0)
      have e1 := Polynomial.coeff_pow_of_natDegree_le (m := m 1) (hl 1)
      simp only [mul_one, hc] at e0 e1
      rw [e0, e1]
  have hsum : w418377 G u v = ∑ m ∈ G.support, aeval (fun e => Polynomial.C (u e) +
      Polynomial.X * Polynomial.C (v e)) (monomial m (G.coeff m)) := by
    rw [w418377]
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (key m hm).1
  · rw [hsum, Polynomial.finsetSum_coeff]
    conv_rhs => rw [G.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m hm => (key m hm).2

end w738162

section Points
variable {K : Type} [Field K]

open Classical in
private def w226800 (x : Fin 2 → K) : Option K := if x 1 = 0 then none else some (x 0 / x 1)

private def w243112 : Option K → Fin 2 → K
  | none => ![1, 0]
  | some t => ![t, 1]

private theorem w613738 (p : Option K) : w243112 p ≠ 0 := by
  intro h
  cases p
  · simpa [w243112] using congrFun h 0
  · simpa [w243112] using congrFun h 1

private theorem w512902 (p : Option K) : w226800 (w243112 p) = p := by
  cases p <;> simp [w226800, w243112]

private theorem w798966 {c : K} (hc : c ≠ 0) (x : Fin 2 → K) :
    w226800 (c • x) = w226800 x := by
  by_cases h : x 1 = 0 <;> simp [w226800, h, hc, mul_div_mul_left]

private theorem w291003 {x : Fin 2 → K} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ x = c • w243112 (w226800 x) := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 => hx (funext fun e => by fin_cases e <;> assumption)
    refine ⟨x 0, h0, funext fun e => ?_⟩
    fin_cases e <;> simp [w226800, w243112, h1]
  · refine ⟨x 1, h1, funext fun e => ?_⟩
    fin_cases e
    · simp [w226800, w243112, h1, mul_div_cancel₀ _ h1]
    · simp [w226800, w243112, h1]

private theorem w089762 (p q : Option K) :
    w668485 (w243112 p) (w243112 q) = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [w668485, w243112, sub_eq_zero]

private theorem w183822 {x y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    w226800 x = w226800 y ↔ w668485 x y = 0 := by
  obtain ⟨a, ha, hxa⟩ := w291003 hx
  obtain ⟨b, hb, hyb⟩ := w291003 hy
  have : w668485 x y = a * b * w668485 (w243112 (w226800 x))
      (w243112 (w226800 y)) := by
    conv_lhs => rw [hxa, hyb]
    simp only [w668485, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, mul_eq_zero, mul_eq_zero, w089762]
  simp [ha, hb]

private theorem w660375 {x : Fin 2 → K} (hx : x ≠ 0) (b : K) :
    w226800 x = some b ↔ x 0 = b * x 1 := by
  have h := w183822 hx (w613738 (some b))
  rw [w512902] at h
  rw [h, w668485, sub_eq_zero]
  simp [w243112, mul_comm]

end Points

namespace w804548
variable {F : Type} [Field F] {d : ℕ} (f : w804548 F d)

private theorem w778377 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) : f.w237381 x ≠ 0 :=
  fun h => hx (f.w863547 x fun e => congrFun h e)

private theorem w171626 (c : AlgebraicClosure F) (x : Fin 2 → AlgebraicClosure F) :
    f.w237381 (c • x) = c ^ d • f.w237381 x := by
  funext e
  exact w000119.w465852 (f.homogeneous e) c x

private def w535413 (p : Option (AlgebraicClosure F)) : Option (AlgebraicClosure F) :=
  w226800 (f.w237381 (w243112 p))

private theorem w192384 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    w226800 (f.w237381 x) = f.w535413 (w226800 x) := by
  obtain ⟨c, hc, hxc⟩ := w291003 hx
  conv_lhs => rw [hxc, w171626, w798966 (pow_ne_zero d hc)]
  rfl

private theorem w280141 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) (i : ℕ) :
    w226800 (f.w237381^[i] x) = f.w535413^[i] (w226800 x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      f.w192384 (w913783 f i hx), ih]

private theorem w634772 {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0)
    (y : Option (AlgebraicClosure F)) :
    f.w535413 (w226800 x) = y ↔ w668485 (f.w237381 x) (w243112 y) = 0 := by
  rw [← f.w192384 hx, ← w183822 (f.w778377 hx)
    (w613738 y), w512902]

private def w809976 (w u v : Fin 2 → AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  Polynomial.C (w 1) * w418377 (f.form 0) u v - Polynomial.C (w 0) * w418377 (f.form 1) u v

private theorem w373772 (w u v : Fin 2 → AlgebraicClosure F) (t : AlgebraicClosure F) :
    (f.w809976 w u v).eval t = w668485 (f.w237381 (u + t • v)) w := by
  simp only [w809976, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    w633623, w668485, w237381]
  ring

private theorem w237717 (w u v : Fin 2 → AlgebraicClosure F) (k : ℕ) :
    (f.w809976 w u v).coeff k =
      w 1 * (w418377 (f.form 0) u v).coeff k - w 0 * (w418377 (f.form 1) u v).coeff k := by
  simp [w809976]

private theorem w303960 {w u v : Fin 2 → AlgebraicClosure F}
    (h : w668485 (f.w237381 v) w ≠ 0) : (f.w809976 w u v).natDegree = d := by
  have h0 := w240450 (f.homogeneous 0) u v
  have h1 := w240450 (f.homogeneous 1) u v
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h0.1
    · exact (Polynomial.natDegree_C_mul_le _ _).trans h1.1
  · rw [w237717, h0.2, h1.2]
    convert h using 1
    simp only [w668485, w237381]
    ring

private theorem w668850 (hd : d ≠ 0) : Function.Surjective f.w535413 := by
  intro y
  have hw := w613738 y
  have hn := w613738 (none : Option (AlgebraicClosure F))
  by_cases h : w668485 (f.w237381 (w243112 none)) (w243112 y) = 0
  · refine ⟨none, ?_⟩
    rw [← w512902 (none : Option (AlgebraicClosure F))]
    exact (f.w634772 hn y).2 h
  · have w795580 := f.w303960 (u := w243112 (some 0)) h
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
      (f.w809976 (w243112 y) (w243112 (some 0)) (w243112 none)) (by
        intro h0
        exact hd (w795580.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0)))
    refine ⟨some t, ?_⟩
    have w573381 : w243112 (some 0) + t • w243112 none = w243112 (some t) := by
      funext e; fin_cases e <;> simp [w243112]
    rw [Polynomial.IsRoot, w373772, w573381] at ht
    rw [← w512902 (some t)]
    exact (f.w634772 (w613738 _) y).2 ht

end w804548

namespace w804548
variable {F : Type} [Field F] {d : ℕ} (f : w804548 F d)

private theorem w047558 {K : Type} [Field K] [IsAlgClosed K] {q : Polynomial K} {r : K}
    (h : ∀ t, q.eval t = 0 → t = r) :
    q = Polynomial.C q.leadingCoeff * (Polynomial.X - Polynomial.C r) ^ q.natDegree := by
  by_cases hq : q = 0
  · simp [hq]
  have hroots : q.roots = Multiset.replicate q.natDegree r := by
    rw [Multiset.eq_replicate]
    exact ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => h b ((Polynomial.mem_roots hq).1 hb)⟩
  conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q)
    IsAlgClosed.card_roots_eq_natDegree, hroots]
  simp [Multiset.map_replicate, Multiset.prod_replicate]

private theorem w837416 [CharZero F] (hd : 2 ≤ d)
    {y₁ y₂ y₃ : Option (AlgebraicClosure F)} (h₁ : w165175 f.w535413 y₁)
    (h₂ : w165175 f.w535413 y₂) (h₃ : w165175 f.w535413 y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃) : False := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  obtain ⟨x₁, hx₁⟩ := f.w668850 (by omega) y₁
  obtain ⟨x₂, hx₂⟩ := f.w668850 (by omega) y₂
  set u := w243112 x₁
  set v := w243112 x₂
  have huv : w668485 u v ≠ 0 := by
    rw [Ne, w089762]
    rintro rfl
    exact h12 (hx₁.symm.trans hx₂)
  have w557112 : ∀ t s : AlgebraicClosure F,
      w668485 (u + t • v) (u + s • v) = (s - t) * w668485 u v :=
    fun t s => by simp only [w668485, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have w706694 : ∀ t : AlgebraicClosure F, u + t • v ≠ 0 := by
    intro t h
    apply huv
    have := w557112 t (t + 1)
    rw [h] at this
    simpa [w668485] using this.symm
  have w432456 : ∀ (y : Option (AlgebraicClosure F)) (t : AlgebraicClosure F),
      (f.w809976 (w243112 y) u v).eval t = 0 ↔ f.w535413 (w226800 (u + t • v)) = y := by
    intro y t
    rw [w373772, f.w634772 (w706694 t)]
  have w313712 : ∀ y, w165175 f.w535413 y → ∀ t s : AlgebraicClosure F,
      (f.w809976 (w243112 y) u v).eval t = 0 → (f.w809976 (w243112 y) u v).eval s = 0 →
        s = t := by
    intro y hy t s ht hs
    have := (w183822 (w706694 t) (w706694 s)).1
      (hy _ _ ((w432456 y t).1 ht) ((w432456 y s).1 hs))
    rw [w557112] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right huv)
  have hlead : ∀ y, f.w535413 x₂ ≠ y → w668485 (f.w237381 v) (w243112 y) ≠ 0 := by
    intro y hy h
    apply hy
    rw [← w512902 x₂]
    exact (f.w634772 (w613738 x₂) y).2 h
  have hu : ∀ y, (f.w809976 (w243112 y) u v).eval 0 = 0 ↔ f.w535413 x₁ = y := by
    intro y
    rw [w432456, zero_smul, add_zero, w512902]
  have c₁ : (f.w809976 (w243112 y₁) u v).coeff 1 = 0 := by
    have hq := w047558 (fun t ht => w313712 y₁ h₁ 0 t ((hu y₁).2 hx₁) ht)
    rw [f.w303960 (hlead y₁ (hx₂.trans_ne (Ne.symm h12))), map_zero, sub_zero] at hq
    rw [hq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show (1 : ℕ) ≠ d by omega]
  have c₂ : (f.w809976 (w243112 y₂) u v).coeff 1 = 0 := by
    by_contra hc
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (f.w809976 (w243112 y₂) u v) fun h0 => hc (by
      rw [Polynomial.eq_C_of_degree_eq_zero h0, Polynomial.coeff_C]; simp)
    have h2 := h₂ _ _ ((w432456 y₂ t).1 ht) hx₂
    rw [← w512902 x₂, w183822 (w706694 t) (w613738 x₂)] at h2
    apply huv
    rw [← h2]
    simp only [w668485, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
    ring
  have w113983 := f.w303960 (u := u) (hlead y₃ (hx₂.trans_ne h23))
  have w339513 : f.w809976 (w243112 y₃) u v ≠ 0 := fun h => by
    simp [h] at w113983; omega
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root (f.w809976 (w243112 y₃) u v) fun h0 => by
    exact (by omega : d ≠ 0) (w113983.symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h0))
  have w551961 : τ ≠ 0 := by
    rintro rfl
    exact h13 (hx₁.symm.trans ((hu y₃).1 hτ))
  have c₃ : (f.w809976 (w243112 y₃) u v).coeff 1 =
      (f.w809976 (w243112 y₃) u v).leadingCoeff * ((-τ) ^ (d - 1) * d) := by
    have hq := w047558 (fun t ht => w313712 y₃ h₃ τ t hτ ht)
    rw [w113983, sub_eq_add_neg, ← map_neg] at hq
    conv_lhs => rw [hq]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_one_right]
  have c₃' : (f.w809976 (w243112 y₃) u v).coeff 1 ≠ 0 := by
    rw [c₃]
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 w339513)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 w551961)) (Nat.cast_ne_zero.2 (by omega)))
  have hrel :
      w668485 (w243112 y₂) (w243112 y₃) * (f.w809976 (w243112 y₁) u v).coeff 1 +
      w668485 (w243112 y₃) (w243112 y₁) * (f.w809976 (w243112 y₂) u v).coeff 1 +
      w668485 (w243112 y₁) (w243112 y₂) * (f.w809976 (w243112 y₃) u v).coeff 1 =
        0 := by
    simp only [w237717, w668485]
    ring
  rw [c₁, c₂, mul_zero, mul_zero, zero_add, zero_add] at hrel
  exact mul_ne_zero (by rw [Ne, w089762]; exact h12) c₃' hrel

end w804548

namespace w804548
variable {F : Type} [Field F] {d : ℕ} (f : w804548 F d)

private theorem w036116 (β : F) (s : ℕ) (t : AlgebraicClosure F) :
    Polynomial.aeval t (w754557 (f.w633258 β s)) = 0 ↔
      f.w535413^[s] (some t) = some (algebraMap F _ β) := by
  have w573381 : w243112 (some t) ≠ 0 := w613738 _
  rw [w250685, ← w512902 (some t), ← f.w280141 w573381,
    w660375 (w913783 f s w573381), ← w749381 f]
  simp [w633258, w243112, sub_eq_zero]

end w804548

private theorem w822832 {F K : Type} [Field F] [Field K] [Algebra F K] {t t' : K}
    (ht : IsIntegral F t) (ht' : IsIntegral F t') (h : minpoly F t ≠ minpoly F t') :
    IsCoprime (minpoly F t) (minpoly F t') :=
  (Irreducible.coprime_iff_not_dvd (minpoly.irreducible ht)).2 fun hd =>
    h (Polynomial.eq_of_monic_of_associated (minpoly.monic ht) (minpoly.monic ht')
      ((minpoly.irreducible ht).associated_of_dvd (minpoly.irreducible ht') hd))

namespace w206840

theorem w959970 : w931600 := by
  intro w523915 F _ _ d f β hd w965006
  classical
  have w964068 : ∃ γ, f.w535413^[2] γ = some (algebraMap F _ β) ∧
      γ ≠ some (algebraMap F _ β) := by
    obtain ⟨γ, w528902, hγ, w713276⟩ := w965006
    refine ⟨w226800 γ, ?_, ?_⟩
    · rw [← f.w280141 w528902,
        w660375 (w913783 f 2 w528902)]
      exact hγ
    · rwa [Ne, w660375 w528902]
  obtain ⟨i, hi, S, hS, hcard⟩ := w523915 _ f.w535413 _ (f.w668850 (by omega))
    (fun _ _ _ => f.w837416 hd) w964068 6
  set T := S.preimage some (Option.some_injective _).injOn
  have hT : ∀ t ∈ T, w554545 f.w535413 (some (algebraMap F _ β)) i (some t) :=
    fun t ht => hS _ (Finset.mem_preimage.1 ht)
  have hTcard : 5 ≤ T.card := by
    have hsub : S ⊆ insert none (T.image some) := by
      intro p hp
      cases p with
      | none => simp
      | some t => simp [T, hp]
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at this
    omega
  have hint : ∀ t : AlgebraicClosure F, IsIntegral F t := fun t => Algebra.IsIntegral.isIntegral t
  have w432456 : ∀ t ∈ T, Polynomial.aeval t (w754557 (f.w633258 β i)) = 0 :=
    fun t ht => (f.w036116 β i t).2 (hT t ht).1
  have hmonic : ∀ q ∈ T.image (minpoly F), q.Monic := by
    intro q hq
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.monic (hint t)
  have hcop : (↑(T.image (minpoly F)) : Set (Polynomial F)).Pairwise
      (Function.onFun IsCoprime id) := by
    intro q hq q' hq' w713276
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hq'
    exact w822832 (hint t) (hint t') w713276
  have hg : (∏ q ∈ T.image (minpoly F), q).Monic := Polynomial.monic_prod_of_monic _ _ hmonic
  refine ⟨i, by omega, ∏ q ∈ T.image (minpoly F), q, ?_, hg, ?_, ?_, ?_⟩
  · refine hTcard.trans ?_
    have hsub : T ⊆ (Polynomial.map (algebraMap F (AlgebraicClosure F))
        (∏ q ∈ T.image (minpoly F), q)).roots.toFinset := by
      intro t ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hg.map _).ne_zero, Polynomial.IsRoot,
        Polynomial.eval_map_algebraMap, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem _ ht) (minpoly.aeval F t)
    refine (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
    exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · refine Polynomial.separable_prod' (fun q hq q' hq' w713276 => hcop hq hq' w713276) fun q hq => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
    exact (minpoly.irreducible (hint t)).separable
  · refine Finset.prod_dvd_of_coprime hcop fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact minpoly.dvd F t (w432456 t ht)
  · intro s hs
    refine IsCoprime.prod_left fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine (Irreducible.coprime_iff_not_dvd (minpoly.irreducible (hint t))).2 fun hdvd => ?_
    exact (hT t ht).2.1 s hs ((f.w036116 β s t).1
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval F t)))

end w206840

end w387988
