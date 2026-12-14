import P.M84563
import P.M74797
import P.M50168
import P.M06560

set_option autoImplicit false
noncomputable section
namespace w056784.K
open MvPolynomial Finset w810138 w810138.w250134 w902030.w682469
open w299695 (w524132 E)
open w228282 (w570889)
open w810138.w468798 (w612121)
open w598703 (w627172)

variable {κ σ ι L : Type} [Field L] [CharZero L]

theorem w872036 {v : σ → L} {P : MvPolynomial σ ℤ} (h0 : P ≠ 0) (h : aeval v P = 0) : ¬ AlgebraicIndependent ℚ v :=
  fun u => h0 ((u.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P h)

theorem w286243 {v : σ → L} {w : σ → ℂ} (h : ∀ f : MvPolynomial σ ℤ, aeval v f = 0 → aeval w f = 0)
    (u : AlgebraicIndependent ℚ w) : AlgebraicIndependent ℚ v :=
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  (algebraicIndependent_iff.2 fun f a => by_contra fun b => w872036 b (h f a) u).extendScalars ℚ

theorem v957874 {R : ℕ} (h : 1 ≤ R) (i j : σ) : w418758 (X i - X j) R (2 ^ R) :=
  ((w418758.X _).v121055 (w418758.X _)).mono h (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))

theorem w913590 [Fintype σ] {v : σ → L} (h : AlgebraicIndependent ℚ v) : Fintype.card σ ≤ w627172 ℚ v := w533814 v id h

theorem w220534 [Algebra ℂ L] [Fintype κ] {S : κ → ℂ} {R : ℕ} (hR : 1 ≤ R) {I : Finset κ}
    (w399631 : AlgebraicIndependent ℚ fun l : I => S l) {y : κ → L}
    (t : w385834 R (Sum.elim (fun l : I => S l) S) (Sum.elim (fun l : I => algebraMap ℂ L (S l)) y)) (h : w627172 ℚ y ≤ I.card)
    (i : κ) : y i = algebraMap ℂ L (S i) := by
  have d : ¬ AlgebraicIndependent ℚ fun o : Option I => o.elim (y i) fun l => algebraMap ℂ L (S l) := fun u => by
    have := (w913590 u).trans ((w510821.R.w718298 (g := y) (by
      rintro (_ | l)
      · exact w768784 _ ⟨i, rfl⟩
      · have := t.2 _ (v957874 hR (.inr l.1) (.inl l)) (by simp)
        rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at this
        exact w768784 _ ⟨l, this⟩)).trans h)
    rw [Fintype.card_option, Fintype.card_coe] at this
    omega
  rw [algebraicIndependent_iff, not_forall] at d
  obtain ⟨G, g⟩ := d
  obtain ⟨g1, g2⟩ := Classical.not_imp.1 g
  have e : (algebraMap ℂ L).comp (aeval fun l : I => S l : _ →ₐ[ℚ] ℂ).toRingHom =
      (aeval fun l : I => algebraMap ℂ L (S l) : _ →ₐ[ℚ] L).toRingHom :=
    ringHom_ext' (Subsingleton.elim _ _) fun l => by simp
  rw [w788286, ← e, ← Polynomial.eval₂_map, ← Polynomial.aeval_def] at g1
  have al : IsAlgebraic ℂ (y i) := ⟨_, (Polynomial.map_ne_zero_iff (algebraicIndependent_iff_injective_aeval.1 w399631)).2
    ((map_ne_zero_iff _ (optionEquivLeft ℚ I).injective).2 g2), g1⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ _
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible al.isIntegral))
  have := t.1 (X (.inr i) - C c) (by rw [map_sub, aeval_X, aeval_C, hc, Sum.elim_inr, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
  exact hc.symm.trans (congrArg _ this.symm)

theorem w030283 (cut : w299695.Q.w551450) [Fintype κ] (S : κ → ℂ) {R : ℕ} (hR : w524132 R) (hκ : Fintype.card κ ≤ R)
    (h : ∀ (L : Type) [Field L] [CharZero L] [Algebra ℂ L] (y : κ → L), w385834 R S y → w627172 ℚ y ≤ w627172 ℚ S) :
    ∃ 𝓔 : Finset (MvPolynomial κ ℤ), (∀ f ∈ 𝓔, w418758 f (E 5 (E 2 R)) (2 ^ E 5 (E 2 R)) ∧ aeval S f = 0) ∧
      ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval x f = 0 := by
  obtain ⟨I, w674330, w399631, -⟩ := w510821.R.v469795 (k := ℚ) S
  exact cut κ I S Subtype.val (E 2 R) (hR.E 2) (hκ.trans (w299695.w633640 2 R)) w399631 fun i => by
    obtain ⟨f, f1, f2, k, w207706⟩ := w701904 hR ((Fintype.card_subtype_le _).trans hκ) hκ (a := fun l : I => S l) (b := S)
      (j := i) fun L _ _ y t =>
        have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
        w220534 (le_trans (by norm_num) hR) w399631 t ((h L y (t.comp le_rfl .inr)).trans w674330.ge) i
    refine ⟨f, fun e => w207706 (by rw [e, map_zero, Polynomial.coeff_zero, map_zero]), f1, ?_⟩
    rw [← f2]
    exact congrArg (aeval · f) (_root_.funext fun o => by cases o <;> rfl)

theorem w683382 [Fintype ι] {n : ℕ} {u : σ → L} (hu : AlgebraicIndependent ℚ u) (B : ι → L)
    (h : ∀ c : Fin (n + 1) → ι, ¬ AlgebraicIndependent ℚ (Sum.elim (B ∘ c) u)) : ∃ J : Finset ι, J.card ≤ n ∧
      ∀ s : Set L, (∀ i, u i ∈ s) → (∀ c ∈ J, B c ∈ s) → ∀ c, B c ∈ w190958 ℚ s := by
  obtain ⟨J, -, w630743, w367541⟩ := w510821.R.v469795 (k := IntermediateField.adjoin ℚ (Set.range u)) B
  refine ⟨J, not_lt.1 fun v => h _ (hu.sumElim_of_tower (Set.range_subset_iff.2 fun i =>
    ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩) (w630743.comp _ (J.equivFin.symm.injective.comp
      (Fin.castLE_injective (Nat.succ_le_of_lt v))))), fun s a b c => w414177 (Set.union_subset
    (Set.range_subset_iff.2 fun i => w768784 _ (a i)) (Set.range_subset_iff.2 fun i : J => w768784 _ (b i i.2)))
      (w172242.2 ?_)⟩
  rw [← IntermediateField.adjoin_adjoin_left]
  exact w367541 c

def w881442 {r : ℕ} (p : w612121 r) : Option (Fin 3 × ι) → Option (w570889 r × ι) :=
  Option.map (Prod.map ![none, some ⟨(p.1.1, p.1.1), le_rfl⟩, some ⟨(p.1.2, p.1.2), le_rfl⟩] id)

theorem w826648 [Algebra ℂ L] [Fintype ι] [Fintype σ] {g r R d N : ℕ} {S : Option (w570889 r × ι) → ℂ} {f : σ → ι}
    (h0 : AlgebraicIndependent ℚ fun i => S (some (none, f i))) (w314287 : 0 < N) (w966260 : N ≤ R) (hz : S none ^ N = 1)
    (h1 : ∀ c, ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ w418758 P R (2 ^ R) ∧ aeval (fun o => S (some (none, o.elim c f))) P = 0)
    (h2 : ∀ o (c : Fin (g + 2) → ι), ∃ P : MvPolynomial (σ ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ w418758 P R (2 ^ R) ∧
      aeval (S ∘ Sum.elim (fun i => some (none, f i)) fun j => some (o, c j)) P = 0) (hd : 1 + d + d ≤ R)
    (h3 : ∀ p : w612121 r, p.1.1 ≠ p.1.2 → (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × ι)) ℤ, w418758 A d (2 ^ d) ∧ w418758 Q d (2 ^ d) ∧ aeval (S ∘ w881442 p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ w881442 p) A) = aeval (S ∘ w881442 p) Q)
    {y : Option (w570889 r × ι) → L} (h : w385834 R S y) : w627172 ℚ y ≤ Fintype.card σ + (r * g + Fintype.card (w612121 r)) := by
  classical
  have hu : AlgebraicIndependent ℚ fun i => y (some (none, f i)) :=
    w286243 (fun _ => (h.comp le_rfl fun i => some (none, f i)).int) h0
  obtain ⟨w847787, w630743, w367541⟩ := w683382 (n := 0) hu (fun c => y (some (none, c))) fun c v => by
    obtain ⟨P, p0, p1, p2⟩ := h1 (c 0)
    refine w872036 p0 ((h.comp le_rfl fun o : Option σ => some (none, o.elim (c 0) f)).2 P p1 p2) ?_
    convert v.comp (fun o : Option σ => o.elim (.inl 0) .inr) (by rintro (_ | a) (_ | b) <;> simp) using 1
    exact _root_.funext fun o => by cases o <;> rfl
  choose J w456038 w475049 w303567 using fun p : w612121 r => show ∃ J : Finset ι, J.card ≤ (if p.1.1 = p.1.2 then g else 0) + 1 ∧
      (p.1.1 = p.1.2 → ∀ s : Set L, (∀ i, y (some (none, f i)) ∈ s) → (∀ c ∈ J, y (some (some p, c)) ∈ s) →
        ∀ c, y (some (some p, c)) ∈ w190958 ℚ s) ∧ (p.1.1 ≠ p.1.2 → ∃ c ∈ J, S (some (some p, c)) ≠ 0) by
    split_ifs with e
    · refine (w683382 hu (fun c => y (some (some p, c))) fun c v => ?_).imp fun J a => ⟨a.1, fun _ => a.2, fun v => absurd e v⟩
      obtain ⟨P, p0, p1, p2⟩ := h2 (some p) c
      refine w872036 p0 ((h.comp le_rfl _).2 P p1 p2) ?_
      convert v.comp _ (Equiv.sumComm _ _).injective using 1
      exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    · exact (h3 p e).1.elim fun c a => ⟨{c}, le_rfl, fun v => absurd v e, fun _ => ⟨c, mem_singleton_self c, a⟩⟩
  obtain ⟨w, w247127, w187560⟩ : ∃ w : σ ⊕ (Σ p : w612121 r, J p) → L, (∀ i, y (some (none, f i)) ∈ Set.range w) ∧
      ∀ p, ∀ c ∈ J p, y (some (some p, c)) ∈ Set.range w := ⟨Sum.elim (fun i => y (some (none, f i)))
    fun q => y (some (some q.1, q.2)), fun i => ⟨.inl i, rfl⟩, fun p c v => ⟨.inr ⟨p, c, v⟩, rfl⟩⟩
  have a0 : y none ∈ w190958 ℚ (Set.range w) := by
    have := h.2 (X none ^ N - 1) ((((w418758.X _).pow _).v121055 (w418758.v122109.mono (Nat.zero_le _) le_rfl)).mono (by omega) (by
      rw [one_pow, one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))) (by simp [hz])
    rw [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at this
    exact w172242.2 (.of_pow w314287 (this ▸ isAlgebraic_one))
  have a1 := w367541 _ w247127 fun c v => absurd (card_pos.2 ⟨c, v⟩) (by omega)
  refine (w658368 y w ?_).trans ?_
  · rintro (_ | ⟨_ | p, c⟩)
    · exact a0
    · exact a1 c
    by_cases e : p.1.1 = p.1.2
    · exact w475049 p e _ w247127 (w187560 p) c
    obtain ⟨c', c1, c2⟩ := w303567 p e
    obtain ⟨t, t0, t1⟩ := (h3 p e).2
    obtain ⟨A, Q, w747348, w583709, w462446, w810668⟩ := t1 c
    obtain ⟨A', Q', d1, d2, d3, w485701⟩ := t1 c'
    have m : ∀ P : MvPolynomial (Option (Fin 3 × ι)) ℤ, aeval (y ∘ w881442 p) P ∈ w190958 ℚ (Set.range w) := w713358 _ (by
      rintro (_ | ⟨i, c⟩)
      · exact a0
      · fin_cases i
        exacts [a1 c, w475049 _ rfl _ w247127 (w187560 _) c, w475049 _ rfl _ w247127 (w187560 _) c])
    have w057762 : ∀ {P : MvPolynomial (Option (Fin 3 × ι)) ℤ}, w418758 P d (2 ^ d) → w418758 (rename (w881442 p) P) d (2 ^ d) :=
      fun v t ρ a b => by rw [aeval_rename]; exact v _ ρ a fun i => b _
    have := h.2 _ (w264953 (((((w418758.X (some (some p, c))).mul (w057762 w747348)).mul (w057762 d2)).v121055 (((w418758.X (some (some p, c'))).mul
      (w057762 d1)).mul (w057762 w583709))).mono le_rfl (le_of_eq (by ring))) hd) (by
        simp only [map_sub, map_mul, aeval_X, aeval_rename]
        rw [← w810668, ← w485701]; ring)
    simp only [map_sub, map_mul, aeval_X, aeval_rename] at this
    rw [sub_eq_zero, mul_assoc, ← eq_div_iff (mul_ne_zero (mt (h.comp le_rfl _).int w462446)
      (mt (h.comp le_rfl _).int (w485701.symm.trans_ne (mul_ne_zero t0 (mul_ne_zero c2 d3)))))] at this
    rw [this]
    exact div_mem (mul_mem (mul_mem (w768784 _ (w187560 p c' c1)) (m _)) (m _)) (mul_mem (m _) (m _))
  · rw [Fintype.card_sum, Fintype.card_sigma]
    refine Nat.add_le_add_left ((sum_le_sum fun p _ => (Fintype.card_coe _).trans_le (w456038 p)).trans ?_) _
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ((card_le_card_of_injOn (fun p => p.1.1) (fun _ _ => mem_univ _)
      fun p a q b e => Subtype.ext (Prod.ext e ?_)).trans_eq (card_fin r))) _
    exact (mem_filter.1 a).2.symm.trans (e.trans (mem_filter.1 b).2)

theorem v159054 (K : Type) [Field K] [Algebra K ℂ] [Countable K] : ∃ s : ℂ, Transcendental K s :=
  not_forall.1 fun h => not_countable_complex ((Algebraic.countable K ℂ).mono fun s _ => h s)

theorem w276172 [Fintype σ] {ρ : σ → ℂ} (h : AlgebraicIndependent ℚ ρ) :
    ∃ s : ℂ, AlgebraicIndependent ℚ fun o : Option σ => s * o.elim 1 ρ := by
  have := w510821.R.w455873 (k := ℚ) (Set.countable_range ρ)
  obtain ⟨s, hs⟩ := v159054 (IntermediateField.adjoin ℚ (Set.range ρ))
  have s0 : s ≠ 0 := fun e => hs (e ▸ isAlgebraic_zero)
  have s1 : s ∈ w190958 ℚ (Set.range fun o : Option σ => s * o.elim 1 ρ) := w768784 _ ⟨none, mul_one s⟩
  refine ⟨s, w510821.R.w905904 (le_trans (by simp [add_comm]) ((w533814 _ id (h.sumElim_of_tower
    (Set.range_subset_iff.2 fun i => ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩)
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => s)).2 hs))).trans (w510821.R.w718298
      (Sum.rec (fun _ => s1) fun i => ?_))))⟩
  rw [Sum.elim_inr, ← mul_div_cancel_left₀ (ρ i) s0]
  exact div_mem (w768784 _ ⟨some i, rfl⟩) s1

theorem w242902 {k : Type} [Field k] [Algebra k ℂ] (z : k) (x : κ → ℂ) (f : MvPolynomial (Option κ) ℤ) :
    aeval x (aeval (fun o : Option κ => (o.elim (C z) X : MvPolynomial κ k)) f) =
      aeval (fun o : Option κ => o.elim (algebraMap k ℂ z) x) f :=
  (comp_aeval_apply _ (aeval x : MvPolynomial κ k →ₐ[k] ℂ).toRingHom.toIntAlgHom f).trans
    (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))

theorem w234331 [Finite κ] {A : Type} {Y : Set A} {θ : A → κ → ℂ} {p : A} (gen : Y ⊆ F.v807956 Y θ F.w340002 p) {ζ : ℂ}
    (hz : ζ ∈ F.w340002) : ∃ s ≠ 0, ∀ f : MvPolynomial (Option κ) ℤ, aeval (fun o => o.elim ζ fun k => s * θ p k) f = 0 →
      ∀ T ∈ Y, ∀ t, aeval (fun o => o.elim ζ fun k => t * θ T k) f = 0 := by
  classical
  have : Countable F.w340002 := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
  have := w510821.R.w455873 (k := F.w340002) (Set.countable_range (θ p))
  have hm := fun k => IntermediateField.subset_adjoin F.w340002 _ (Set.mem_range_self (f := θ p) k)
  generalize IntermediateField.adjoin F.w340002 (Set.range (θ p)) = K at *
  obtain ⟨s, hs⟩ := v159054 K
  refine ⟨s, fun e => hs (e ▸ isAlgebraic_zero), fun f h T hT t => (w242902 (⟨ζ, hz⟩ : F.w340002) _ f).symm.trans ?_⟩
  replace h := (w242902 (⟨ζ, hz⟩ : F.w340002) _ f).trans h
  generalize aeval (fun o : Option κ => (o.elim (C ⟨ζ, hz⟩) X : MvPolynomial κ F.w340002)) f = Q at h ⊢
  have h0 := comp_aeval_apply (fun k => Polynomial.X * Polynomial.C (⟨_, hm k⟩ : K))
    ((Polynomial.aeval s).restrictScalars F.w340002) Q
  simp only [AlgHom.coe_restrictScalars', map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  have h1 := w299695.X.w429538 (transcendental_iff.1 hs _ (h0.trans h))
  rw [← sum_homogeneousComponent Q, map_sum]
  refine sum_eq_zero fun n _ => ?_
  have h2 := homogeneousComponent_isHomogeneous n Q
  rw [w299695.X.w835049 h2]
  refine mul_eq_zero_of_right _ ((gen hT).2 (fun τ => aeval (θ τ) (homogeneousComponent n Q)) ⟨n, _,
    h2.map (algebraMap F.w340002 ℂ), fun m => by rw [coeff_map]; exact Subtype.prop _,
    _root_.funext fun τ => (eval_map _ _ _).symm⟩ ?_)
  exact (comp_aeval_apply (fun k => (⟨_, hm k⟩ : K)) K.val _).symm.trans (by rw [h1 n, map_zero])

theorem v467982 {ζ : ℂ} {Q : MvPolynomial κ ℂ} (h : ∀ m, Q.coeff m ∈ Subfield.closure {ζ}) :
    ∃ b ≠ 0, ∃ f : MvPolynomial (Option κ) ℤ, ∀ x, aeval (fun o : Option κ => o.elim ζ x) f = b * eval x Q := by
  let φ : MvPolynomial (Option κ) ℤ →+* MvPolynomial κ ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have w295574 : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
    obtain ⟨u, hu, v, w573381, w⟩ := Subfield.mem_closure_iff.1 (h m)
    obtain rfl | v0 := eq_or_ne v 0
    · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
    refine ⟨v, v0, xC v w573381, ?_⟩
    rw [monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
    exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (w295574 i) _)
  obtain ⟨b, w277002, -, f, w747348⟩ := sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
    (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, w277002, w747348, w583709⟩ =>
      ⟨a * b, mul_ne_zero a0 w277002, by
        rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
        exact ⟨mul_mem w747348 a1, add_mem (mul_mem w747348 a2) (mul_mem a1 w583709)⟩⟩)
    ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
  rw [← Q.as_sum] at w747348
  exact ⟨b, w277002, f, fun x => (w242902 ζ x f).symm.trans ((congrArg (eval x) w747348).trans (by rw [map_mul, eval_C]))⟩

end w056784.K
