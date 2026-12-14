import P.M87876

set_option autoImplicit false
noncomputable section
namespace w259781.w547503
open IntermediateField E291425 Module
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem w209979 (X : w877358 k E →₀ ℕ) {T : Finset (w877358 k E)} (h : X.support ⊆ T) : (X.degree : ℤ) = ∑ v ∈ T, (X v : ℤ) := by
  rw [show X.degree = ∑ v ∈ X.support, X v from rfl, Finset.sum_subset h fun v _ m => Finsupp.notMem_support_iff.1 m, Nat.cast_sum]
theorem w858857 (v : w877358 k E) (n : ℤ) : v.w961495 (v.w405995 ^ n) n := v.w520643.2 (Or.inr (by simp))
variable [IsAlgClosed k] [CharZero k] [w030724 k E]
theorem w684590 {n : ℕ} {f : Fin n → E} (li : LinearIndependent k f) {a : w877358 k E → ℤ} (h : ∀ i (v : w877358 k E), v.w961495 (f i) (a v)) (D : w877358 k E →₀ ℕ) (l : D.degree < n) :
    ∃ g ≠ (0 : E), ∀ v : w877358 k E, v.w961495 g (D v + a v) := by
  choose α hα using fun (v : w877358 k E) i => v.v891008 (D v) (f i * v.w405995 ^ (-a v)) (((h i v).mul (w858857 v _)).mono (add_neg_cancel _).ge)
  have w110838 : ¬ LinearIndependent k fun i (p : Σ v : D.support, Fin (D v)) => α p.1 i p.2 := fun q => by
    have c := q.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_fin] at c
    simp only [Fintype.card_fin] at c
    rw [Finset.sum_coe_sort D.support fun v => D v] at c
    exact l.not_ge c
  obtain ⟨c, z, i₀, c0⟩ := Fintype.not_linearIndependent_iff.1 w110838
  refine ⟨∑ i, c i • f i, fun q => c0 (Fintype.linearIndependent_iff.1 li c q i₀), fun v => ?_⟩
  have z' : ∀ j, ∑ i, c i * α v i j = 0 := fun j => by
    have := congrFun z ⟨⟨v, Finsupp.mem_support_iff.2 j.pos.ne'⟩, j⟩
    simpa using this
  have e : ∑ i, c i • f i = (∑ i, c i • (f i * v.w405995 ^ (-a v) - ∑ j, α v i j • v.w405995 ^ (j : ℕ))) * v.w405995 ^ a v := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, z', zero_smul, Finset.sum_const_zero, sub_zero, Finset.sum_mul, smul_mul_assoc, mul_assoc, ← zpow_add₀ v.w366030, neg_add_cancel,
      zpow_zero, mul_one]
  rw [e]
  exact (w877358.w961495.v078602 fun i _ => (hα v i).smul _).mul (w858857 v _)
theorem v480196 {f : E} (w085608 : f ≠ 0) {D D' : w877358 k E →₀ ℕ} (h : ∀ v : w877358 k E, v.w961495 f (D' v + -D v)) : D'.degree ≤ D.degree := by
  classical
  let T := (w113498 (k := k) f).toFinset ∪ (D.support ∪ D'.support)
  have a := w833213 (k := k) f
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v m => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 m)] at a
  have b : ∑ v ∈ T, ((D' v : ℤ) + -D v) ≤ ∑ v ∈ T, v.v121985 f := Finset.sum_le_sum fun v _ => (v.v364476 w085608).1 (h v)
  rw [a, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← w209979 D (Finset.subset_union_left.trans Finset.subset_union_right),
    ← w209979 D' (Finset.subset_union_right.trans Finset.subset_union_right)] at b
  omega
theorem top (D : w877358 k E →₀ ℕ) (n : ℕ) (f : Fin n → E) (li : LinearIndependent k f) (h : ∀ i (v : w877358 k E), v.w961495 (f i) (-D v)) : n ≤ D.degree + 1 := by
  obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := E)
  obtain ⟨T, -, s⟩ := w881394 (k := k) t
  obtain ⟨v, -⟩ := Finset.nonempty_of_sum_ne_zero (s.trans_ne (Nat.cast_ne_zero.2 (v625252 ht).ne'))
  have e : (D + Finsupp.single v 1).degree = D.degree + 1 := by simp
  refine not_lt.1 fun l => ?_
  obtain ⟨g, w586492, q⟩ := w684590 li h (D + Finsupp.single v 1) (e.trans_lt l)
  have := v480196 w586492 q
  omega
theorem v269580 {t u : E} (h : ∀ v : w877358 k E, v.w961495 t 0 → v.w961495 u 0) : ∃ d, v574918 k t u d := by
  refine ⟨∑ v ∈ (w113498 (k := k) u).toFinset, (v.v121985 u).natAbs, fun v => ?_⟩
  rcases le_or_gt 0 (v.v121985 t) with l | l
  · rw [min_eq_right l, mul_zero]
    exact h v (v.w520643.2 (Or.inr l))
  have a : (v.v121985 u).natAbs ≤ ∑ v ∈ (w113498 (k := k) u).toFinset, (v.v121985 u).natAbs := by
    by_cases q : v.v121985 u = 0
    · rw [q]
      exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun v : w877358 k E => (v.v121985 u).natAbs) (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 q)
  generalize ∑ v ∈ (w113498 (k := k) u).toFinset, (v.v121985 u).natAbs = d at a ⊢
  have b : (d : ℤ) * v.v121985 t ≤ d * -1 := mul_le_mul_of_nonneg_left (by omega) d.cast_nonneg
  rw [min_eq_left l.le]
  exact (v.w271392 u).mono (by omega)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem v072991 {t : E} (ht : Transcendental k t) : ∃ (ω : Fin (v957260 k t) → E) (d : Fin (v957260 k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ ∀ j, v574918 k t (ω j) (d j) := by
  have := w084198 ht
  have h : ∀ u : E, ∃ (y : k⟮t⟯ˣ) (d : ℕ), v574918 k t (y • u) d := fun u => by
    obtain ⟨y, w253539, q⟩ := ((IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {t}) k⟮t⟯ E).2 (Algebra.IsAlgebraic.isAlgebraic u)).exists_integral_multiple
    exact ⟨Units.mk0 (algebraMap (Algebra.adjoin k {t}) k⟮t⟯ y) ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 w253539), v269580 fun v m => v.w311891 m q⟩
  choose y d h using h
  let b := Module.finBasis k⟮t⟯ E
  exact ⟨_, fun j => d (b j), b.linearIndependent.units_smul fun j => y (b j), fun j => h (b j)⟩

theorem w833144 (w713810 : w259781.w202058) : w259781.w624149 := by
  intro k E _ _ _ _ _ _
  have key : ∀ t : E, Transcendental k t → ∀ (ω : Fin (v957260 k t) → E) (d : Fin (v957260 k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, v574918 k t (ω j) (d j)) → v957260 k t ≤ ∑ j, d j + 1 ∧
      ∑ j, d j + 1 - v957260 k t ∈ {g | ∀ D : w877358 k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : w877358 k E), v.w961495 (f i) (-D v)} := fun t ht ω d li l => by
    have r := w713810 k E t ht ω d li l
    obtain ⟨f, a, b⟩ := r 0
    have c := top 0 _ f a b
    refine ⟨by omega, fun D => ?_⟩
    rw [show D.degree + 1 - (∑ j, d j + 1 - v957260 k t) = D.degree + v957260 k t - ∑ j, d j by omega]
    exact r D
  obtain ⟨t₀, h₀, -⟩ := w030724.out (k := k) (Φ := E)
  obtain ⟨w644953, d₀, a₀, b₀⟩ := v072991 h₀
  have one : ∀ D : w877358 k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - w236986 k E) → E, LinearIndependent k f ∧ ∀ i (v : w877358 k E), v.w961495 (f i) (-D v) :=
    Nat.sInf_mem ⟨_, (key t₀ h₀ w644953 d₀ a₀ b₀).2⟩
  refine ⟨fun D => ⟨one D, top D, fun D' l => ?_⟩, fun v => ?_, fun t ht ω d li l => ?_⟩
  · obtain ⟨f, a, b⟩ := one D
    exact (w684590 a b D' (by omega)).imp fun g h => ⟨h.1, fun v => (h.2 v).mono (sub_eq_add_neg _ _).le⟩
  · obtain ⟨f, a, b⟩ := one (Finsupp.single v (w236986 k E + 1))
    have c : ∀ i, ∀ w : w877358 k E, w ≠ v → w.w961495 (f i) 0 := fun i w q => (b i w).mono (by simp [q])
    obtain ⟨i, q⟩ : ∃ i, ¬ v.w961495 (f i) 0 := not_forall.1 fun h => by
      have := top 0 _ f a fun i w => (show w.w961495 (f i) 0 from (eq_or_ne w v).elim (fun e => e ▸ h i) (c i w)).mono (by simp)
      simp only [Finsupp.degree_single, map_zero] at this
      omega
    obtain ⟨w085608, q⟩ := not_or.1 (v.w520643.not.1 q)
    have s := w710257 (k := k) (f i)
    rw [finsum_eq_single _ v fun w m => max_eq_right (neg_nonpos.2 ((w.v364476 w085608).1 (c i w m)))] at s
    have u := (v.v364476 w085608).1 (b i v)
    rw [Finsupp.single_eq_same] at u
    exact ⟨f i, ⟨not_le.1 q, c i⟩, by omega⟩
  · obtain ⟨a, b⟩ := key t ht ω d li l
    have c : w236986 k E ≤ _ := Nat.sInf_le b
    omega
end w259781.w547503
