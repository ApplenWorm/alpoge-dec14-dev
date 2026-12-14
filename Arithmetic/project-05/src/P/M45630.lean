module
public import P.M44687

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial IntermediateField
namespace w974133

variable {s : ℕ}

theorem w403454 (X b : ℕ) : v489348 X b (0 : w658516 s) := by
  intro χ r hr _
  simp only [map_zero, norm_zero]
  exact pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) b

theorem w127020 {X : ℕ} (hX : 1 ≤ X) (b : ℕ) : v489348 X b (1 : w658516 s) := by
  intro χ r hr _
  simp only [map_one, norm_one]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem w929483 (hH : w287648) {X h : ℕ} (hX : 2 ≤ X) (n : ℕ) (f : ℕ → w658516 s)
    (hf : ∀ i < n, v489348 X h (f i)) : v489348 X (h + n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa using w403454 X h
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    exact (hH s X _ _ _ 0 hX).1 ((hH s X (h + n) h _ _ hX).2.2.1 h1 h2) (by omega)

theorem v246557 (hH : w287648) {X b : ℕ} (hX : 2 ≤ X) {y : w658516 s} (hy : v489348 X b y) (k : ℕ) :
    v489348 X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using w127020 (s := s) (by omega) 0
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (hH s X (k * b) b _ _ hX).2.2.2.1 ih hy

theorem w732896 (hH : w287648) {X a b : ℕ} (hX : 2 ≤ X) {Θ : w658516 s}
    (hΘ : v489348 X b Θ) (hw : ∀ k, v721114 X a ((minpoly (w222586 s) Θ).coeff k)) (i : ℕ) :
    v489348 X ((minpoly (w222586 s) Θ).natDegree * (a + b + 1)) ((minpolyDiv (w222586 s) Θ).coeff i) := by
  have hint : IsIntegral (w222586 s) Θ := integralClosure.isIntegral Θ
  have key : ∀ k i, (minpoly (w222586 s) Θ).natDegree ≤ i + k →
      v489348 X (k * (a + b + 1)) ((minpolyDiv (w222586 s) Θ).coeff i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_minpolyDiv_lt hint) (by omega))]
      exact w403454 X _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv]
      have h1 := (hH s X a a 0 0 hX).2.2.2.2.1 _ (hw (i + 1))
      have h2 := (hH s X (k * (a + b + 1)) b _ _ hX).2.2.2.1 (ih (i + 1) (by omega)) hΘ
      have h3 := (hH s X a (k * (a + b + 1) + b) _ _ hX).2.2.1 h1 h2
      refine (hH s X _ _ _ 0 hX).1 h3 ?_
      rw [add_mul, one_mul]
      generalize k * (a + b + 1) = m
      omega
  exact key _ i (by omega)

theorem w854943 {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (hf : Function.Injective f) (x : S) :
    (minpolyDiv R x).map (f : S →+* T) = minpolyDiv R (f x) := by
  unfold minpolyDiv
  rw [Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C x), Polynomial.map_map, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, f.comp_algebraMap, minpoly.algHom_eq f hf]
  rfl

theorem w459396 {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x : L) :
    x = ∑ i : Fin pb.dim, Algebra.trace F L (x * ((minpolyDiv F pb.gen).coeff i /
      Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)))) • pb.gen ^ (i : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerBasis.coe_basis, ← Module.Basis.traceDual_powerBasis_eq, ← Algebra.traceForm_apply]
  congr 1
  conv_lhs => rw [← pb.basis.traceDual_traceDual]
  rw [Module.Basis.traceDual_repr_apply]

abbrev v384309 (Θ : w658516 s) : w384117 s := (Θ : w384117 s)

theorem w983015 (Θ : w658516 s) (i : ℕ) :
    (((minpolyDiv (w222586 s) Θ).coeff i : w658516 s) : w384117 s) =
      (((minpolyDiv (w932981 s) (AdjoinSimple.gen (w932981 s) (v384309 Θ))).coeff i : (w932981 s)⟮v384309 Θ⟯) :
        w384117 s) := by
  have h1 := congrArg (fun p => Polynomial.coeff p i) (w854943 (w658516 s).val Subtype.val_injective Θ)
  have h3 := congrArg (fun p => Polynomial.coeff p i)
    (w854943 ((w932981 s)⟮v384309 Θ⟯).val Subtype.val_injective (AdjoinSimple.gen (w932981 s) (v384309 Θ)))
  simp only [Polynomial.coeff_map] at h1 h3
  have h2 : minpolyDiv (w222586 s) (v384309 Θ) = minpolyDiv (w932981 s) (v384309 Θ) :=
    minpolyDiv_eq_of_isIntegrallyClosed (K := w932981 s) Θ.2
  exact h1.trans ((congrArg (fun p => Polynomial.coeff p i) h2).trans h3.symm)

theorem w244743 (Θ : w658516 s) :
    ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (w222586 s) Θ)) : w658516 s) : w384117 s) =
      ((Polynomial.aeval (AdjoinSimple.gen (w932981 s) (v384309 Θ))
        (Polynomial.derivative (minpoly (w932981 s) (AdjoinSimple.gen (w932981 s) (v384309 Θ)))) :
          (w932981 s)⟮v384309 Θ⟯) : w384117 s) := by
  have e1 := Polynomial.aeval_algHom_apply (w658516 s).val Θ (Polynomial.derivative (minpoly (w222586 s) Θ))
  have e2 := Polynomial.aeval_algHom_apply ((w932981 s)⟮v384309 Θ⟯).val (AdjoinSimple.gen (w932981 s) (v384309 Θ))
    (Polynomial.derivative (minpoly (w932981 s) (AdjoinSimple.gen (w932981 s) (v384309 Θ))))
  simp only [Subalgebra.coe_val, IntermediateField.coe_val] at e1 e2
  have m1 : minpoly (w222586 s) Θ = minpoly (w222586 s) (v384309 Θ) :=
    (minpoly.algHom_eq (w658516 s).val Subtype.val_injective Θ).symm
  have w066881 : minpoly (w932981 s) (AdjoinSimple.gen (w932981 s) (v384309 Θ)) = minpoly (w932981 s) (v384309 Θ) :=
    (minpoly.algHom_eq ((w932981 s)⟮v384309 Θ⟯).val Subtype.val_injective _).symm
  rw [← e1, ← e2, m1, w066881, minpoly.isIntegrallyClosed_eq_field_fractions' (w932981 s) Θ.2,
    Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  rfl

theorem w323776 {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x y : L) :
    Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) * y * x = ∑ i ∈ Finset.range pb.dim,
      algebraMap F L (Algebra.trace F L (x * (minpolyDiv F pb.gen).coeff i * y)) * pb.gen ^ i := by
  have h0 : Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F pb.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have e : ∀ w c : L, w ≠ 0 → w * y * x * (c / w) = x * c * y := fun w c hw => by
    rw [mul_div_assoc', div_eq_iff hw]
    ring
  refine (w459396 pb _).trans ?_
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [e _ _ h0, Algebra.smul_def]

theorem w128100 (Θ : w658516 s) : IsIntegral (w932981 s) (v384309 Θ) :=
  (Θ.2 : IsIntegral (w222586 s) (v384309 Θ)).tower_top

theorem w387057 (Θ : w658516 s) :
    (minpoly (w932981 s) (v384309 Θ)).natDegree = (minpoly (w222586 s) Θ).natDegree := by
  have int : IsIntegral (w222586 s) (v384309 Θ) := Θ.2
  have m : minpoly (w222586 s) Θ = minpoly (w222586 s) (v384309 Θ) :=
    (minpoly.algHom_eq (w658516 s).val Subtype.val_injective Θ).symm
  rw [m, minpoly.isIntegrallyClosed_eq_field_fractions' (w932981 s) int, (minpoly.monic int).natDegree_map]

theorem w561240 {Θ x y : w658516 s} (hx : (x : w384117 s) ∈ (w932981 s)⟮v384309 Θ⟯)
    (hy : (y : w384117 s) ∈ (w932981 s)⟮v384309 Θ⟯) (i : ℕ) :
    ((x * (minpolyDiv (w222586 s) Θ).coeff i * y : w658516 s) : w384117 s) ∈ (w932981 s)⟮v384309 Θ⟯ := by
  have hb : (((minpolyDiv (w222586 s) Θ).coeff i : w658516 s) : w384117 s) ∈ (w932981 s)⟮v384309 Θ⟯ := by
    rw [w983015]
    exact Subtype.mem _
  exact mul_mem (mul_mem hx hb) hy

theorem w484087 {Θ x y : w658516 s} (hx : (x : w384117 s) ∈ (w932981 s)⟮v384309 Θ⟯)
    (hy : (y : w384117 s) ∈ (w932981 s)⟮v384309 Θ⟯) {P : ℕ → w222586 s}
    (hP : ∀ i, algebraMap (w222586 s) (w932981 s) (P i) =
      Algebra.trace (w932981 s) (w932981 s)⟮v384309 Θ⟯ ⟨_, w561240 hx hy i⟩) :
    Polynomial.aeval Θ (Polynomial.derivative (minpoly (w222586 s) Θ)) * y * x =
      ∑ i ∈ Finset.range (minpoly (w222586 s) Θ).natDegree, v671116 (P i) * Θ ^ i := by
  haveI : FiniteDimensional (w932981 s) (w932981 s)⟮v384309 Θ⟯ := adjoin.finiteDimensional (w128100 Θ)
  have h := w323776 (adjoin.powerBasis (w128100 Θ)) ⟨x, hx⟩ ⟨y, hy⟩
  have e : ∀ i, (⟨x, hx⟩ * (minpolyDiv (w932981 s) (adjoin.powerBasis (w128100 Θ)).gen).coeff i * ⟨y, hy⟩ :
      (w932981 s)⟮v384309 Θ⟯) = ⟨_, w561240 hx hy i⟩ := fun i =>
    Subtype.ext (congrArg (fun t : w384117 s => (x : w384117 s) * t * y) (w983015 Θ i).symm)
  have dim : (adjoin.powerBasis (w128100 Θ)).dim = (minpoly (w222586 s) Θ).natDegree :=
    w387057 Θ
  rw [Finset.sum_congr rfl fun i _ => by rw [e i, ← hP i], dim] at h
  have h' := congrArg ((w932981 s)⟮v384309 Θ⟯).val h
  rw [map_sum] at h'
  refine Subtype.ext ((congrArg (fun t : w384117 s => t * y * x) (w244743 Θ)).trans
    (h'.trans (Eq.trans ?_ (map_sum (w658516 s).val _ _).symm)))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow]
  rfl

theorem w358252 {σ : Type} {X a b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : v721114 X a P) (hab : a ≤ b) :
    v721114 X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by omega) hab)⟩

def w950061 (b : ℕ) : ℕ := b * ((b + 1) * (b * b + b) + b + 1)

def w863038 (b : ℕ) : ℕ := 2 * (b * (w950061 b + b * b + b) + b)

def w532063 (b : ℕ) : ℕ := (b + 1) * (b + w950061 b + w863038 b + b)

theorem w701925 (hH : w287648) (hC : w740872) (hM : w999631) {G : ℕ → ℕ}
    (hG : ∀ b, w532063 b ≤ G b) : w009733 G := by
  intro X b s Θ hX hs hΘ hn
  haveI : FiniteDimensional (w932981 s) (w932981 s)⟮v384309 Θ⟯ := adjoin.finiteDimensional (w128100 Θ)
  have rank : Module.finrank (w932981 s) (w932981 s)⟮v384309 Θ⟯ ≤ b := by
    rw [adjoin.finrank (w128100 Θ), w387057]
    exact hn
  have mono : ∀ {a c : ℕ} {y : w658516 s}, v489348 X a y → a ≤ c → v489348 X c y := fun h hac => (hH s X _ _ _ 0 hX).1 h hac
  have mul : ∀ {a c : ℕ} {y y' : w658516 s}, v489348 X a y → v489348 X c y' → v489348 X (a + c) (y * y') :=
    fun h h' => (hH s X _ _ _ _ hX).2.2.2.1 h h'
  have quot : ∀ i, v489348 X (w950061 b) ((minpolyDiv (w222586 s) Θ).coeff i) := fun i => by
    refine mono (w732896 hH hX hΘ
      (hM X b b s _ Θ (mem_adjoin_simple_self (w932981 s) (v384309 Θ)) hX rank hΘ).1.2 i) ?_
    rw [w950061]
    gcongr
  have deriv : v489348 X (w950061 b + b * b + b)
      (Polynomial.aeval Θ (Polynomial.derivative (minpoly (w222586 s) Θ))) := by
    rw [← eval_minpolyDiv_self, Polynomial.eval_eq_sum_range'
      ((natDegree_minpolyDiv_lt (integralClosure.isIntegral Θ)).trans_le hn)]
    exact w929483 hH hX b _ fun i hi =>
      mul (quot i) (mono (v246557 hH hX hΘ i) (Nat.mul_le_mul_right b hi.le))
  have mem : ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (w222586 s) Θ)) : w658516 s) : w384117 s) ∈
      (w932981 s)⟮v384309 Θ⟯ := by
    rw [w244743]
    exact Subtype.mem _
  have ne : Polynomial.aeval Θ (Polynomial.derivative (minpoly (w222586 s) Θ)) ≠ 0 := fun h0 => by
    have h := w244743 Θ
    rw [h0] at h
    exact (Algebra.IsSeparable.isSeparable (w932981 s) (AdjoinSimple.gen (w932981 s) (v384309 Θ))).aeval_derivative_ne_zero
      (minpoly.aeval _ _) (Subtype.ext h.symm)
  obtain ⟨ν, y', hy', hν, w221587, w384013, w081994⟩ := (hM X _ b s _ _ mem hX rank deriv).2.2.2
  have expand : ∀ (x : w658516 s) (h : ℕ), (x : w384117 s) ∈ (w932981 s)⟮v384309 Θ⟯ → v489348 X h x →
      ∃ e : Polynomial (w222586 s), w901085 X ((b + 1) * (h + w950061 b + w863038 b + b)) e ∧
        v671116 ν * x = Polynomial.aeval Θ e := fun x h hx w986635 => by
    choose P hP w785456 using fun i =>
      (hM X _ b s _ _ (w561240 hx hy' i) hX rank (mul (mul w986635 (quot i)) w081994)).2.2.1
    have coeff : ∀ k, (∑ i ∈ Finset.range (minpoly (w222586 s) Θ).natDegree,
        Polynomial.C (P i) * Polynomial.X ^ i).coeff k = if k < (minpoly (w222586 s) Θ).natDegree then P k else 0 :=
      fun k => by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    have hb : b ≤ (b + 1) * (h + w950061 b + w863038 b + b) :=
      (Nat.le_add_left b _).trans (Nat.le_mul_of_pos_left _ b.succ_pos)
    refine ⟨∑ i ∈ Finset.range (minpoly (w222586 s) Θ).natDegree, Polynomial.C (P i) * Polynomial.X ^ i,
      ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩, ?_⟩
    · rw [coeff, if_neg (not_lt.2 ((hn.trans hb).trans hk.le))]
    · rw [coeff]
      split_ifs
      · refine w358252 hX (hC X _ s (P k) hX (w785456 k)).2.2 ?_
        rw [add_one_mul, add_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
      · exact ⟨by simp, by simp [w526300]⟩
    · rw [hν, w484087 hx hy' hP]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine ⟨ν, w221587 ne, w358252 hX (hC X _ s ν hX w384013).2.2 (le_trans ?_ (hG b)), ?_, fun y hy w419095 => ?_⟩
  · change w863038 b + s * w863038 b ≤ _
    rw [w532063, ← one_add_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  · obtain ⟨e, -, he⟩ := expand y' _ hy' w081994
    refine ⟨e, ?_⟩
    rw [← he, map_pow]
    linear_combination (-v671116 ν) * hν
  · obtain ⟨e, w302158, he⟩ := expand y b hy w419095
    exact ⟨e, ⟨w302158.1.trans (hG b), fun k => w358252 hX (w302158.2 k) (hG b)⟩, he⟩

end w974133

theorem w377047 : w523887 := fun hH _ hC hM =>
  ⟨w974133.w532063, fun _ _ hG => w974133.w701925 hH hC hM hG⟩

end w439130.w966260.w930355
