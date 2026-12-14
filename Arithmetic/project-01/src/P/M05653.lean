import P.M51818

noncomputable section
open Matrix MvPolynomial
namespace w675311.K
namespace w811975
variable {R S ι σ τ Λ : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] {m : ℕ}
theorem w957479 (φ : R →+* S) (P Q : MvPolynomial σ R) : φ (v908891 P Q) = v908891 (map φ P) (map φ Q) := by
  rw [v908891, v908891, map_sum, Finset.sum_subset (support_map_subset φ P) fun α _ n => by rw [notMem_support_iff.1 n, mul_zero, zero_mul]]
  exact Finset.sum_congr rfl fun α _ => by simp [coeff_map, map_finsuppProd]
theorem w003448 (c : R) (P Q : MvPolynomial σ R) : v908891 P (C c * Q) = c * v908891 P Q := by
  rw [v908891, v908891, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_C_mul]; ring
theorem w056641 (c : R) (P Q : MvPolynomial σ R) : v908891 (C c * P) Q = c * v908891 P Q := by
  rw [v908891, v908891, Finset.mul_sum, Finset.sum_subset (s₂ := P.support) (fun α h => mem_support_iff.2 fun z => mem_support_iff.1 h (by rw [coeff_C_mul, z, mul_zero]))
    fun α _ n => by rw [notMem_support_iff.1 n, mul_zero, zero_mul]]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_C_mul]; ring
theorem w298396 (s : Finset τ) (P : MvPolynomial σ R) (Q : τ → MvPolynomial σ R) : v908891 P (∑ t ∈ s, Q t) = ∑ t ∈ s, v908891 P (Q t) := by
  simp only [v908891, coeff_sum, Finset.mul_sum]
  exact Finset.sum_comm
def H (D : ℕ) (Q : MvPolynomial σ (MvPolynomial τ R)) : Prop := ∀ α, (Q.coeff α).IsHomogeneous D
theorem H.mul {D D' : ℕ} {P Q : MvPolynomial σ (MvPolynomial τ R)} (a : H D P) (b : H D' Q) : H (D + D') (P * Q) := fun α => by
  classical
  rw [coeff_mul]
  exact .sum _ _ _ fun p _ => (a _).mul (b _)
theorem H.map (P : MvPolynomial σ R) : H (τ := τ) 0 (map C P) := fun α => by rw [coeff_map]; exact isHomogeneous_C ..
theorem H.pow {P : MvPolynomial σ (MvPolynomial τ R)} (a : H 1 P) (e : ℕ) : H e (P ^ e) := by
  induction e with
  | zero => simpa using H.map (τ := τ) (1 : MvPolynomial σ R)
  | succ e h => rw [pow_succ]; exact h.mul a
theorem H.v227210 {υ : Type} (s : Finset υ) {P : υ → MvPolynomial σ (MvPolynomial τ R)} {e : υ → ℕ} (a : ∀ u, H (e u) (P u)) : H (∑ u ∈ s, e u) (∏ u ∈ s, P u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using H.map (τ := τ) (1 : MvPolynomial σ R)
  | insert u s n h => rw [Finset.sum_insert n, Finset.prod_insert n]; exact (a u).mul h
theorem H.v908891 (P : MvPolynomial σ R) {D : ℕ} {Q : MvPolynomial σ (MvPolynomial τ R)} (a : H D Q) : (v908891 (MvPolynomial.map C P) Q).IsHomogeneous D := by
  refine .sum _ _ _ fun α _ => ?_
  have : (α.prod fun _ k => (k.factorial : MvPolynomial τ R)) = C (α.prod fun _ k => (k.factorial : R)) := by simp [map_finsuppProd]
  rw [this, coeff_map, ← C_mul]
  exact (a α).C_mul _
theorem H.v089970 (g : Matrix ι ι (MvPolynomial σ R)) (I : Fin m → ι) : H 1 (v089970 (g.map (MvPolynomial.map C)) (C ∘ X) I) := fun α => by
  classical
  rw [K.v089970, coeff_sum]
  refine .sum _ _ _ fun J _ => ?_
  simp only [map_apply, ← map_prod]
  refine (H.map _).mul (D' := 1) (fun β => ?_) α
  rw [Function.comp_apply, coeff_C]
  split_ifs
  exacts [isHomogeneous_X .., isHomogeneous_zero ..]
open Classical in
def gen (κ : ι → Λ) (R : Type) [CommRing R] : Matrix ι ι (MvPolynomial (ι × ι) R) := of fun i j => if κ i = κ j then X (i, j) else 0
variable {κ : ι → Λ} {n : ι → ℕ}
omit [Fintype ι] [DecidableEq ι] in
theorem w611470 (φ : R →+* S) : (gen κ R).map (map φ) = gen κ S := Matrix.ext fun i j => by
  simp only [gen, map_apply, of_apply]
  split_ifs <;> simp
omit [Fintype ι] in
theorem w102415 : (gen κ R).map (eval fun p => if p.1 = p.2 then 1 else 0) = 1 := Matrix.ext fun i j => by
  simp only [gen, map_apply, of_apply, one_apply]
  by_cases h : κ i = κ j
  · simp [h]
  · rw [if_neg h, if_neg fun e => h (congrArg κ e), map_zero]
theorem w109480 {g : Matrix ι ι R} (b : w036615 κ g) : (gen κ R).map (aeval fun p : ι × ι => ∑ q : ι × ι, C (if p.1 = q.1 then g q.2 p.2 else 0) * X q :
    _ →ₐ[R] MvPolynomial (ι × ι) R).toRingHom = gen κ R * g.map C := Matrix.ext fun i j => by
  simp only [gen, map_apply, of_apply, mul_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  split_ifs with h
  · rw [aeval_X, Fintype.sum_prod_type, Finset.sum_eq_single i (fun a _ c => by simp [c.symm]) (by simp)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [if_pos rfl, mul_comm]
    split_ifs with u
    · rfl
    · rw [b l j fun e => u (h.trans e.symm), map_zero, mul_zero, mul_zero]
  · rw [map_zero]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs with u
    · rw [b l j fun e => h (u.trans e), map_zero, mul_zero]
    · exact zero_mul _
variable (κ n) in
def F (N j : ℕ) (e : (Fin m → ι) → ℕ) (y : (Fin m → ι) → R) : R := v908891 (w344779 n (gen κ R) ^ N) ((∏ I, v089970 (gen κ R) (C ∘ y) I ^ e I) * w344779 n (gen κ R) ^ j)
variable (al : w970317)
include al
theorem w845128 (φ : R →+* S) (g : Matrix ι ι R) (x : (Fin m → ι) → R) (I : Fin m → ι) : φ (v089970 g x I) = v089970 (g.map φ) (φ ∘ x) I :=
  congrFun ((al R ι m 0 0 g g x).2.2.2.2.1 S φ).1 I
theorem w871141 (φ : R →+* S) (g : Matrix ι ι R) : φ (w344779 n g) = w344779 n (g.map φ) := ((al R ι 0 0 n g g 0).2.2.2.2.1 S φ).2
theorem w945853 (φ : R →+* S) (N j : ℕ) (e : (Fin m → ι) → ℕ) (y : (Fin m → ι) → R) : φ (F κ n N j e y) = F κ n N j e (φ ∘ y) := by
  have : (map φ : MvPolynomial (ι × ι) R →+* _) ∘ C ∘ y = C ∘ φ ∘ y := _root_.funext fun I => map_C ..
  simp only [F, w957479, map_mul, map_pow, map_prod, w845128 al, w871141 al, w611470, this]
theorem w260532 (N j : ℕ) (e : (Fin m → ι) → ℕ) : (F κ n N j e (X : _ → MvPolynomial _ R)).IsHomogeneous (∑ I, e I) := by
  rw [F, ← w611470 (C : R →+* _), ← w871141 al, ← map_pow, ← map_pow]
  exact H.v908891 _ ((H.v227210 _ fun I => (H.v089970 _ I).pow _).mul (H.map _))
theorem w873342 (w379032 : w562840) (h : ∀ i j, κ i = κ j → n i = n j) (N j : ℕ) (e : (Fin m → ι) → ℕ) (y : (Fin m → ι) → R) {g : Matrix ι ι R} (b : w036615 κ g) :
    w344779 n g ^ j * F κ n N j e (v089970 g y) = w344779 n g ^ N * F κ n N j e y := by
  have w791763 : ∀ {g : Matrix ι ι R}, w036615 κ g → w344779 n (gen κ R * g.map C) = C (w344779 n g) * w344779 n (gen κ R) := fun {g} b => by
    rw [((al _ ι 0 0 n (gen κ R) (g.map C) 0).2.2.2.1 fun i j c => by rw [map_apply, b i j (mt (h i j) c), map_zero]).1, w871141 al, mul_comm]
  have w320200 : w036615 κ gᵀ := fun i j c => b j i c.symm
  have := w379032.1 R (ι × ι) (of fun p q => if p.1 = q.1 then g q.2 p.2 else 0) (w344779 n (gen κ R) ^ N) ((∏ I, v089970 (gen κ R) (C ∘ y) I ^ e I) * w344779 n (gen κ R) ^ j)
  have e1 := w109480 b
  have e2 := w109480 w320200
  simp only [of_apply] at this
  generalize (aeval fun p : ι × ι => ∑ q : ι × ι, C (if p.1 = q.1 then g q.2 p.2 else 0) * X q : _ →ₐ[R] MvPolynomial (ι × ι) R) = T at this e1
  have w694113 : (fun p : ι × ι => ∑ q : ι × ι, (C (if q.1 = p.1 then g p.2 q.2 else 0) * X q : MvPolynomial (ι × ι) R)) =
    fun p : ι × ι => ∑ q : ι × ι, C (if p.1 = q.1 then gᵀ q.2 p.2 else 0) * X q := by simp only [eq_comm, transpose_apply]
  rw [w694113] at this
  generalize (aeval fun p : ι × ι => ∑ q : ι × ι, C (if p.1 = q.1 then gᵀ q.2 p.2 else 0) * X q : _ →ₐ[R] MvPolynomial (ι × ι) R) = T' at this e2
  have c1 : T (w344779 n (gen κ R)) = _ := (w871141 al T.toRingHom _).trans ((congrArg _ e1).trans (w791763 b))
  have c2 : T' (w344779 n (gen κ R)) = _ := (w871141 al T'.toRingHom _).trans ((congrArg _ e2).trans (w791763 w320200))
  have w915672 : ∀ I, T (v089970 (gen κ R) (C ∘ y) I) = v089970 (gen κ R) (C ∘ v089970 g y) I := fun I => (w845128 al T.toRingHom _ _ I).trans (by
    rw [e1, (al _ ι m 0 0 _ _ _).1, show T.toRingHom ∘ C ∘ y = C ∘ y from _root_.funext fun I => T.commutes _]
    exact congrArg (v089970 _ · I) (_root_.funext fun J => (w845128 al C g y J).symm))
  simp only [map_mul, map_pow, map_prod, c1, c2, w915672] at this
  rw [((al R ι 0 0 n g g 0).2.2.2.1 fun i j c => b i j (mt (h i j) c)).2.1, mul_pow, mul_pow, ← map_pow, ← map_pow, w056641, mul_left_comm, w003448] at this
  exact this
theorem w288993 [Nontrivial R] : w344779 n (gen κ R) ≠ 0 := fun z => by
  have := w871141 al (n := n) (eval fun p : ι × ι => if p.1 = p.2 then (1 : R) else 0) (gen κ R)
  rw [z, map_zero, w102415, ← diagonal_one, ((al R ι 0 0 n 0 0 0).2.2.1 _).1] at this
  simp at this
omit al
theorem v791575 {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] (a : τ → K) (h : ∀ O : ValuationSubring K, (∀ c, algebraMap Ω K c ∈ O) → ∃ t, 1 ≤ O.valuation (a t)) :
    ∃ P : MvPolynomial τ Ω, constantCoeff P = 0 ∧ aeval a P = 1 := by
  let ψ := (aeval (R := Ω) a).toRingHom
  by_cases c : (RingHom.ker (constantCoeff : MvPolynomial τ Ω →+* Ω)).map ψ.rangeRestrict = ⊤
  · obtain ⟨P, p, e⟩ := (Ideal.mem_map_iff_of_surjective _ ψ.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 c)
    exact ⟨P, p, congrArg Subtype.val e⟩
  obtain ⟨O, w802905, w538570⟩ := Ideal.image_subset_nonunits_valuationSubring _ c
  obtain ⟨t, ht⟩ := h O fun c => w802905 ⟨C c, aeval_C ..⟩
  exact (ht.not_gt (O.mem_nonunits_iff.1 (w538570 ⟨_, Ideal.mem_map_of_mem _ (show X t ∈ RingHom.ker _ from constantCoeff_X ..), aeval_X ..⟩))).elim
end w811975
open w811975 in
theorem w671672 : w970317 → w256598 → w562840 → v306242 := by
  intro al va w379032 Ω ι Λ _ _ _ _ m d n κ x h st
  let R := MvPolynomial (ι × ι) Ω
  let K := FractionRing R
  let j := algebraMap R K
  have w828903 : Function.Injective j := IsFractionRing.injective R K
  have c0 : j (w344779 n (gen κ Ω)) ≠ 0 := (map_ne_zero_iff j w828903).2 (w288993 al)
  obtain ⟨P, p0, p1⟩ := v791575 (Ω := Ω) (fun I => j (v089970 (gen κ Ω) (C ∘ x) I) ^ d / j (w344779 n (gen κ Ω))) fun O o => by
    obtain ⟨I, e⟩ := va Ω ι Λ m d n κ x h st K (algebraMap Ω K) O ((gen κ Ω).map j) o (fun a b c => by simp [gen, c]) fun z => by
      have := RingHom.map_det (eval fun p : ι × ι => if p.1 = p.2 then (1 : Ω) else 0) (gen κ Ω)
      rw [w828903 ((j.map_det _).trans (z.trans j.map_zero.symm)), map_zero, RingHom.mapMatrix_apply, w102415, det_one] at this
      exact zero_ne_one this
    refine ⟨I, ?_⟩
    rw [map_div₀, one_le_div₀ (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 c0)), map_pow, w845128 al, w871141 al]
    exact e
  have e : w344779 n (gen κ Ω) ^ P.totalDegree = ∑ α ∈ P.support, C (P.coeff α) * ((∏ I, v089970 (gen κ Ω) (C ∘ x) I ^ (d * α I)) * w344779 n (gen κ Ω) ^ (P.totalDegree - ∑ I, α I)) := w828903 (by
    rw [map_pow, ← one_mul (j _ ^ _), ← p1, aeval_def, eval₂_eq', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α u => ?_
    have l : ∑ I, α I ≤ P.totalDegree := (Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree u)
    simp only [map_mul, map_prod, map_pow, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_mul]
    rw [pow_sub₀ _ c0 l, mul_assoc, div_eq_mul_inv, mul_assoc, mul_comm _⁻¹]
    rfl)
  have n0 : v908891 (w344779 n (gen κ Ω) ^ P.totalDegree) (w344779 n (gen κ Ω) ^ P.totalDegree) ≠ 0 := by
    rw [← w611470 (algebraMap ℚ Ω), ← w871141 al, ← map_pow, ← w957479]
    exact (map_ne_zero _).2 (w379032.2 _ _ (pow_ne_zero _ (w288993 al)))
  nth_rw 2 [e] at n0
  rw [w298396] at n0
  obtain ⟨α, u, v⟩ := Finset.exists_ne_zero_of_sum_ne_zero n0
  rw [w003448] at v
  have l : ∑ I, α I ≤ P.totalDegree := (Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree u)
  have ev : ∀ (k : Type) [Field k] [CharZero k] (y : (Fin m → ι) → k), aeval y (F κ n P.totalDegree (P.totalDegree - ∑ I, α I) (fun I => d * α I) (X : _ → MvPolynomial _ ℚ)) =
      F κ n P.totalDegree (P.totalDegree - ∑ I, α I) (fun I => d * α I) y := fun k _ _ y =>
    (w945853 al (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] k).toRingHom ..).trans (congrArg _ (_root_.funext fun I => aeval_X y I))
  refine ⟨∑ I, α I, _, Nat.pos_of_ne_zero fun z => ?_, ?_, (ev Ω x).trans_ne (right_ne_zero_of_mul v), fun k _ _ g y b w586492 => ?_⟩
  · rw [show α = 0 from Finsupp.ext fun I => Finset.sum_eq_zero_iff.1 z I (Finset.mem_univ I)] at u
    exact mem_support_iff.1 u p0
  · rw [mul_comm, Finset.mul_sum]
    exact w260532 al ..
  · refine mul_left_cancel₀ (pow_ne_zero (P.totalDegree - ∑ I, α I) (((al k ι 0 0 n g g 0).2.2.2.1 fun i j c => b i j (mt (h i j) c)).2.2 (IsUnit.mk0 _ w586492)).ne_zero) ?_
    rw [ev, ev, w873342 al w379032 h _ _ _ _ b, ← mul_assoc, ← pow_add, Nat.sub_add_cancel l]
end w675311.K
