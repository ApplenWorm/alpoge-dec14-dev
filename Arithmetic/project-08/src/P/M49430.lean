module
public import P.M35595
public import P.M30751
public import P.M99787
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w897473.w563088
open NumberField Module Polynomial w439130.V.w618655 w351061 UniqueFactorizationMonoid

section Radical
variable {F : Type} [Field F] [DecidableEq F]

theorem w448080 (a : F[X]) : (radical a).Monic := by
  unfold radical
  refine monic_prod_of_monic _ _ fun p hp => ?_
  rw [mem_primeFactors] at hp
  rw [← normalize_normalized_factor p hp]
  exact monic_normalize (prime_of_normalized_factor p hp).ne_zero

theorem w497873 :
    ∀ (n : ℕ) (a : F[X]), a ≠ 0 → a.natDegree = n → a ∣ radical a ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha h
  by_cases hu : IsUnit a
  · exact hu.dvd
  have hr : ¬ IsUnit (radical a) := by
    obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    intro h'
    exact hp.not_isUnit (isUnit_of_dvd_unit ((dvd_radical_iff_of_irreducible hp ha).2 hpa) h')
  have w579870 : EuclideanDomain.divRadical a ≠ 0 := EuclideanDomain.divRadical_ne_zero ha
  have w795580 : (radical a).natDegree + (EuclideanDomain.divRadical a).natDegree = n := by
    rw [← h, ← natDegree_mul radical_ne_zero w579870, EuclideanDomain.radical_mul_divRadical]
  have hpos : 0 < (radical a).natDegree := by
    rcases Nat.eq_zero_or_pos (radical a).natDegree with h0 | h0
    · exact absurd ((eq_one_of_monic_natDegree_zero (w448080 a) h0) ▸ isUnit_one) hr
    · exact h0
  have h1 := ih _ (by omega) _ w579870 rfl
  have h2 : radical (EuclideanDomain.divRadical a) ∣ radical a :=
    radical_dvd_radical (EuclideanDomain.divRadical_dvd_self a) ha
  calc a = radical a * EuclideanDomain.divRadical a :=
        EuclideanDomain.radical_mul_divRadical.symm
    _ ∣ radical a * radical a ^ (EuclideanDomain.divRadical a).natDegree :=
        mul_dvd_mul_left _ (h1.trans (pow_dvd_pow_of_dvd h2 _))
    _ = radical a ^ ((EuclideanDomain.divRadical a).natDegree + 1) := by ring
    _ ∣ radical a ^ n := pow_dvd_pow _ (by omega)

theorem w470383 [CharZero F] (a : F[X]) :
    ∀ r q : F[X], r * derivative a = q * a → radical a ∣ r := by
  induction a using induction_on_coprime with
  | h0 => intro r q _; simp
  | @h1 x hx => intro r q _; simp [radical_of_isUnit hx]
  | @hpr p i hp =>
    intro r q hrq
    cases i with
    | zero => simp
    | succ j =>
      rw [radical_pow_of_prime hp j.succ_ne_zero, normalize_dvd_iff]
      rw [derivative_pow_succ] at hrq
      have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
      have h' : r * (C ((j : F) + 1) * derivative p) = q * p := by
        apply mul_right_cancel₀ hpj
        linear_combination hrq
      have hdvd : p ∣ r * (C ((j : F) + 1) * derivative p) := h' ▸ dvd_mul_left p q
      rcases hp.dvd_or_dvd hdvd with h | h
      · exact h
      rcases hp.dvd_or_dvd h with h | h
      · exact absurd (isUnit_of_dvd_unit h (isUnit_C.mpr (IsUnit.mk0 _
          (Nat.cast_add_one_ne_zero j)))) hp.not_isUnit
      · exfalso
        have w795580 : 0 < p.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp.irreducible)
        have w579870 : derivative p ≠ 0 := fun h0 =>
          w795580.ne' (derivative_eq_zero.mp h0)
        exact absurd (natDegree_le_of_dvd h w579870) (not_le.mpr (natDegree_derivative_lt w795580.ne'))
  | @hcp x y hpxy hx hy =>
    intro r q hrq
    have hc : IsCoprime x y := isRelPrime_iff_isCoprime.mp hpxy
    rw [derivative_mul] at hrq
    rw [radical_mul hpxy]
    have hrx : radical x ∣ r := by
      have := hx (r * y) (q * y - r * derivative y) (by linear_combination hrq)
      exact (hc.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    have w932241 : radical y ∣ r := by
      have := hy (r * x) (q * x - r * derivative x) (by linear_combination hrq)
      exact (hc.symm.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    exact ((hc.of_isCoprime_of_dvd_left radical_dvd_self).of_isCoprime_of_dvd_right
      radical_dvd_self).mul_dvd hrx w932241

end Radical

section w075803
variable {F : Type} [Field F] [NumberField F]

theorem w746290 {n : ℕ} (x : Fin n → F) (i : Fin n) :
    ht (x i) ≤ w552837.w712361 x := by
  unfold w552837.w712361 ht
  gcongr
  rw [Height.logHeight₁_eq_logHeight]
  have h : ![x i, 1] = (Fin.cons (α := fun _ => F) 1 x) ∘ ![i.succ, 0] := by
    ext j; fin_cases j <;> simp
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem w592948 {κ : Type} [Fintype κ] {b : ℕ} {Q : MvPolynomial κ ℤ}
    (hQ : v992012 b Q) (z : κ → F) :
    ht (MvPolynomial.aeval z Q) ≤ w218170.w015623 1 b * (∑ c, ht (z c) + 1) := by
  have hpos : 0 ≤ (w218170.w015623 1 b : ℝ) * (∑ c, ht (z c) + 1) := by
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => w552000 (z c)
    positivity
  by_cases h0 : MvPolynomial.aeval z Q = 0
  · rw [h0, w158926]; exact hpos
  have key := w218170.w666952 F 1 b κ (fun _ _ => Q) (fun _ _ => hQ) z
    (fun _ => (MvPolynomial.aeval z Q)⁻¹) (by simp [Matrix.det_unique, h0])
    (fun l => by fin_cases l; simp [h0])
  calc ht (MvPolynomial.aeval z Q) = ht ((MvPolynomial.aeval z Q)⁻¹) := (w212495 _).symm
    _ ≤ w552837.w712361 (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) :=
        w746290 (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) 0
    _ ≤ _ := by simpa only [ht] using key

end w075803


section w199437
variable {F : Type} [Field F] [NumberField F]

theorem w487222 {κ : Type} (b : ℕ) :
    v992012 b (0 : MvPolynomial κ ℤ) ∧ v992012 b (1 : MvPolynomial κ ℤ) := by
  obtain ⟨-, h0, -, hC, -⟩ := w951798 κ κ b b 0 0
  refine ⟨h0, ?_⟩
  have := hC 1 (by simp [Nat.one_le_two_pow])
  simpa using this

theorem w161936 {κ ι ρ : Type} [Fintype κ] [Fintype ι] [Finite ρ]
    {b : ℕ} (A : ρ → ι → MvPolynomial κ ℤ) (hA : ∀ l i, v992012 b (A l i)) (z : κ → F)
    (v : ι → F) (i₀ : ι) (hv₀ : v i₀ = 1)
    (w573381 : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0)
    (huniq : ∀ x : ι → F, (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0)
    (i : ι) :
    ht (v i) ≤ w218170.w015623 (Fintype.card ι) b * (∑ c, ht (z c) + 1) := by
  classical
  set N := Fintype.card ι with w902749
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let A' : Option ρ → ι → MvPolynomial κ ℤ := fun l i =>
    l.elim (if i = i₀ then 1 else 0) (fun l => A l i)
  have hA' : ∀ l i, v992012 b (A' l i) := by
    intro l i
    cases l with
    | none =>
      simp only [A', Option.elim_none]
      split_ifs
      exacts [(w487222 b).2, (w487222 b).1]
    | some l => exact hA l i
  let M : Matrix (Option ρ) ι F := fun l i => MvPolynomial.aeval z (A' l i)
  have w356269 : ∀ x : ι → F, (Matrix.mulVec M x) none = x i₀ := by
    intro x; simp [M, A', Matrix.mulVec, dotProduct]
  have w538484 : ∀ (x : ι → F) l,
      (Matrix.mulVec M x) (some l) = ∑ i, MvPolynomial.aeval z (A l i) * x i := by
    intro x l; simp [M, A', Matrix.mulVec, dotProduct]
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ l, (Matrix.mulVec M x) l = 0 := fun l => congrFun hx l
    exact huniq x (fun l => (w538484 x l).symm.trans (hx' (some l)))
      ((w356269 x).symm.trans (hx' none))
  have w477261 : Submodule.span F (Set.range M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Matrix.rank_eq_finrank_span_row M
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj] at h1
    exact h1.symm
  obtain ⟨s, w630804, hsspan, w935327⟩ := exists_linearIndependent F (Set.range M)
  let B := Basis.mk w935327 (by rw [Subtype.range_coe, hsspan, w477261])
  have : Fintype s := ((Set.finite_range M).subset w630804).fintype
  have hcard : Fintype.card s = N := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let w779527 : Fin N ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let w996693 : Fin N → Option ρ := fun j => (w630804 (w779527 j).2).choose
  have w829616 : ∀ j, M (w996693 j) = w779527 j := fun j => (w630804 (w779527 j).2).choose_spec
  have hrows : LinearIndependent F (fun j => M (w996693 j)) := by
    have := w935327.comp w779527 w779527.injective
    convert this using 1
    ext j : 1
    simp [w829616]
  have w697487 : Function.Injective w996693 := fun j j' h =>
    w779527.injective (Subtype.ext (by rw [← w829616, ← w829616, h]))
  let M' : Matrix (Fin N) (Fin N) F := fun j i => M (w996693 j) (e.symm i)
  have w402800 : LinearIndependent F (fun j => M' j) := by
    have := hrows.map' (LinearEquiv.funCongrLeft F F e.symm).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    ext j i
    rfl
  have hdet' : M'.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp w402800)).ne_zero
  have hsum : ∀ q, ∑ i : Fin N, MvPolynomial.aeval z (A' q (e.symm i)) * v (e.symm i) =
      ∑ i, MvPolynomial.aeval z (A' q i) * v i := fun q =>
    Equiv.sum_comp e.symm (fun i => MvPolynomial.aeval z (A' q i) * v i)
  obtain ⟨p, hp⟩ : ∃ p, w996693 p = none := by
    by_contra w713276
    push Not at w713276
    apply hdet'
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i => v (e.symm i), fun h0 => ?_, ?_⟩
    · have := congrFun h0 (e i₀)
      simp [hv₀] at this
    · ext j
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (w713276 j)
      simp only [Matrix.mulVec, dotProduct, M', M, Pi.zero_apply]
      rw [hsum, hl]
      exact w573381 l
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let o : Fin N := ⟨0, hN⟩
  let σ := Equiv.swap o p
  let Pm : Fin N → Fin N → MvPolynomial κ ℤ := fun l i => A' (w996693 (σ l)) (e.symm i)
  let t : Fin N → F := fun i => v (e.symm i)
  have w557112 : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)).det ≠ 0 := by
    have : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)) = M'.submatrix σ id := by
      ext l i; rfl
    rw [this, Matrix.det_permute]
    refine mul_ne_zero ?_ hdet'
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have heq : ∀ l, ∑ i, MvPolynomial.aeval z (Pm l i) * t i = if (l : ℕ) = 0 then 1 else 0 := by
    intro l
    simp only [Pm, t]
    rw [hsum]
    by_cases hl : (l : ℕ) = 0
    · have hlo : l = o := Fin.ext hl
      simp only [hl, ite_true]
      rw [hlo, show σ o = p from Equiv.swap_apply_left o p, hp]
      simp [A', hv₀]
    · simp only [hl, ite_false]
      have hσ : σ l ≠ p := by
        intro h
        apply hl
        have : l = o := σ.injective (h.trans (Equiv.swap_apply_left o p).symm)
        rw [this]
      obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp fun h => hσ (w697487 (h.trans hp.symm))
      rw [hl']
      exact w573381 l'
  have key := w218170.w666952 F N b κ Pm (fun _ _ => hA' _ _) z t w557112 heq
  calc ht (v i) = ht (t (e i)) := by simp [t]
    _ ≤ w552837.w712361 t := w746290  t (e i)
    _ ≤ _ := by simpa only [ht] using key

end w199437

section w991617
variable {σ : Type}

theorem w586498 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.1

theorem w721313 (i : σ) : v992012 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 0 0 0 0).2.2.1 i

theorem w191211 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) :
    v992012 g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 m h

theorem w480969 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 hP

theorem w248387 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P) (hQ : v992012 g' Q) :
    v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem w266155 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem w418337 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, v992012 g (f i)) : v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem w975226 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, v992012 g (M i j)) :
    v992012 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem w152574 {g : ℕ} (R : MvPolynomial (Option σ) ℤ) (h : v992012 g R)
    (k : ℕ) :
    v992012 g ((MvPolynomial.optionEquivLeft ℤ σ R).coeff k) :=
  ((w951798 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 k

end w991617

section w925169
variable {F : Type} [Field F]

def w581235 {m : ℕ} (c : Fin m → F) : F[X] := ∑ a : Fin m, C (c a) * X ^ (a : ℕ)

theorem w817464 {m : ℕ} (c : Fin m → F) (j : ℕ) :
    (w581235 c).coeff j = if h : j < m then c ⟨j, h⟩ else 0 := by
  simp only [w581235, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun b _ hb => by
      simp only [ite_eq_right_iff]; intro hj; exact absurd (Fin.ext hj.symm) hb) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun b _ => by
      have := b.isLt; simp only [ite_eq_right_iff]; intro hj; omega

theorem w371896 {m : ℕ} (c : Fin m → F) : (w581235 c).natDegree ≤ m - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := a.isLt; omega)

theorem w661338 (p : F[X]) {m : ℕ} (h : p = 0 ∨ p.natDegree < m) :
    w581235 (fun a : Fin m => p.coeff a) = p := by
  ext j
  rw [w817464]
  split_ifs with hj
  · rfl
  · rcases h with rfl | h
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem w995264 {k m : ℕ} (Δ : F[X]) (x : Fin k → F) (y : Fin m → F) (l : ℕ) :
    (w581235 x * derivative Δ - w581235 y * Δ).coeff l =
      ∑ a : Fin k, x a *
        (if (a : ℕ) ≤ l then Δ.coeff (l - a + 1) * (((l - a : ℕ) : F) + 1) else 0) -
      ∑ b : Fin m, y b * (if (b : ℕ) ≤ l then Δ.coeff (l - b) else 0) := by
  simp only [w581235, coeff_sub, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]

variable [NumberField F] [DecidableEq F] [CharZero F]

theorem w377718 {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    w218170.w015623 n b ≤ w218170.w015623 n' b' := by
  unfold w218170.w015623
  have := Nat.mul_le_mul hn hb
  exact Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem w758060 (Δ : F[X]) (hΔ : Δ ≠ 0) {D : ℕ} (hD : Δ.natDegree ≤ D) {B : ℝ}
    (hB : ∀ j, ht (Δ.coeff j) ≤ B) (j : ℕ) :
    ht ((radical Δ).coeff j) ≤
      w218170.w015623 (2 * D + 1) (2 * D + 1) * ((D + 1) * B + 1) := by
  set w109557 := Δ.natDegree with hD0
  set r := radical Δ with hr
  set k := r.natDegree with hk
  have w352744 : k ≤ w109557 := natDegree_radical_le
  have hB0 : 0 ≤ B := (w552000 _).trans (hB 0)
  obtain ⟨w, hw⟩ := divRadical_dvd_derivative Δ
  have hrs : r * derivative Δ = w * Δ := by
    rw [hw]
    conv_rhs => rw [← EuclideanDomain.radical_mul_divRadical (a := Δ)]
    ring
  have w642418 : w = 0 ∨ w.natDegree < k := by
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    right
    have w579870 : derivative Δ ≠ 0 := fun h => hw0 (by
      rw [h, mul_zero] at hrs
      exact (mul_eq_zero.mp hrs.symm).resolve_right hΔ)
    have hD1 : w109557 ≠ 0 := fun h => w579870 (derivative_of_natDegree_zero h)
    have h1 : k + (derivative Δ).natDegree = w.natDegree + w109557 := by
      have := congrArg natDegree hrs
      rwa [natDegree_mul radical_ne_zero w579870, natDegree_mul hw0 hΔ] at this
    have h2 : (derivative Δ).natDegree ≤ w109557 - 1 := natDegree_derivative_le Δ
    omega
  let z : Fin (w109557 + 1) → F := fun c => Δ.coeff c
  let w593578 : ℕ → MvPolynomial (Fin (w109557 + 1)) ℤ := fun j =>
    if h : j ≤ w109557 then MvPolynomial.X ⟨j, by omega⟩ else 0
  have w860387 : ∀ j, MvPolynomial.aeval z (w593578 j) = Δ.coeff j := by
    intro j
    by_cases h : j ≤ w109557
    · simp [w593578, h, z]
    · simp only [w593578, h, dite_false, map_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have w861038 : ∀ j, v992012 1 (w593578 j) := by
    intro j
    by_cases h : j ≤ w109557
    · simp only [w593578, h, dite_true]; exact w721313 _
    · simp only [w593578, h, dite_false]; exact w231464 _
  let A : Fin (k + w109557) → Fin (k + 1) ⊕ Fin k → MvPolynomial (Fin (w109557 + 1)) ℤ := fun l i =>
    Sum.elim (fun a : Fin (k + 1) => if (a : ℕ) ≤ l then
        w593578 (l - a + 1) * MvPolynomial.C (((l - a : ℕ) : ℤ) + 1) else 0)
      (fun b : Fin k => if (b : ℕ) ≤ l then -w593578 (l - b) else 0) i
  have w914168 : ∀ l i, v992012 (k + w109557 + 1) (A l i) := by
    intro l i
    cases i with
    | inl a =>
      simp only [A, Sum.elim_inl]
      split_ifs with h
      · have habs : (((l - a : ℕ) : ℤ) + 1).natAbs ≤ 2 ^ (k + w109557) := by
          have : (((l - a : ℕ) : ℤ) + 1).natAbs = l - a + 1 := by omega
          rw [this]
          exact (show (l : ℕ) - a + 1 ≤ k + w109557 by omega).trans Nat.lt_two_pow_self.le
        exact w586498 (by omega) (w248387 (w861038 _) (w191211 _ habs))
      · exact w231464 _
    | inr b =>
      simp only [A, Sum.elim_inr]
      split_ifs
      · exact w586498 (by omega) (w480969 (w861038 _))
      · exact w231464 _
  have w317217 : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : Fin (k + w109557)),
      ∑ i, MvPolynomial.aeval z (A l i) * x i =
        (w581235 (fun a => x (Sum.inl a)) * derivative Δ -
          w581235 (fun b => x (Sum.inr b)) * Δ).coeff l := by
    intro x l
    rw [w995264, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
    · simp only [A, Sum.elim_inl]
      split_ifs
      · simp [w860387, mul_comm]
      · simp
    · simp only [A, Sum.elim_inr]
      split_ifs
      · simp [w860387, mul_comm]
      · simp
  have w307406 : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : ℕ), k + w109557 ≤ l →
      (w581235 (fun a => x (Sum.inl a)) * derivative Δ -
          w581235 (fun b => x (Sum.inr b)) * Δ).coeff l = 0 := by
    intro x l hl
    rw [w995264]
    rw [Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun b _ => ?_, sub_zero]
    · have := b.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · have := a.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let i₀ : Fin (k + 1) ⊕ Fin k := Sum.inl (Fin.last k)
  let v : Fin (k + 1) ⊕ Fin k → F := Sum.elim (fun a => r.coeff a) (fun b => w.coeff b)
  have hv₀ : v i₀ = 1 := (w448080 Δ).coeff_natDegree
  have w573381 : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0 := by
    intro l
    rw [w317217]
    have e1 : w581235 (fun a : Fin (k + 1) => v (Sum.inl a)) = r :=
      w661338 r (Or.inr (by omega))
    have e2 : w581235 (fun b : Fin k => v (Sum.inr b)) = w := w661338 w w642418
    rw [e1, e2, hrs, sub_self, coeff_zero]
  have huniq : ∀ x : Fin (k + 1) ⊕ Fin k → F,
      (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0 := by
    intro x hx hx0
    have w724196 : w581235 (fun a => x (Sum.inl a)) * derivative Δ =
        w581235 (fun b => x (Sum.inr b)) * Δ := by
      rw [← sub_eq_zero]
      ext l
      rw [coeff_zero]
      by_cases hl : l < k + w109557
      · rw [show l = ((⟨l, hl⟩ : Fin (k + w109557)) : ℕ) from rfl, ← w317217 x ⟨l, hl⟩]
        exact hx ⟨l, hl⟩
      · exact w307406 x l (by omega)
    have hdvd := w470383 Δ _ _ w724196
    have hr0 : w581235 (fun a => x (Sum.inl a)) = 0 := by
      by_contra w713276
      have h1 : k ≤ (w581235 (fun a => x (Sum.inl a))).natDegree := natDegree_le_of_dvd hdvd w713276
      have h2 : (w581235 (fun a => x (Sum.inl a))).natDegree ≤ k + 1 - 1 :=
        w371896 (fun a => x (Sum.inl a))
      have h3 : (w581235 (fun a => x (Sum.inl a))).coeff k = 0 := by
        rw [w817464]
        simp only [show k < k + 1 by omega, ↓reduceDIte]
        exact hx0
      have h4 : (w581235 (fun a => x (Sum.inl a))).natDegree = k := by omega
      exact w713276 (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h4, h3]))
    have w190203 : w581235 (fun b => x (Sum.inr b)) = 0 := by
      rw [hr0, zero_mul] at w724196
      exact (mul_eq_zero.mp w724196.symm).resolve_right hΔ
    funext i
    cases i with
    | inl a =>
      have := congrArg (fun p => p.coeff a) hr0
      simpa [w817464, a.isLt] using this
    | inr b =>
      have := congrArg (fun p => p.coeff b) w190203
      simpa [w817464, b.isLt] using this
  have hsum : ∑ c, ht (z c) ≤ (D + 1) * B := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin (w109557 + 1), B := Finset.sum_le_sum fun c _ => hB _
      _ = (w109557 + 1 : ℕ) * B := by simp
      _ ≤ (D + 1) * B := by gcongr; push_cast; exact_mod_cast (by omega : w109557 + 1 ≤ D + 1)
  have hC : w218170.w015623 (Fintype.card (Fin (k + 1) ⊕ Fin k)) (k + w109557 + 1) ≤
      w218170.w015623 (2 * D + 1) (2 * D + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact w377718 (by omega) (by omega)
  have hpos : 0 ≤ (w218170.w015623 (2 * D + 1) (2 * D + 1) : ℝ) * ((D + 1) * B + 1) := by
    positivity
  by_cases hj : j ≤ k
  · have key := w161936 A w914168 z v i₀ hv₀ w573381 huniq (Sum.inl ⟨j, by omega⟩)
    calc ht (r.coeff j) = ht (v (Sum.inl ⟨j, by omega⟩)) := rfl
      _ ≤ _ := key
      _ ≤ _ := mul_le_mul (by exact_mod_cast hC) (by linarith [hsum])
          (by have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => w552000 (z c); linarith)
          (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), w158926]
    exact hpos

end w925169

end w387988.w897473.w563088
