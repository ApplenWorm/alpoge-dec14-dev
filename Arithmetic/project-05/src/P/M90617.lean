import P.M90124

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

section Slice

variable {σ K : Type} [Field K]

private lemma w309003 {q : ℕ} (hq : 0 < q) (β : σ →₀ ℕ) :
    Function.Injective fun a : σ →₀ ℕ => β + q • a := by
  intro a b h
  ext v
  have := congrArg (fun m : σ →₀ ℕ => m v) h
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)

private def slice (q : ℕ) (hq : 0 < q) (β : σ →₀ ℕ) (F : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ a ∈ F.support.preimage (fun a => β + q • a) (w309003 hq β).injOn,
    monomial a (F.coeff (β + q • a))

private lemma w673128 (q : ℕ) (hq : 0 < q) (β : σ →₀ ℕ) (F : MvPolynomial σ K) (a : σ →₀ ℕ) :
    (slice q hq β F).coeff a = F.coeff (β + q • a) := by
  classical
  rw [slice, MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_preimage, MvPolynomial.mem_support_iff, not_not] at h
    exact h.symm

private lemma w829274 (q : ℕ) (hq : 0 < q) (β : σ →₀ ℕ) (F G : MvPolynomial σ K) :
    slice q hq β (F + G) = slice q hq β F + slice q hq β G := by
  ext; simp [w673128]

private def w593475 (q : ℕ) (hq : 0 < q) (β : σ →₀ ℕ) : MvPolynomial σ K →+ MvPolynomial σ K where
  toFun := slice q hq β
  map_zero' := by ext; simp [w673128]
  map_add' := w829274 q hq β

private lemma w691646 {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q) (a b c : σ →₀ ℕ) :
    c + q • b = β + q • a ↔ b ≤ a ∧ c = β + q • (a - b) := by
  constructor
  · intro h
    have w573381 : ∀ v, c v + q * b v = β v + q * a v := fun v => by
      simpa using congrArg (fun m : σ →₀ ℕ => m v) h
    have hle : b ≤ a := by
      rw [Finsupp.le_def]
      intro v
      by_contra hlt
      push Not at hlt
      have h1 := w573381 v
      have h2 := hβ v
      have h3 : q * (a v + 1) ≤ q * b v := Nat.mul_le_mul_left q hlt
      rw [Nat.mul_add] at h3
      omega
    refine ⟨hle, ?_⟩
    ext v
    have h1 := w573381 v
    have h2 : q * b v ≤ q * a v := Nat.mul_le_mul_left q (Finsupp.le_def.1 hle v)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.tsub_apply, smul_eq_mul, Nat.mul_sub]
    omega
  · rintro ⟨hle, rfl⟩
    ext v
    have h2 : q * b v ≤ q * a v := Nat.mul_le_mul_left q (Finsupp.le_def.1 hle v)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.tsub_apply, smul_eq_mul, Nat.mul_sub]
    omega

private lemma w980398 {q : ℕ} (hq : 0 < q) {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (A h : MvPolynomial σ K) : slice q hq β (A * expand q h) = slice q hq β A * h := by
  classical
  induction A using MvPolynomial.induction_on' with
  | monomial c r =>
    induction h using MvPolynomial.induction_on' with
    | monomial b s =>
      ext a
      rw [expand_monomial, monomial_mul_monomial, w673128, coeff_mul_monomial', coeff_monomial]
      by_cases hba : b ≤ a
      · rw [ite_eq_left hba, w673128, coeff_monomial]
        by_cases hc : c = β + q • (a - b)
        · rw [ite_eq_left ((w691646 hβ a b c).2 ⟨hba, hc⟩), ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc ((w691646 hβ a b c).1 h).2), ite_eq_right hc, zero_mul]
      · rw [ite_eq_right hba, ite_eq_right (fun h => hba ((w691646 hβ a b c).1 h).1)]
    | add h₁ h₂ ih₁ ih₂ =>
      rw [map_add, mul_add, w829274, ih₁, ih₂, mul_add]
  | add A₁ A₂ ih₁ ih₂ =>
    rw [add_mul, w829274, ih₁, ih₂, w829274, add_mul]

end Slice

private lemma w207439 {σ K : Type} [Field K] {w : σ → ℕ} {A B : MvPolynomial σ K} {x y : ℕ}
    (hA : w548576 w A x) (hB : w548576 w B y) : w548576 w (A * B) (x + y) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hm)
  rw [map_add]
  exact Nat.add_le_add (hA a ha) (hB b hb)

private lemma w422395 {σ K : Type} [Field K] {w : σ → ℕ} {A : MvPolynomial σ K} {x : ℕ}
    (hA : w548576 w A x) (n : ℕ) : w548576 w (A ^ n) (n * x) := by
  induction n with
  | zero =>
    intro m hm
    classical
    rw [pow_zero, ← C_1, support_C] at hm
    simp only [one_ne_zero, ite_false, Finset.mem_singleton] at hm
    simp [hm]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w207439 ih hA

private lemma w567770 {A ι : Type} [CommRing A] [Fintype ι] [Nonempty ι] (g : ι → A) (q : ℕ) :
    Ideal.span (Set.range g) ^ (Fintype.card ι * q) ≤ Ideal.span (Set.range fun j => g j ^ q) := by
  classical
  have hle : Ideal.span (Set.range g) ≤ ∑ j, Ideal.span {g j} := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Finset.single_le_sum (f := fun j => Ideal.span {g j}) (fun _ _ => bot_le) (Finset.mem_univ j)
      (Ideal.subset_span rfl)
  refine (Ideal.pow_right_mono hle _).trans ?_
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_induction _ (· ≤ Ideal.span (Set.range fun j => g j ^ q))
    (fun a b ha hb => by rw [Submodule.add_eq_sup]; exact sup_le ha hb) bot_le ?_
  intro k hk
  rw [Finset.mem_piAntidiag] at hk
  obtain ⟨j, hj⟩ : ∃ j, q ≤ k j := by
    by_contra h
    push Not at h
    have hlt : ∑ j, k j < ∑ _j : ι, q := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
    rw [hk.1, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  refine Ideal.mul_le_right.trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  refine Ideal.mul_le_left.trans ?_
  refine (Ideal.pow_le_pow_right hj).trans ?_
  rw [Ideal.span_singleton_pow]
  exact Ideal.span_mono (Set.singleton_subset_iff.2 ⟨j, rfl⟩)

theorem w550129 : w917975 := by
  intro w418967 p _ σ K _ _ _ _ w S J R ρ c hρ hR hRS w806785 w675626
  classical
  obtain ⟨g, s, w564648, w462571⟩ := w418967 σ K J
  have hp : p.Prime := Fact.out
  set e := s + ρ
  set q := p ^ e
  have hsq : s + ρ < q := Nat.lt_pow_self hp.one_lt
  have hq : 0 < q := by omega
  set i := (Fintype.card σ + 2) * q / ρ
  have hi1 : i * ρ ≤ (Fintype.card σ + 2) * q := Nat.div_mul_le_self _ _
  have w264240 : (Fintype.card σ + 2) * q < i * ρ + ρ := Nat.lt_div_mul_add hρ
  have w869122 : s + (Fintype.card σ + 1) * q ≤ ρ * i := by
    have : (Fintype.card σ + 2) * q = (Fintype.card σ + 1) * q + q := by ring
    rw [mul_comm ρ]
    omega
  have hmem : R ^ i ∈ Ideal.span (Set.range fun j => g j ^ q) := by
    have h1 : R ^ i ∈ J ^ (s + (Fintype.card σ + 1) * q) :=
      Ideal.pow_le_pow_right w869122 (by rw [pow_mul]; exact Ideal.pow_mem_pow w806785 i)
    have h2 := w567770 g q
    rw [Fintype.card_fin] at h2
    exact h2 (w462571 ((Fintype.card σ + 1) * q) h1)
  obtain ⟨A, hA⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  set r : K →+* K := ((iterateFrobeniusEquiv K p e).symm : K →+* K)
  have w432456 : ∀ h : MvPolynomial σ K, map r h ^ q = expand q h := by
    intro h
    rw [← map_iterateFrobenius_expand p (map r h) e, ← map_expand, map_map]
    have : (iterateFrobenius K p e).comp r = RingHom.id K := by
      ext x
      exact (iterateFrobeniusEquiv K p e).apply_symm_apply x
    rw [this, map_id]
  set F := map r (R ^ i) with hF
  have w715850 : F = ∑ j, map r (A j) * expand q (g j) := by
    rw [hF, ← hA, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, w432456]
  have hF0 : F ≠ 0 := fun h =>
    pow_ne_zero i hR (map_injective r r.injective (h.trans (map_zero (map r)).symm))
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hF0
  set β : σ →₀ ℕ := m.mapRange (· % q) (Nat.zero_mod q)
  set a₀ : σ →₀ ℕ := m.mapRange (· / q) (Nat.zero_div q)
  have hβ : ∀ v, β v < q := fun v => Nat.mod_lt _ hq
  have hm' : m = β + q • a₀ := by
    ext v
    simp [β, a₀, Nat.mod_add_div]
  refine ⟨slice q hq β F, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun P : MvPolynomial σ K => P.coeff a₀) h
    simp only [w673128, ← hm', AddMonoidAlgebra.coeff_zero] at this
    exact hm this
  · rw [MvPolynomial.mem_supported] at hRS ⊢
    intro v w573381
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at w573381
    obtain ⟨a, ha, hva⟩ := w573381
    rw [MvPolynomial.mem_support_iff, w673128] at ha
    apply hRS
    apply vars_pow R i
    apply vars_map (f := r)
    rw [mem_vars_iff_mem_support]
    refine ⟨β + q • a, MvPolynomial.mem_support_iff.2 ha, ?_⟩
    rw [Finsupp.mem_support_iff] at hva ⊢
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have : 0 < q * a v := Nat.mul_pos hq (Nat.pos_of_ne_zero hva)
    omega
  · have key : slice q hq β F = ∑ j, slice q hq β (map r (A j)) * g j := by
      rw [w715850]
      have := map_sum (w593475 (K := K) q hq β) (fun j => map r (A j) * expand q (g j)) Finset.univ
      simp only [w593475, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
      rw [this]
      exact Finset.sum_congr rfl fun j _ => w980398 hq hβ _ _
    rw [key]
    exact J.sum_mem fun j _ => J.mul_mem_left _ (w564648 j)
  · intro a ha
    rw [MvPolynomial.mem_support_iff, w673128] at ha
    have h1 : β + q • a ∈ (R ^ i).support := support_map_subset r _ (MvPolynomial.mem_support_iff.2 ha)
    have h2 := w422395 w675626 i _ h1
    rw [map_add, map_nsmul, smul_eq_mul] at h2
    have h3 : q * weight w a ≤ q * ((Fintype.card σ + 2) * c) := by
      calc q * weight w a ≤ i * (c * ρ) := by omega
        _ = c * (i * ρ) := by ring
        _ ≤ c * ((Fintype.card σ + 2) * q) := Nat.mul_le_mul_left c hi1
        _ = q * ((Fintype.card σ + 2) * c) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hq

end w439130.w846084
