import Mathlib
import P.M83732
import P.M03006

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425
noncomputable section

section w831843
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem w249185 [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (a : ι → Ω) (ha : a ≠ 0)
    [FiniteDimensional (adjoin k (v343061 a)) Ω] :
    ∃ r : ℕ, 0 < r ∧ ∃ (n M : ℕ) (q : Fin n ⊕ Fin M → Ω), 0 < n ∧
      (∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ w681898 k a r) ∧ adjoin k (v343061 q) = ⊤ ∧
      (∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0) ∧
      (∀ O : ValuationSubring Ω, Over k O → w874281 O (q ∘ Sum.inl) = w874281 O q) ∧
      ∀ (j : ℕ) (s : Ω), s ∈ w681898 k a (r * j) →
        ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s :=
  w955610.w496948.w831843 a ha

theorem w529616 (f : Ω →+* Ω) (O : ValuationSubring Ω) (a b : Ω) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact (map_eq_zero f).symm
  · have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
    have h1 : ∀ (A : ValuationSubring Ω) (x y : Ω), y ≠ 0 →
        (A.valuation x ≤ A.valuation y ↔ x / y ∈ A) := by
      intro A x y hy
      rw [← ValuationSubring.valuation_le_one_iff, Valuation.map_div]
      have w713276 : A.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
      have hpos : 0 < A.valuation y := by
        first
          | exact zero_lt_iff.2 w713276
          | exact pos_iff_ne_zero.2 w713276
          | exact lt_of_le_of_ne zero_le' (Ne.symm w713276)
      exact (div_le_one₀ hpos).symm
    rw [h1 _ a b hb, h1 O (f a) (f b) hfb, ValuationSubring.mem_comap, map_div₀]

theorem w221770 (φ : Ω →ₐ[k] Ω) (O : ValuationSubring Ω) (hO : Over k O) :
    Over k (O.comap (φ : Ω →+* Ω)) := by
  intro c
  rw [ValuationSubring.mem_comap]
  show φ (algebraMap k Ω c) ∈ O
  rw [φ.commutes]
  exact hO c

theorem w903672 {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (x : ι → Ω) :
    ∃ e : Ω, (O.comap f).valuation e = w874281 (O.comap f) x ∧ O.valuation (f e) = w874281 O (f ∘ x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, ?_, ?_⟩
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero]
      exact le_antisymm zero_le' bot_le
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero, map_zero]
      exact le_antisymm zero_le' bot_le
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty
        (fun i => (O.comap f).valuation (x i))
    refine ⟨x j, hj.symm, ?_⟩
    apply le_antisymm
    · exact Finset.le_sup (f := fun i => O.valuation ((f ∘ x) i)) (Finset.mem_univ j)
    · apply Finset.sup_le
      intro i _
      have hle : (O.comap f).valuation (x i) ≤ (O.comap f).valuation (x j) := by
        rw [← hj]
        exact Finset.le_sup (f := fun i => (O.comap f).valuation (x i)) (Finset.mem_univ i)
      exact (w529616 f O _ _).1 hle

theorem w010863 {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω) (r : ℕ) (x : Ω)
    (hx : (O.comap f).valuation x ≤ w874281 (O.comap f) a ^ r) : O.valuation (f x) ≤ w874281 O (f ∘ a) ^ r := by
  obtain ⟨e, he, w681963⟩ := w903672 f O a
  rw [← he, ← map_pow (O.comap f).valuation] at hx
  rw [← w681963, ← map_pow O.valuation, ← map_pow f]
  exact (w529616 f O _ _).1 hx

theorem w593108 {ι σ : Type} [Fintype ι] [Fintype σ] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω)
    (q : σ → Ω) (r : ℕ) (h : w874281 (O.comap f) q = w874281 (O.comap f) a ^ r) :
    w874281 O (f ∘ q) = w874281 O (f ∘ a) ^ r := by
  obtain ⟨e, he, w681963⟩ := w903672 f O a
  obtain ⟨e2, w441559, w855628⟩ := w903672 f O q
  rw [← he, ← w441559, ← map_pow (O.comap f).valuation] at h
  rw [← w681963, ← w855628, ← map_pow O.valuation, ← map_pow f]
  exact le_antisymm ((w529616 f O _ _).1 h.le) ((w529616 f O _ _).1 h.ge)

theorem w820416 {σ : Type} [Fintype σ] (O : ValuationSubring Ω) (x : σ → Ω) (c : Ω) :
    w874281 O (fun i => x i * c) = w874281 O x * O.valuation c := by
  unfold w874281
  simp only [Valuation.map_mul]
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · rw [Finset.univ_eq_empty, Finset.sup_empty, Finset.sup_empty]
    have hb : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le'
    rw [hb, zero_mul]
  · apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have hle := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
      first
        | exact mul_le_mul' hle (le_refl _)
        | exact mul_le_mul_of_nonneg_right hle zero_le'
        | exact mul_le_mul_right hle _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset σ) Finset.univ_nonempty
        (fun i => O.valuation (x i))
      rw [hj]
      exact Finset.le_sup (f := fun i => O.valuation (x i) * O.valuation c) (Finset.mem_univ j)

theorem w033384 {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → w874281 O (φ ∘ a) = w874281 O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ w681898 k a r) (i : σ) :
    φ (q i) * (g ^ r)⁻¹ ∈ w681898 k a (r * d) := by
  intro O hO
  have w494166 := w221770 φ O hO
  have w751579 : q i ∈ w681898 k a r := (hq (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : O.valuation (φ (q i)) ≤ w874281 O (φ ∘ a) ^ r :=
    w010863 (φ : Ω →+* Ω) O a r (q i) (w751579 _ w494166)
  rw [h O hO] at h1
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  calc O.valuation (φ (q i) * (g ^ r)⁻¹) = O.valuation (φ (q i)) * (O.valuation g ^ r)⁻¹ := by
        rw [Valuation.map_mul, map_inv₀, map_pow]
    _ ≤ (w874281 O a ^ d * O.valuation g) ^ r * (O.valuation g ^ r)⁻¹ := by
        first
          | exact mul_le_mul' h1 (le_refl _)
          | exact mul_le_mul_of_nonneg_right h1 zero_le'
          | exact mul_le_mul_right h1 _
    _ = w874281 O a ^ (r * d) := by
        rw [mul_pow, ← pow_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one, mul_comm d r]

theorem w205579 {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → w874281 O (φ ∘ a) = w874281 O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ w681898 k a r) (O : ValuationSubring Ω) (hO : Over k O) :
    w874281 O (fun i => φ (q i) * (g ^ r)⁻¹) = w874281 O q ^ d := by
  have w494166 := w221770 φ O hO
  have hv' : w874281 (O.comap (φ : Ω →+* Ω)) q = w874281 (O.comap (φ : Ω →+* Ω)) a ^ r := w676601 hq _ w494166
  have hφ : w874281 O (φ ∘ q) = w874281 O (φ ∘ a) ^ r := w593108 (φ : Ω →+* Ω) O a q r hv'
  have w573381 : w874281 O q = w874281 O a ^ r := w676601 hq O hO
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hmul : w874281 O (fun i => φ (q i) * (g ^ r)⁻¹) = w874281 O (φ ∘ q) * O.valuation ((g ^ r)⁻¹) :=
    w820416 O (φ ∘ q) _
  rw [hmul, hφ, h O hO, w573381, map_inv₀, map_pow, mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one,
    ← pow_mul, ← pow_mul, mul_comm d r]

theorem w390718 [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0)
    (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d) [FiniteDimensional (adjoin k (v343061 a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → w874281 O (φ ∘ a) = w874281 O a ^ d * O.valuation g) :
    ∃ (T : w911996 k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (v343061 q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.v987712 q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ w874281 O a ^ r := by
  obtain ⟨r, hr, n, M, q, hn, hq, htop, hind, hint, hgen⟩ := w249185 (k := k) a ha
  have w573381 : ∀ O : ValuationSubring Ω, Over k O → w874281 O q = w874281 O a ^ r := fun O hO => w676601 hq O hO
  have hF : ∀ i, ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous d ∧ aeval q P = φ (q i) * (g ^ r)⁻¹ :=
    fun i => hgen d _ (w033384 φ hg h hq i)
  choose F w995398 w205586 using hF
  have hnorm : ∀ (j : ℕ) (s : Ω), (∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ w874281 O q ^ j) →
      ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s := by
    intro j s hs
    apply hgen j s
    intro O hO
    have hs' := hs O hO
    rwa [w573381 O hO, ← pow_mul] at hs'
  have hbase : ∀ O : ValuationSubring Ω, Over k O → w874281 O (fun i => aeval q (F i)) = w874281 O q ^ d := by
    intro O hO
    simp only [w205586]
    exact w205579 φ hg h hq O hO
  have hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0 := by
    intro m P hP h0
    have e : (fun i => aeval q (F i)) = fun i => (g ^ r)⁻¹ * φ (q i) := by
      funext i
      rw [w205586, mul_comm]
    have w653643 : aeval (fun i => φ (q i)) P = φ (aeval q P) := by
      rw [← MvPolynomial.comp_aeval]
      rfl
    rw [e, w510739 hP, w653643, h0, map_zero, mul_zero]
  refine ⟨w737004 q d hd hn F w995398 hind hint hnorm hbase hmaps, q, r, rfl, hr, htop, ?_, ?_, ?_⟩
  · intro m P hP
    exact w318308 q hP
  · funext i
    have e : g ^ r * aeval q (F i) = φ (q i) := by
      rw [w205586 i, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hg), mul_one]
    exact e.symm
  · intro s
    exact hq s

end w831843

section w552296
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def w530658 (S : w911996 k) (b : ℕ) (i : S.ι) : S.R := (bind₁ S.F)^[b] (X i)


theorem w539407 (S : w911996 k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (P : S.R) :
    aeval y ((bind₁ S.F)^[b] P) = aeval (S.v987712^[b] y) P := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.v987712 y)

theorem w677276 {σ : Type} (F : σ → MvPolynomial σ k) {d m : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (P : MvPolynomial σ k) (hP : P.IsHomogeneous m) : (bind₁ F P).IsHomogeneous (d * m) := by
  have h := hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C σ r) hF
  show (aeval F P).IsHomogeneous (d * m)
  rw [aeval_def]
  exact h

theorem w633095 (S : w911996 k) (b : ℕ) (P : S.R) : bind₁ (w530658 S b) P = (bind₁ S.F)^[b] P := by
  induction b generalizing P with
  | zero =>
    show bind₁ (fun i => (X i : S.R)) P = P
    rw [bind₁_X_left]
    rfl
  | succ b ih =>
    have e : w530658 S (b + 1) = fun i => bind₁ S.F (w530658 S b i) := by
      funext i
      exact Function.iterate_succ_apply' _ _ _
    rw [e, ← bind₁_bind₁, ih, ← Function.iterate_succ_apply' (bind₁ S.F) b P]

theorem w856801 (S : w911996 k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : (bind₁ S.F)^[b] P ∈ S.I := by
  induction b with
  | zero => exact hP
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact S.maps _ ih

theorem w252381 (S : w911996 k) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (hy : S.I ≤ w001567 k y) :
    S.I ≤ w001567 k (S.v987712 y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ w001567 k y := hy (S.maps P hP)
  rw [w001567, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1

theorem w202297 (S : w911996 k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (fun i => aeval y (w530658 S b i)) = S.v987712^[b] y := by
  funext i
  show aeval y ((bind₁ S.F)^[b] (X i)) = _
  rw [w539407, aeval_X]

theorem w337520 (S : w911996 k) (b : ℕ) (i : S.ι) : (w530658 S b i).IsHomogeneous (S.d ^ b) := by
  induction b with
  | zero => exact isHomogeneous_X k i
  | succ b ih =>
    show ((bind₁ S.F)^[b + 1] (X i)).IsHomogeneous (S.d ^ (b + 1))
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    exact w677276 S.F S.w169362 _ ih

theorem w564616 (S : w911996 k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : bind₁ (w530658 S b) P ∈ S.I := by
  rw [w633095]
  exact w856801 S b P hP

theorem w931700 (S : w911996 k) (b : ℕ) (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (O : ValuationSubring Ω')
    (hO : Over k O) (hy : S.I ≤ w001567 k y) :
    max 1 (w874281 O fun i => aeval y (w530658 S b (.inl i))) = max 1 (w874281 O fun i => y (.inl i)) ^ (S.d ^ b) := by
  have h1 : (fun i => aeval y (w530658 S b (.inl i))) = fun i => (S.v987712^[b] y) (.inl i) := by
    funext i
    exact congrFun (w202297 S b y) (.inl i)
  rw [h1]
  clear h1
  induction b generalizing y with
  | zero =>
    rw [pow_zero, pow_one]
    rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih (S.v987712 y) (w252381 S y hy)]
    have hp := S.pole Ω' y O hO hy
    have e : (w874281 O fun i => S.v987712 y (.inl i)) = w874281 O fun i => aeval y (S.F (.inl i)) := rfl
    rw [e, hp, ← pow_mul, pow_succ']

def w446377 (S : w911996 k) (b : ℕ) (hb : 0 < b) : w911996 k :=
  { S with
    d := S.d ^ b
    two_le := le_trans S.two_le (Nat.le_self_pow hb.ne' _)
    F := w530658 S b
    maps := w564616 S b
    pole := w931700 S b
    w169362 := w337520 S b }

theorem w681182 (S : w911996 k) (b : ℕ) (hb : 0 < b) (j : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (w446377 S b hb).v987712^[j] y = S.v987712^[b * j] y := by
  have happ : ∀ z : S.ι → Ω', (w446377 S b hb).v987712 z = S.v987712^[b] z := fun z => w202297 S b z
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    show (w446377 S b hb).v987712^[j] ((w446377 S b hb).v987712 y) = _
    rw [ih ((w446377 S b hb).v987712 y), happ, ← Function.iterate_add_apply, show b * (j + 1) = b * j + b by ring]

def w776160 (S : w911996 k) (b : ℕ) (hb : 0 < b) (Q : Quot (w446377 S b hb)) : Quot S where
  T := Q.T
  b := b * Q.b
  m := Q.m
  b_pos := Nat.mul_pos hb Q.b_pos
  deg := by rw [Q.deg, pow_mul]; rfl
  dim := Q.dim
  D := Q.D
  prime := Q.prime
  left := Q.left
  right := Q.right
  scale := Q.scale
  trdeg := Q.trdeg
  step := fun Ω' _ _ y q h => by
    rw [← w681182 S b hb]
    exact Q.step Ω' y q h
  w069986 := fun Ω' _ _ _ y q hy h => by
    rw [← w681182 S b hb] at h
    exact Q.w069986 Ω' y q hy h
  fibre := Q.fibre

end w552296

end
end w955610
