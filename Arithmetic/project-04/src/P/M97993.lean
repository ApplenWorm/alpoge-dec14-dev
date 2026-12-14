import P.M19154

set_option autoImplicit false
noncomputable section
namespace w803620.w186228.w599178
open IntermediateField w740347.w196953.J Submodule
open Set (range range_subset_iff)
open Fintype (card)

variable {k F K S β σ κ : Type} [Field k] [Field F] [Field K] [Field S] [Algebra F K] {l : ℕ} {V : Submodule F K} {X : K} {e : Fin l → K}

theorem v454453 (hX : X ∈ V) (he : ∀ j, X * e j ∈ V) (ν : Fin l → ℕ) {n : ℕ} (h : ∑ j, ν j ≤ n) : (∏ j, e j ^ ν j) * X ^ n ∈ V ^ n := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  have p : ∀ s : Finset (Fin l), ∏ j ∈ s, (X * e j) ^ ν j ∈ V ^ ∑ j ∈ s, ν j := fun s => by
    induction s using Finset.cons_induction with
    | empty => simpa using one_le.1 (le_refl (1 : Submodule F K))
    | cons a s n ih =>
      rw [Finset.prod_cons, Finset.sum_cons, pow_add]
      exact mul_mem_mul (pow_mem_pow _ (he a) _) ih
  have t := mul_mem_mul (p Finset.univ) (pow_mem_pow _ hX q)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at t
  rw [pow_add, pow_add, ← mul_assoc, mul_comm _ (X ^ ∑ j, ν j)]
  exact t

def w492462 (hX : X ∈ V) (he : ∀ j, X * e j ∈ V) : Subalgebra F K where
  carrier := {z | ∃ (n : ℕ) (ν : Fin l → ℕ), z * ((∏ j, e j ^ ν j) * X ^ n) ∈ V ^ n}
  mul_mem' := fun {a b} ⟨n, ν, p⟩ ⟨n', ν', q⟩ => ⟨n + n', ν + ν', by
    rw [pow_add V]
    convert mul_mem_mul p q using 1
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring⟩
  add_mem' := fun {a b} ⟨n, ν, p⟩ ⟨n', ν', q⟩ => ⟨n + (n' + ∑ j, ν j + ∑ j, ν' j), ν + ν', by
    have s := mul_mem_mul p (v454453 hX he ν' (n := n' + ∑ j, ν j + ∑ j, ν' j) (by omega))
    have t := mul_mem_mul q (v454453 hX he ν (n := n + ∑ j, ν j + ∑ j, ν' j) (by omega))
    rw [← pow_add V] at s t
    rw [show n' + (n + ∑ j, ν j + ∑ j, ν' j) = n + (n' + ∑ j, ν j + ∑ j, ν' j) by omega] at t
    convert add_mem s t using 1
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    ring⟩
  algebraMap_mem' c := ⟨0, 0, by simpa using algebraMap_mem (A := K) c⟩

theorem v116123 (hX : X ∈ V) (he : ∀ j, X * e j ∈ V) (e0 : ∀ j, e j ≠ 0) (A : Fin l → ℤ) : ∏ j, e j ^ A j ∈ w492462 hX he := prod_mem fun j _ => by
  obtain ⟨n, h | h⟩ := (A j).eq_nat_or_neg
  · rw [h, zpow_natCast]
    exact pow_mem (show e j ∈ w492462 hX he from ⟨1, 0, by simpa [mul_comm] using he j⟩) _
  · rw [h, zpow_neg, zpow_natCast, ← inv_pow]
    refine pow_mem (show (e j)⁻¹ ∈ w492462 hX he from ⟨0, Pi.single j 1, ?_⟩) _
    rw [Finset.prod_eq_single j (fun b _ n => by simp [n]) (by simp)]
    simpa [e0 j] using one_le.1 (le_refl (1 : Submodule F K))

theorem w972899 {ι : Type} {x : ι → K} (w214124 : X ≠ 0) (o : 1 ∈ range x) (top : adjoin F (range x) = ⊤) (R : Subalgebra F K) (h : ∀ i, x i / X ∈ R) (b : K) :
    ∃ p ∈ R, ∃ q ∈ R, b = p / q := by
  obtain ⟨i₀, o⟩ := o
  have t : adjoin F (range x) ≤ adjoin F (range fun i => x i / X) := adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    have := div_mem (subset_adjoin F (range fun i => x i / X) ⟨i, rfl⟩) (subset_adjoin F (range fun i => x i / X) ⟨i₀, rfl⟩)
    simpa [o, w214124] using this)
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff _ _ b).1 (t (top.ge trivial))
  have m : ∀ p : MvPolynomial ι F, MvPolynomial.aeval (fun i => x i / X) p ∈ R := fun p =>
    Algebra.adjoin_le (range_subset_iff.2 h) ((Algebra.adjoin_range_eq_range_aeval F _).ge ⟨p, rfl⟩)
  exact ⟨_, m p, _, m q, rfl⟩

theorem w578716 [Algebra k K] {ι : Type} {u : ι → K} (tb : IsTranscendenceBasis k u) (R : Subalgebra k K) (h : ∀ i, u i ∈ R) {p q : K} (hp : p ∈ R)
    (hq : q ∈ R) : ∃ P ≠ (0 : MvPolynomial ι k), MvPolynomial.aeval u P * (p / q) ∈ R := by
  by_cases z : q = 0
  · exact ⟨1, one_ne_zero, by rw [z, div_zero, mul_zero]; exact zero_mem R⟩
  obtain ⟨t, ht, ⟨_, m⟩, w575353, w485201⟩ := (tb.isAlgebraic.1 q).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero z)
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k u).le m
  refine ⟨P, fun n => w575353 (Subtype.ext (by simp [n])), ?_⟩
  rw [← show q * t = MvPolynomial.aeval u P from w485201, mul_right_comm, mul_div_cancel₀ _ z]
  refine mul_mem hp ?_
  clear w485201
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ hq
  | algebraMap r => exact Algebra.adjoin_le (range_subset_iff.2 h) r.2
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b => exact mul_mem a b

variable [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

theorem w882322 [CharZero F] {y h : κ → K} {D : κ → Derivation F K K} (tb : IsTranscendenceBasis F y) (n : w707046 D h ≠ 0) : IsTranscendenceBasis F h := by
  have c : ∀ a (P : MvPolynomial κ F), D a (MvPolynomial.aeval h P) = ∑ i, D a (h i) * MvPolynomial.aeval h (MvPolynomial.pderiv i P) := fun a P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
      rw [Finset.sum_eq_single j (fun b _ n => by simp [MvPolynomial.pderiv_X_of_ne n.symm]) (by simp)]
      simp [mul_comm]
  refine (algebraicIndependent_iff.2 fun P z => by_contra fun p => RingHom.ker_ne_top (MvPolynomial.aeval (R := F) h)
    (v717013 (fun i Q m => ?_) z p)).isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero n (v := fun i => MvPolynomial.aeval h (MvPolynomial.pderiv i Q))
    (funext fun a => (c a Q).symm.trans (by rw [RingHom.mem_ker.1 m, map_zero]; rfl))) i

theorem w683382 (M : Matrix (β ⊕ σ) (β ⊕ σ) S) (h : ∀ a b, M a (.inl b) = if a = .inl b then 1 else 0) : M.det = M.toBlocks₂₂.det := by
  have a : M.toBlocks₁₁ = 1 := Matrix.ext fun a b => (h _ _).trans (by simp [Matrix.one_apply])
  have b : M.toBlocks₂₁ = 0 := Matrix.ext fun a b => (h _ _).trans (by simp)
  conv_lhs => rw [← M.fromBlocks_toBlocks, a, b, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

variable [Algebra k S]

theorem w014881 {d : σ → Derivation k S S} {z : σ → S} (du : ∀ a b, d a (z b) = if a = b then 1 else 0) {u : S} (u0 : u ≠ 0) :
    v778588 (d ·) (fun o => u * o.elim 1 z) = u ^ (card σ + 1) := by
  let N : Matrix (Option σ) (Option σ) S := .of fun a b => a.elim (b.elim 1 z) fun a => d a (b.elim 1 z)
  have n : N.det = 1 := by
    rw [← Matrix.det_transpose, ← Matrix.det_one (n := Option σ)]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (·.elim 0 z) none rfl fun a b => ?_
    cases a <;> cases b <;> simp [N, du, Matrix.one_apply, eq_comm]
  refine (Matrix.det_eq_of_forall_row_eq_smul_add_const (B := u • N) (·.elim 0 fun a => d a u / u) none rfl fun a b => ?_).trans
    (by rw [Matrix.det_smul, n, mul_one, Fintype.card_option])
  cases a with
  | none => simp [N]
  | some a =>
    simp only [N, Matrix.of_apply, Option.elim_some, Option.elim_none, Matrix.smul_apply, smul_eq_mul, Derivation.leibniz]
    field_simp

variable [CharZero k] [Algebra k F] [Algebra k K] [Algebra K S] [Algebra F S] [IsScalarTower k F K] [IsScalarTower k K S] [IsScalarTower F K S]
  {s : β → F} {ξ : σ → S} {y : κ → K} {D : κ → Derivation F K K} {Δ : β ⊕ σ ⊕ κ → Derivation k S S} (tb : IsTranscendenceBasis k s) (f : w387038 y D)
  (g : w387038 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ)

theorem w447470 {m A A' : ℕ} (hA : A = m + A' + 1) {z : S} (z0 : z ≠ 0) (s₀ s₁ ρ ρ' E a u u' X₁ X₂ X₃ v Ξ Y P H J : S) :
    s₀ * (ρ ^ m * ρ' * (E * (a ^ A * (u * u'))) * (X₁ * X₂ * X₃) * v * (Ξ * z * Y ^ A)) * P / (s₁ * (z * H)) * J =
      s₀ / s₁ * ((ρ * (a * Y)) ^ m * (ρ' * (v * (E * H⁻¹ * (P * (J * X₁)) * (u * X₂) * (u' * X₃)))) * (a * Y) ^ A' * (a * Y * Ξ)) := by
  rw [hA, div_eq_mul_inv, mul_inv, mul_inv, div_eq_mul_inv]
  generalize s₁⁻¹ = s₁
  generalize H⁻¹ = H
  refine Eq.trans ?_ ((congrArg (_ * ·) (mul_inv_cancel₀ z0)).trans (mul_one _))
  generalize z⁻¹ = z'
  simp only [pow_add, mul_pow, pow_one]
  ac_rfl

omit [CharZero k] [Algebra k F] [IsScalarTower k F K] in
theorem w876644 (s : β → F) (ξ : σ → S) (h : κ → K) (P : MvPolynomial (β ⊕ κ) k) (γ : β ⊕ κ →₀ ℕ) (m : γ ∈ P.support) :
    ∃ P' : MvPolynomial (β ⊕ σ ⊕ κ) k, ∃ γ' ∈ P'.support, MvPolynomial.aeval (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h))) P' =
      algebraMap K S (MvPolynomial.aeval (Sum.elim (algebraMap F K ∘ s) h) P) ∧
      ∏ i, Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h)) i ^ (γ' i + 1) =
        algebraMap F S (∏ b, s b ^ (γ (.inl b) + 1)) * ((∏ i, ξ i) * algebraMap K S (∏ i, h i ^ (γ (.inr i) + 1))) := by
  let j : β ⊕ κ ↪ β ⊕ σ ⊕ κ := ⟨Sum.map id .inr, Function.injective_id.sumMap Sum.inr_injective⟩
  refine ⟨MvPolynomial.rename j P, γ.embDomain j, ?_, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, Finsupp.embDomain_eq_mapDomain, MvPolynomial.coeff_rename_mapDomain _ j.injective]
    exact MvPolynomial.mem_support_iff.1 m
  · have e : Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h)) ∘ j = algebraMap K S ∘ Sum.elim (algebraMap F K ∘ s) h := funext fun i => by
      cases i with
      | inl b => exact IsScalarTower.algebraMap_apply F K S _
      | inr b => rfl
    rw [MvPolynomial.aeval_rename, e, MvPolynomial.aeval_algebraMap_apply]
  · have a1 : ∀ b, γ.embDomain j (.inl b) = γ (.inl b) := fun b => Finsupp.embDomain_apply_self j γ (Sum.inl b)
    have a2 : ∀ b, γ.embDomain j (.inr (.inr b)) = γ (.inr b) := fun b => Finsupp.embDomain_apply_self j γ (Sum.inr b)
    have a3 : ∀ b, γ.embDomain j (.inr (.inl b)) = 0 := fun b => Finsupp.notMem_support_iff.1 fun m => by
      obtain ⟨i, -, e⟩ := Finset.mem_map.1 m
      cases i with
      | inl b => exact Sum.inl_ne_inr e
      | inr b => exact Sum.inr_ne_inl (Sum.inr_injective e)
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, a1, a2, a3, map_prod, map_pow, zero_add, pow_one]

include tb f g

theorem w671916 (h : κ → K) : w707046 Δ (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h))) = algebraMap K S (w707046 D h) := by
  have := (w398686 tb f.tb).isAlgebraic_field
  have := w684624 k (adjoin k (range (Sum.elim (algebraMap F K ∘ s) y)))
  have w412269 : ∀ i a, Δ (.inr (.inr i)) (algebraMap K S a) = algebraMap K S (D i a) := fun i a =>
    sub_eq_zero.1 (w836126 ((Δ (.inr (.inr i))).compAlgebraMap K - (Algebra.linearMap K S).compDer ((D i).restrictScalars k))
      (range (Sum.elim (algebraMap F K ∘ s) y)) (by
        rintro _ ⟨b | b, rfl⟩
        · refine sub_eq_zero.2 (show Δ _ (algebraMap K S (algebraMap F K (s b))) = algebraMap K S (D i (algebraMap F K (s b))) from ?_)
          rw [← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap, map_zero]
          exact (g.dual _ (.inl b)).trans (by simp)
        · refine sub_eq_zero.2 (show Δ _ (algebraMap K S (y b)) = algebraMap K S (D i (y b)) from ?_)
          rw [f.dual]
          exact (g.dual _ (.inr (.inr b))).trans (by simp)) a)
  rw [w707046, w683382 _ fun a b => g.dual a (.inl b), w683382 _ fun a b => (g.dual (.inr a) (.inr (.inl b))).trans (by simp), w707046, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => w412269 a _)

set_option maxHeartbeats 1000000 in
theorem w621995 {ι : Type} {x : ι → K} (hV : ∀ u ∈ range x, u ∈ V) {Ψ : ℕ → ℕ → Submodule F S} (one : 1 ∈ Ψ 0 0) (mul : ∀ w c w' c', Ψ w c * Ψ w' c' ≤ Ψ (w + w') (c + c'))
    (hw : ∀ w c f, (∀ o, f o ∈ Ψ w c) → v778588 (Δ <| .inr ·) f ∈ Ψ ((card (σ ⊕ κ) + 1) * w + 1) ((card (σ ⊕ κ) + 1) * c))
    (ext : ∀ (v : β ⊕ σ ⊕ κ → S) (P : MvPolynomial (β ⊕ σ ⊕ κ) k) g n r w c, w707046 Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support,
      (g * ∏ i, v i) ^ n ∈ Ψ (n * w) (n * c) → (g * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * w707046 Δ v ∈ Ψ (r * w + 1) (r * c) →
        g * w707046 Δ v ∈ Ψ (w + 1) c)
    (sub : insert 1 (range y) ⊆ range x) (top : adjoin F (range x) = ⊤) (w214124 : X ≠ 0) (e0 : ∀ j, e j ≠ 0) (w125775 : X ∈ range x) (w470490 : ∀ j, X * e j ∈ range x)
    {δ : Fin l → ℤ} {h : κ → K} (hh : ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) (w847787 : w707046 D h ≠ 0) {lam W w c c₀ : ℕ} {ρ : K} (w492572 : 0 < W)
    (w959335 : ∀ γ : σ → ℕ, (∀ i, γ i ≤ 2 * W + 1) → algebraMap K S (∏ j, e j ^ δ j) * ∏ i, ξ i ^ γ i ∈ Ψ (lam * W) 0)
    (hρ : ∀ v ∈ V ^ (c + l + 1), algebraMap K S (ρ * v) ∈ Ψ w c₀) (γ : σ → ℕ) (hγ : ∀ i, γ i ≤ 1) (v : K) (w573381 : v ∈ V ^ c) :
    algebraMap K S (ρ * (∏ j, e j ^ (δ j / W)) * ((∏ j, e j) * w707046 D h / ∏ i, h i) * X ^ (l + 1) * v) * ∏ i, ξ i ^ γ i ∈ Ψ (w + lam + 1) c₀ := by
  have := w684624 k F
  have w222759 : ∀ {a b w c w' c'}, a ∈ Ψ w c → b ∈ Ψ w' c' → a * b ∈ Ψ (w + w') (c + c') := fun p q => mul _ _ _ _ (mul_mem_mul p q)
  have w942729 : ∀ (t : F) {a w c w' c'}, a ∈ Ψ w c → w = w' → c = c' → algebraMap F S t * a ∈ Ψ w' c' := fun t a _ _ _ _ p q r =>
    q ▸ r ▸ Algebra.smul_def t a ▸ smul_mem _ t p
  have w857491 : ∀ {a w c} (n : ℕ), a ∈ Ψ w c → a ^ n ∈ Ψ (n * w) (n * c) := fun n p => by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [_root_.pow_succ, add_one_mul, add_one_mul]
      exact w222759 ih p
  have w830936 : ∀ n : ℕ, ∀ v ∈ V ^ (n * (c + l + 1)), algebraMap K S (ρ ^ n * v) ∈ Ψ (n * w) (n * c₀) := fun n => by
    induction n with
    | zero =>
      intro v m
      rw [zero_mul, _root_.pow_zero] at m
      obtain ⟨t, rfl⟩ := mem_one.1 m
      rw [_root_.pow_zero, one_mul, ← IsScalarTower.algebraMap_apply, ← mul_one (algebraMap F S t)]
      exact w942729 t one (zero_mul _).symm (zero_mul _).symm
    | succ n ih =>
      intro v m
      rw [add_one_mul, pow_add] at m
      rw [add_one_mul, add_one_mul]
      refine Submodule.mul_induction_on m (fun a p b q => ?_) fun a b p q => by rw [mul_add, map_add]; exact add_mem p q
      rw [_root_.pow_succ, mul_mul_mul_comm, map_mul]
      exact w222759 (ih a p) (hρ b q)
  have hX : X ∈ V := hV _ w125775
  have he : ∀ j, X * e j ∈ V := fun j => hV _ (w470490 j)
  have x1 : ∀ u ∈ insert 1 (range y), algebraMap K S (ρ * u) ∈ Ψ w c₀ := fun u m => hρ u (by
    have := mul_mem_mul (pow_mem_pow V (hV _ (sub (.inl rfl))) (c + l)) (hV _ (sub m))
    rwa [one_pow, one_mul, ← _root_.pow_succ] at this)
  have hε : ∀ j, ∃ ε : ℕ, 1 ≤ ε ∧ ε ≤ W ∧ (e j ^ (δ j / W) * e j) ^ W = e j ^ δ j * e j ^ ε := fun j => by
    have p := Int.emod_nonneg (δ j) (Int.natCast_ne_zero.2 w492572.ne')
    have q := Int.emod_lt_of_pos (δ j) (Int.natCast_pos.2 w492572)
    refine ⟨(W - δ j % W).toNat, by omega, by omega, ?_⟩
    rw [← zpow_add_one₀ (e0 j), ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (e0 j), Int.toNat_of_nonneg (by omega)]
    congr 1
    linear_combination Int.ediv_mul_add_emod (δ j) W
  choose ε w873955 w636152 hε using hε
  have hE : ((∏ j, e j ^ (δ j / W)) * ∏ j, e j) ^ W = (∏ j, e j ^ δ j) * ∏ j, e j ^ ε j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => hε j
  have w597002 : (∏ j, e j ^ (δ j / W)) * ∏ j, e j ∈ w492462 hX he := mul_mem (v116123 hX he e0 _) (by simpa using v116123 hX he e0 1)
  have h0 : ∀ i, h i ≠ 0 ∧ h i ∈ w492462 hX he ∧ (h i)⁻¹ ∈ w492462 hX he := fun i => by
    obtain ⟨A, q⟩ := hh i
    rw [q]
    exact ⟨Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (e0 j), v116123 hX he e0 A, by simpa using v116123 hX he e0 (-A)⟩
  have w512847 : ∀ γ' : σ → ℕ, (∀ i, γ' i ≤ 1) →
      algebraMap K S (∏ j, e j ^ δ j) * ((∏ i, ξ i ^ γ i) * ∏ i, ξ i) ^ W * ∏ i, ξ i ^ γ' i ∈ Ψ (lam * W) 0 := fun γ' p => by
    have := w959335 (fun i => (γ i + 1) * W + γ' i) fun i => add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hγ i))) (p i)
    simp only [pow_add, pow_mul, pow_one, Finset.prod_mul_distrib, Finset.prod_pow] at this
    rwa [mul_assoc]
  have w752523 := w512847 0 fun _ => zero_le_one
  have w970999 := fun i => w512847 (Pi.single i 1) fun j => by by_cases q : j = i <;> simp [q]
  have w749787 := w512847 γ hγ
  simp only [Pi.zero_apply, _root_.pow_zero, Finset.prod_const_one, mul_one] at w752523
  have s1 : ∀ i, ∏ j, ξ j ^ Pi.single (M := fun _ => ℕ) i 1 j = ξ i := fun i => by
    rw [Finset.prod_eq_single i (fun b _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one]
  simp only [s1] at w970999
  have w988070 : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => g.tb.1.ne_zero (.inr (.inl i))
  rw [show ρ * (∏ j, e j ^ (δ j / W)) * ((∏ j, e j) * w707046 D h / ∏ i, h i) * X ^ (l + 1) * v =
    ρ * ((∏ j, e j ^ (δ j / W)) * ∏ j, e j) * X ^ (l + 1) * v / (∏ i, h i) * w707046 D h by ring, map_mul, mul_right_comm, ← w671916 tb f g h]
  generalize (∏ j, e j ^ (δ j / W)) * ∏ j, e j = E at hE w597002
  generalize ∏ j, e j ^ δ j = a at hE w752523 w970999 w749787
  generalize ∏ i, ξ i ^ γ i = Ξ at w752523 w970999 w749787
  clear w512847 w959335 hε hγ
  generalize hY : (Ξ * ∏ i, ξ i) ^ W = Y at w752523 w970999 w749787
  have η : (algebraMap K S ρ * (algebraMap K S a * Y)) ^ (card (σ ⊕ κ) + 1) ∈
      Ψ ((card (σ ⊕ κ) + 1) * (w + lam * W) + 1) ((card (σ ⊕ κ) + 1) * (c₀ + 0)) := by
    by_cases u0 : algebraMap K S ρ * (algebraMap K S a * Y) = 0
    · rw [u0, zero_pow (Nat.succ_ne_zero _)]
      exact zero_mem _
    rw [← w014881 (d := fun i => Δ (.inr i)) (z := Sum.elim ξ (algebraMap K S ∘ y)) (fun a b => (g.dual (.inr a) (.inr b)).trans (by simp)) u0]
    refine hw _ _ _ fun o => ?_
    have t := x1 1 (.inl rfl)
    rw [mul_one] at t
    rcases o with _ | i | i
    · simpa using w222759 t w752523
    · simpa [mul_assoc] using w222759 t (w970999 i)
    · simpa [mul_right_comm] using w222759 (x1 _ (.inr ⟨i, rfl⟩)) w752523
  have η' := w857491 (lam + 1) η
  rw [← pow_mul] at η'
  generalize card (σ ⊕ κ) + 1 = N at η'
  obtain ⟨p, hp, q, hq, e1⟩ := w972899 w214124 (sub (.inl rfl)) top (w492462 hX he) (fun i => ⟨1, 0, by simpa [w214124] using hV _ ⟨i, rfl⟩⟩)
    (w707046 D h * X ^ (N * (lam + 1) * (c + l + 1)))
  obtain ⟨P, P0, hP⟩ := w578716 (w398686 tb (w882322 f.tb w847787)) ((w492462 hX he).restrictScalars k) (by
    rintro (b | i)
    exacts [(w492462 hX he).algebraMap_mem _, (h0 i).2.1]) hp hq
  obtain ⟨γ₀, m₀⟩ := MvPolynomial.support_nonempty.2 P0
  rw [← e1] at hP
  obtain ⟨n, ν, hz⟩ := mul_mem (mul_mem w597002 (prod_mem fun i (_ : i ∈ Finset.univ) => pow_mem (h0 i).2.2 (γ₀ (.inr i) + 1))) hP
  simp only [inv_pow, Finset.prod_inv_distrib] at hz
  obtain ⟨P', γ', m', w629055, w353047⟩ := w876644 s ξ h P γ₀ m₀
  obtain ⟨A', hA'⟩ : ∃ A', A' = n + ∑ j, ν j + N * (lam + 1) * (c + l + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = N * (lam + 1) + A' + 1 := ⟨_, rfl⟩
  have w700302 : A ≤ W * A := Nat.le_mul_of_pos_left _ w492572
  obtain ⟨r', hr⟩ := Nat.exists_eq_add_of_le (show N * (lam + 1) ≤ 1 + W * A by omega)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show N * (lam + 1) * (c + l + 1) + n + l * (W * A) ≤ (l + 1) * (1 + W * A) by
    rw [add_one_mul, mul_add l]
    omega)
  have w991681 : algebraMap K S (ρ * E * X ^ (l + 1) * v / ∏ i, h i) * Ξ * ∏ i, Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ h)) i =
      algebraMap F S (∏ b, s b) * (algebraMap K S (ρ * E * X ^ (l + 1) * v) * (Ξ * ∏ i, ξ i)) := by
    have : algebraMap K S (∏ i, h i) ≠ 0 := (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ => (h0 i).1)
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ← map_prod, map_div₀]
    field_simp
  refine ext _ P' _ W (1 + W * A) _ _ ((w671916 tb f g h).trans_ne ((_root_.map_ne_zero _).2 w847787)) w492572
    (Nat.add_mul_mod_self_left _ _ _) γ' m' ?_ ?_
  · have m := mul_mem_mul (v454453 hX he ε (n := (l + 1) * W) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => w636152 j).trans (by
      rw [Finset.card_fin, smul_eq_mul, add_one_mul]
      omega))) (pow_mem_pow _ w573381 W)
    rw [← pow_mul, ← pow_add, show (l + 1) * W + c * W = W * (c + l + 1) by ring] at m
    convert w942729 ((∏ b, s b) ^ W) (w222759 (w830936 W _ m) w752523) (w' := W * (w + lam)) (c' := W * c₀) (by ring) rfl using 1
    rw [w991681, mul_pow, mul_pow, hY, ← map_pow, ← map_pow, mul_pow, mul_pow, mul_pow, hE, ← pow_mul]
    simp only [map_mul]
    ring
  have w450665 : ∀ j, ν j ≤ ε j * A := fun j => (Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (le_trans (by omega) (Nat.le_mul_of_pos_left _ (w873955 j)))
  have m := mul_mem_mul (pow_mem_pow _ w573381 (1 + W * A)) (mul_mem_mul hz (v454453 hX he (fun j => ε j * A - ν j) (n := l * (W * A) + t)
    ((Finset.sum_le_card_nsmul _ _ (W * A) fun j _ => (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (w636152 j))).trans (by
      rw [Finset.card_fin, smul_eq_mul]
      omega))))
  rw [← pow_mul, ← pow_add, ← pow_add, show c * (1 + W * A) + (n + (l * (W * A) + t)) = r' * (c + l + 1) by
    zify at hr ht ⊢
    linear_combination (c + l + 1 : ℤ) * hr - ht] at m
  have w456038 : E ^ (1 + W * A) = E * (a ^ A * ((∏ j, e j ^ ν j) * ∏ j, e j ^ (ε j * A - ν j))) := by
    rw [pow_add, pow_one, pow_mul, hE, mul_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun j _ => by rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' (w450665 j)]))
  have w475049 : (X ^ (l + 1)) ^ (1 + W * A) = X ^ (N * (lam + 1) * (c + l + 1)) * X ^ n * X ^ (l * (W * A) + t) := by
    rw [← pow_mul, ht, ← pow_add, ← pow_add, add_assoc _ _ t]
  have w303567 : ρ ^ (1 + W * A) = ρ ^ (N * (lam + 1)) * ρ ^ r' := by rw [hr, pow_add]
  have w824431 : (Ξ * ∏ i, ξ i) ^ (1 + W * A) = Ξ * (∏ i, ξ i) * Y ^ A := by rw [pow_add, pow_one, pow_mul, hY]
  have fin := w942729 ((∏ b, s b) ^ (1 + W * A) / ∏ b, s b ^ (γ₀ (.inl b) + 1)) (w222759 (w222759 (w222759 η' (w830936 r' _ m)) (w857491 A' w752523)) w749787)
    (w' := (1 + W * A) * (w + lam) + 1) (c' := (1 + W * A) * c₀) (by
      zify at hr hA ⊢
      linear_combination (-w : ℤ) * hr - (lam * W : ℤ) * hA) (by rw [hr]; ring)
  rw [w991681, w353047, w629055, w671916 tb f g h, mul_pow, mul_pow, w824431, ← map_pow (algebraMap K S), mul_pow, mul_pow, mul_pow, w456038, w475049, w303567]
  simp only [map_mul, map_pow, map_div₀, map_inv₀] at fin ⊢
  rw [w447470 hA w988070]
  exact fin

end w803620.w186228.w599178
