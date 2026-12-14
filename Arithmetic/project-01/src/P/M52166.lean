import P.M19154

set_option autoImplicit false
noncomputable section
namespace w803620.w897272
open IntermediateField GT w955610 w740347.w196953.J Submodule Set
open scoped Pointwise

section res
variable {k L S Ω E ι : Type} [Field k] [Field L] [Field S] [Field Ω] [Field E] {O : ValuationSubring L} (φ : O →+* S)
def w779923 : Subring (L × S) := (O.subtype.prod φ).range
variable {φ} {a : L} {b : S}
theorem w357954 : (a, b) ∈ w779923 φ ↔ ∃ h, φ ⟨a, h⟩ = b :=
  ⟨fun ⟨x, e⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact ⟨x.2, rfl⟩, fun ⟨h, e⟩ => ⟨⟨a, h⟩, Prod.ext rfl e⟩⟩
theorem w614029 [IsLocalHom φ] (h : (a, b) ∈ w779923 φ) (n : b ≠ 0) : O.valuation a = 1 := by
  obtain ⟨m, rfl⟩ := w357954.1 h
  exact (O.valuation_eq_one_iff ⟨a, m⟩).1 ((isUnit_map_iff φ _).1 n.isUnit)
theorem w570629 [IsLocalHom φ] (h : (a, b) ∈ w779923 φ) (n : b ≠ 0) : (a⁻¹, b⁻¹) ∈ w779923 φ := by
  have v := w614029 h n
  obtain ⟨h, rfl⟩ := w357954.1 h
  have a0 : a ≠ 0 := fun e => by simp [e] at v
  have m : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
  refine w357954.2 ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← map_mul, ← map_one φ]
  exact congrArg φ (Subtype.ext (inv_mul_cancel₀ a0))
theorem w804298 (h : ((0 : L), b) ∈ w779923 φ) : b = 0 := by
  obtain ⟨h, rfl⟩ := w357954.1 h
  exact map_zero φ

theorem v957874 [Algebra Ω L] [Algebra E S] [Fintype ι] (hK : ∀ c b, (algebraMap Ω L c, b) ∈ w779923 φ → b ∈ range (algebraMap E S)) {g : ι → L} {g' : ι → S}
    (h : ∀ α, (g α, g' α) ∈ w779923 φ) (li : LinearIndependent E g') : LinearIndependent Ω g := by
  refine Fintype.linearIndependent_iff.2 fun c e α => by_contra fun n => ?_
  have : Nonempty ι := ⟨α⟩
  obtain ⟨β, m⟩ := Finite.exists_max fun β => O.valuation (algebraMap Ω L (c β))
  have w277002 : c β ≠ 0 := fun z => n (by simpa [z] using m α)
  have o : ∀ α, algebraMap Ω L (c α / c β) ∈ O := fun α => (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_div₀]; exact div_le_one_of_le₀ (m α) zero_le)
  choose c' q using fun α => hK _ _ (w357954.2 ⟨o α, rfl⟩)
  have s := sum_mem fun α (_ : α ∈ Finset.univ) => mul_mem (w357954.2 ⟨o α, (q α).symm⟩) (h α)
  have e' : ∑ α, algebraMap Ω L (c α / c β) * g α = 0 := by
    have := congrArg ((c β)⁻¹ • ·) e
    simpa only [Finset.smul_sum, smul_smul, smul_zero, ← Algebra.smul_def, div_eq_inv_mul] using this
  have z : ∑ α, c' α • g' α = 0 := w804298 (φ := φ) (by
    convert s using 1
    ext
    · simpa [Prod.fst_sum] using e'.symm
    · simp [Prod.snd_sum, Algebra.smul_def])
  have := q β
  rw [Fintype.linearIndependent_iff.1 li c' z β, map_zero] at this
  refine zero_ne_one (this.trans ?_)
  rw [← map_one φ]
  exact congrArg φ (Subtype.ext (by simp [w277002]))

variable [Algebra k L] [Algebra k S] [IsLocalHom φ] (hc : ∀ c, (algebraMap k L c, algebraMap k S c) ∈ w779923 φ)
include hc
theorem v777704 {r : ι → L} {r' : ι → S} (h : ∀ i, (r i, r' i) ∈ w779923 φ) (a : AlgebraicIndependent k r') {π : L} (p0 : π ≠ 0) (p : O.valuation π < 1) :
    AlgebraicIndependent k fun o : Option ι => o.elim π r := by
  have g : ∀ P : MvPolynomial ι k, (P.aeval r, P.aeval r') ∈ w779923 φ := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simpa using hc c
    | add _ _ p q => simpa using add_mem p q
    | mul_X _ i p => simpa using mul_mem p (h i)
  have u : ∀ P : MvPolynomial ι k, P ≠ 0 → O.valuation (P.aeval r) = 1 := fun P n => w614029 (g P) fun e => n (algebraicIndependent_iff.1 a P e)
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun P e => by_contra fun n => by simpa [e] using u P n, fun al => ?_⟩
  obtain ⟨t, m, ⟨c, w871141⟩, c0, e⟩ := al.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero p0)
  have o : t ∈ O := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem x q => exact q ▸ (O.valuation_le_one_iff _).1 p.le
    | algebraMap c =>
      obtain ⟨P, e⟩ := (Algebra.adjoin_range_eq_range_aeval k r).le c.2
      exact show c.1 ∈ O from (show P.aeval r = c.1 from e) ▸ (w357954.1 (g P)).1
    | add _ _ _ _ p q => exact add_mem p q
    | mul _ _ _ _ p q => exact mul_mem p q
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k r).le w871141
  have := u P fun z => c0 (Subtype.ext (by simp [z]))
  rw [← show π * t = P.aeval r from e, map_mul] at this
  exact (mul_lt_one_of_lt_of_le p ((O.valuation_le_one_iff _).2 o)).ne this
variable [Algebra k Ω] [Algebra Ω L] [IsScalarTower k Ω L]
theorem w397363 {r : ι → Ω} {s : ι → S} (h : ∀ j, (algebraMap Ω L (r j), s j) ∈ w779923 φ) (e : adjoin k (range s)) : ∃ c, (algebraMap Ω L c, algebraMap _ S e) ∈ w779923 φ := by
  obtain ⟨e, m⟩ := e
  change ∃ c, (algebraMap Ω L c, e) ∈ w779923 φ
  induction m using adjoin_induction with
  | mem x q => obtain ⟨j, rfl⟩ := q; exact ⟨_, h j⟩
  | algebraMap c => exact ⟨algebraMap k Ω c, IsScalarTower.algebraMap_apply k Ω L c ▸ hc c⟩
  | add _ _ _ _ p q => obtain ⟨⟨c, p⟩, d, q⟩ := And.intro p q; exact ⟨c + d, by simpa using add_mem p q⟩
  | mul _ _ _ _ p q => obtain ⟨⟨c, p⟩, d, q⟩ := And.intro p q; exact ⟨c * d, by simpa using mul_mem p q⟩
  | inv x _ p =>
    obtain ⟨c, p⟩ := p
    obtain rfl | n := eq_or_ne x 0
    · exact ⟨c, by simpa using p⟩
    · exact ⟨c⁻¹, by simpa using w570629 p n⟩
theorem v784864 [Fintype ι] [DecidableEq ι] {t : ι → Ω} (tb : IsTranscendenceBasis k t) {i : ι} (p : O.valuation (algebraMap Ω L (t i)) < 1) {s : {j // j ≠ i} → S}
    (h : ∀ j, (algebraMap Ω L (t j.1), s j) ∈ w779923 φ) (a : AlgebraicIndependent k s) {c : Ω} (m : (algebraMap Ω L c, b) ∈ w779923 φ) : IsAlgebraic (adjoin k (range s)) b := by
  refine isAlgebraic_adjoin_iff.2 (by_contra fun n => ?_)
  have q := v777704 hc (r := fun o => algebraMap Ω L (o.elim c fun j => t j.1)) (fun o => by cases o; exacts [m, h _]) (AlgebraicIndependent.option_iff.2 ⟨a, n⟩)
    ((map_ne_zero _).2 (tb.1.ne_zero i)) p
  have q' : AlgebraicIndependent k fun o : Option (Option {j // j ≠ i}) => o.elim (t i) fun o => o.elim c fun j => t j.1 :=
    .of_comp (IsScalarTower.toAlgHom k Ω L) (by convert q using 1; ext o; cases o <;> rfl)
  have := q'.cardinalMk_le_trdeg.trans tb.cardinalMk_eq_trdeg.ge
  have p := Fintype.card_pos_iff.2 ⟨i⟩
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le] at this
  simp at this
  omega
end res

theorem w580646 {k Ω L σ τ κ : Type} [Field k] [Field Ω] [Field L] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] [Fintype σ] [Fintype τ] [Fintype κ] {z : σ → L}
    (b : IsTranscendenceBasis k z) {t : τ → Ω} (a : Algebra.IsAlgebraic (adjoin k (range t)) Ω) {y : κ → L} (m : range z ⊆ Algebra.adjoin Ω (range y))
    (c : Fintype.card κ + Fintype.card τ ≤ Fintype.card σ) : IsTranscendenceBasis Ω y := by
  have : Algebra.IsAlgebraic (Algebra.adjoin Ω (range y)) L := ⟨fun x => (b.isAlgebraic.1 x).tower_top_of_subalgebra_le
    (B := (Algebra.adjoin Ω (range y)).restrictScalars k) (Algebra.adjoin_le m)⟩
  have := isAlgebraic_adjoin_iff_top.1 a
  refine Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω y ((Cardinal.add_nat_le_add_nat_iff (Fintype.card τ)).1 ?_)
  calc _ ≤ Cardinal.mk σ := by rw [Cardinal.mk_fintype, Cardinal.mk_fintype]; exact_mod_cast c
    _ = Algebra.trdeg Ω L + Algebra.trdeg k Ω := by rw [b.cardinalMk_eq_trdeg, add_comm, trdeg_add_eq]
    _ ≤ _ := by
      gcongr
      exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (range t)).trans (Cardinal.mk_range_le.trans (Cardinal.mk_fintype τ).le)
theorem gen {k S ι : Type} [Field k] [Field S] [Algebra k S] (s : ι → S) : ∃ t : ι → adjoin k (range s), Algebra.IsAlgebraic (adjoin k (range t)) (adjoin k (range s)) := by
  let t : ι → adjoin k (range s) := fun j => ⟨s j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have : adjoin k (range t) = ⊤ := lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  exact ⟨t, ⟨fun x => isAlgebraic_algebraMap (⟨x, this.ge trivial⟩ : adjoin k (range t))⟩⟩

section w719260
variable {E S : Type} [Field E] [Field S] [Algebra E S] {V W T : Submodule E S} {F : ℕ → Submodule E S} {q : ℕ}
theorem w072863 (st : ∀ w c P, P * V ^ (c + q) ≤ F w → P * W * V ^ c ≤ F (w + 1)) {e N : ℕ} (ce : T * V ^ (N + e * q + 1) ≤ W ^ e * V ^ N) (h : V ^ (N + e * q) ≤ F 0) (j : ℕ) :
    T ^ j * V ^ (N + j + e * q) ≤ F (j * e) := by
  have t : ∀ r w c P, P * V ^ (c + r * q) ≤ F w → P * W ^ r * V ^ c ≤ F (w + r) := fun r => by
    induction r with
    | zero => intro w c P h; simpa using h
    | succ r i =>
      intro w c P h
      have := st _ _ _ (i w (c + q) P (by convert h using 3; ring))
      rwa [mul_assoc P, ← pow_succ] at this
  induction j with
  | zero => simpa using h
  | succ j i => calc
    _ = T ^ j * V ^ j * (T * V ^ (N + e * q + 1)) := by ring
    _ ≤ T ^ j * V ^ j * (W ^ e * V ^ N) := by gcongr
    _ = T ^ j * W ^ e * V ^ (N + j) := by ring
    _ ≤ _ := by rw [Nat.succ_mul]; exact t _ _ _ _ i
theorem mono {κ : Type} [Fintype κ] {y : κ → S} (a : AlgebraicIndependent E y) (n : ℕ) {θ : S} (h : θ ≠ 0) : LinearIndependent E fun α : κ → Fin n => θ * ∏ i, y i ^ (α i : ℕ) := by
  have := ((((MvPolynomial.basisMonomials κ E).linearIndependent.map' (MvPolynomial.aeval y).toLinearMap (LinearMap.ker_eq_bot.2 a)).comp
    (fun α : κ → Fin n => Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) fun α β e => funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i))).map'
    (LinearMap.mulLeft E θ) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ h))
  convert this using 2 with α
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
theorem w583846 {κ : Type} [Fintype κ] {y : κ → S} (m : ∀ i, y i ∈ V) (o : 1 ∈ V) {J n : ℕ} (α : κ → Fin (J + 1)) (h : Fintype.card κ * J ≤ n) : ∏ i, y i ^ (α i : ℕ) ∈ V ^ n := by
  have o := one_le.2 o
  have : ∀ s : Finset κ, ∏ i ∈ s, y i ^ (α i : ℕ) ∈ V ^ (s.card * J) := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ p =>
      rw [Finset.prod_cons, Finset.card_cons, Nat.succ_mul, pow_add, mul_comm (y i ^ _)]
      exact Submodule.mul_mem_mul p (pow_le_pow_right' o (Nat.lt_succ_iff.1 (α i).2) (pow_mem_pow _ (m i) _))
  exact pow_le_pow_right' o h (this _)
end w719260

section count
variable {Ω L κ ι : Type} [Field Ω] [Field L] [Algebra Ω L] [Fintype κ] [DecidableEq κ]
theorem v857391 (y : κ → L) (i : κ) {n B : ℕ} (μ : Fin n → L) {δ : L} (d : δ ≠ 0) {g : ι → L} (h : ∀ α, δ * g α ∈ span Ω (insert 1 (range y)) ^ B * v657442 Ω μ) :
    Module.finrank Ω⟮y i⟯ (span Ω⟮y i⟯ (range g)) ≤ n * (B + 1) ^ (Fintype.card κ - 1) := by
  let v : Fin n × ({j // j ≠ i} → Fin (B + 1)) → L := fun p => δ⁻¹ * ((∏ j, y j.1 ^ (p.2 j : ℕ)) * μ p.1)
  have f : Module.Finite Ω⟮y i⟯ (span Ω⟮y i⟯ (range v)) := .span_of_finite _ (finite_range v)
  have l : span Ω (insert 1 (range y)) ^ B * v657442 Ω μ ≤ ((span Ω⟮y i⟯ (range v)).restrictScalars Ω).comap (LinearMap.mulLeft Ω δ⁻¹) := by
    refine mul_le.2 fun a p b q => ?_
    obtain ⟨Q, dg, rfl⟩ := pp.1 p
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun Ω).1 q
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul_sum]
    refine sum_mem fun β m => sum_mem fun l _ => ?_
    rw [← Algebra.smul_def, smul_mul_smul_comm]
    refine smul_mem _ _ ?_
    have := smul_mem (span Ω⟮y i⟯ (range v)) (AdjoinSimple.gen Ω (y i) ^ β i) (subset_span ⟨(l, fun j => ⟨β j.1, Nat.lt_succ_iff.2
      ((MvPolynomial.monomial_le_degreeOf _ m).trans ((MvPolynomial.degreeOf_le_totalDegree _ _).trans dg))⟩), rfl⟩)
    rw [mem_comap, restrictScalars_mem]
    convert this using 1
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Algebra.smul_def, map_pow, AdjoinSimple.algebraMap_gen]
    simp only [v, LinearMap.mulLeft_apply]
    ring
  refine (Submodule.finrank_mono (span_le.2 ?_)).trans ((finrank_range_le_card (R := Ω⟮y i⟯) v).trans (by simp))
  rintro _ ⟨α, rfl⟩
  simpa [d] using l (h α)
theorem w653966 [Fintype ι] [Nonempty ι] {D : κ → Derivation Ω L L} {O : ValuationSubring L} {m : ℕ} {γ : O.ValueGroup} {g : ι → L} (h : ∀ α, w588642 D O m (g α) γ) {f : L}
    (l : O.valuation f ≤ w874281 O g) : w588642 D O m f γ := by
  obtain ⟨α, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun α => O.valuation (g α)
  exact (h α).imp fun _ p => ⟨p.1, (l.trans_eq e).trans p.2⟩
theorem v761359 (w499190 : w681056) (w641148 : w710439) (w236196 : w838171) (fin : w383877) [CharZero Ω] [Fintype ι] {y : κ → L} {D : κ → Derivation Ω L L} (f : w387038 y D) (x : ι → L) (a C : ℕ)
    (H : ∀ J, ∃ m, 0 < m ∧ m ≤ C * (J + 1) ∧ ∃ g : (κ → Fin (J + 1)) → L, LinearIndependent Ω g ∧ ∀ α, w161820 D m (fun O => ht x O ^ a) (g α)) : w909576 Ω L := by
  obtain ⟨δ, d, c, n, μ, hf⟩ := fin Ω L f.fg κ y D f ι x
  obtain ⟨u, u0, l, hl⟩ := w499190 Ω L κ ι y x fun _ => f.tb.isAlgebraic_field.1 _
  set q := Fintype.card κ
  set l' := l * (a * (q + 1)) + 1 with el
  set J := l' * (n * (c * (C + a + 1) + 1) ^ (q - 1)) with w683407
  obtain ⟨m, m0, w922812, g, li, hg⟩ := H J
  have k : ∀ o : Option κ, ∃ e ≠ 0, w161820 D m (fun O => ht x O ^ a) e ∧ w161820 D m (fun O => ht x O ^ a) (o.elim 1 y ^ l' * e) := by
    rintro (_ | i)
    · exact ⟨g 0, li.ne_zero _, hg _, by simpa using hg 0⟩
    obtain ⟨W, w, p, r⟩ := w236196 Ω L _ g (y i) l' (f.tb.1.transcendental i)
    have : W ≠ ⊥ := by
      rintro rfl
      have b := v857391 y i μ (pow_ne_zero (m + a + 1) d) fun α => hf m a _ (hg α)
      rw [finrank_span_eq_card li, finrank_bot, zero_add] at r
      have q0 : q - 1 + 1 = q := Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)
      have b' : c * (m + a + 1) + 1 ≤ (c * (C + a + 1) + 1) * (J + 1) := by
        have := Nat.mul_le_mul_left c w922812
        nlinarith [Nat.zero_le (c * a * J), Nat.zero_le (c * J)]
      have : (J + 1) ^ q ≤ J * (J + 1) ^ (q - 1) := calc
        _ ≤ _ := by simpa using r
        _ ≤ l' * (n * ((c * (C + a + 1) + 1) * (J + 1)) ^ (q - 1)) := Nat.mul_le_mul_left _ (b.trans (by gcongr))
        _ = _ := by rw [mul_pow, ← mul_assoc n, ← mul_assoc]
      rw [← q0, pow_succ', q0] at this
      exact absurd (Nat.le_of_mul_le_mul_right this (by positivity)) (by omega)
    obtain ⟨e, w470490, e0⟩ := W.exists_mem_ne_zero_of_ne_bot this
    exact ⟨e, e0, w106561.1 ((span_le.2 (range_subset_iff.2 fun α => w106561.2 (hg α))) (w w470490)), fun O o => w653966 (fun α => hg α O o) (p e w470490 O o.2)⟩
  choose e e0 g1 g2 using k
  refine (w641148 Ω L f.fg κ y D f κ y).2 f.tb.isAlgebraic_field (m * (q + 1)) (by positivity) (u ^ (a * (q + 1)) * ∏ o, e o)
    (mul_ne_zero (pow_ne_zero _ u0) (Finset.prod_ne_zero_iff.2 fun o _ => e0 o)) fun O o => ?_
  obtain ⟨β, w142726, w564077, v⟩ := w549013 y O
  obtain ⟨j, rfl⟩ : ∃ j : Option κ, j.elim 1 y = β := by
    rcases w142726 with rfl | ⟨i, rfl⟩
    exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
  have t := (g2 j O o).mul (w611169 (Finset.univ.erase j) fun i _ => g1 i O o)
  rw [mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ j), Finset.sum_const, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_option, Nat.add_sub_cancel, ← pow_succ', ← pow_mul] at t
  have t := t.smul (g' := u ^ (a * (q + 1)) / j.elim 1 y ^ l') (γ' := (ht y O)⁻¹) (by
    rw [map_div₀, map_pow, map_pow, v, div_mul_eq_mul_div, ← mul_pow, div_le_iff₀ (pow_pos (w414510 _ _) _), el, pow_succ', inv_mul_cancel_left₀ (w414510 _ _).ne', pow_mul (ht y O)]
    exact pow_le_pow_left' (hl O o.2) _)
  convert t using 1
  · rw [smul_eq_mul]; ring
  · field_simp
end count

section join
variable {k Ω L S E τ κ ι : Type} [Field k] [Field Ω] [Field L] [Field S] [Field E] [Algebra Ω L] [Algebra k S] {O : ValuationSubring L} {φ : O →+* S}
theorem v929462 [Fintype ι] {x : ι → L} {x' : ι → S} (h : ∀ i, (x i, x' i) ∈ w779923 φ) (n : ℕ) :
    ∀ b ∈ range x' ^ n, ∃ g, (∀ O' : ValuationSubring L, O'.valuation g ≤ ht x O' ^ n) ∧ (g, b) ∈ w779923 φ := by
  induction n with
  | zero => rintro _ rfl; exact ⟨1, fun _ => by simp, one_mem _⟩
  | succ n p =>
    rw [pow_succ]
    rintro _ ⟨b, m, _, ⟨i, rfl⟩, rfl⟩
    obtain ⟨g, l, q⟩ := p b m
    exact ⟨g * x i, fun O' => by rw [map_mul, pow_succ]; exact mul_le_mul' (l O') (w647261 x O' i), mul_mem q (h i)⟩
variable [Fintype κ] [DecidableEq κ]
theorem v896483 [Algebra k E] [Algebra E S] [IsScalarTower k E S] {F : ℕ → Submodule Ω L} (hE : ∀ e, ∃ c, (algebraMap Ω L c, algebraMap E S e) ∈ w779923 φ)
    (hA : ∀ c b, (algebraMap Ω L c, b) ∈ w779923 φ → IsAlgebraic E b) {y : κ → S} (a : AlgebraicIndependent E y) {d : κ → S → S} {x : ι → S} {θ : S} {e N : ℕ} (w457948 : w558391 E y d x θ e N)
    (h0 : ∀ b ∈ range x ^ (N + e * (Fintype.card κ + 1)), ∃ g ∈ F 0, (g, b) ∈ w779923 φ)
    (st : ∀ ρ w c, (∀ h ∈ v657442 k x ^ (c + Fintype.card κ + 1), ∃ g ∈ F w, (g, ρ * h) ∈ w779923 φ) → ∀ h ∈ w850611 k d x * v657442 k x ^ c, ∃ g ∈ F (w + 1), (g, ρ * h) ∈ w779923 φ) (J : ℕ) :
    ∃ g : (κ → Fin (J + 1)) → L, LinearIndependent Ω g ∧ ∀ α, g α ∈ F ((Fintype.card κ * J + 1) * e) := by
  let R : ℕ → Submodule E S := fun w =>
    { carrier := {b | ∃ g ∈ F w, (g, b) ∈ w779923 φ}
      add_mem' := fun ⟨g, p, q⟩ ⟨g', p', q'⟩ => ⟨g + g', add_mem p p', add_mem q q'⟩
      zero_mem' := ⟨0, zero_mem _, zero_mem _⟩
      smul_mem' := fun c b ⟨g, p, q⟩ => (hE c).elim fun c' r => ⟨c' • g, smul_mem _ _ p, by simpa only [Algebra.smul_def, Prod.mk_mul_mk] using mul_mem r q⟩ }
  have t := w072863 (F := R) (fun w c P h => by
    rw [mul_assoc]
    refine mul_le.2 fun ρ m => show _ ≤ (R (w + 1)).comap (LinearMap.mulLeft E ρ) from ?_
    have := st ρ w c fun b p => h (Submodule.mul_mem_mul m (by
      rw [v657442, span_pow] at p ⊢
      exact span_subset_span k E _ p))
    rw [w850611, v657442, v657442, span_pow, span_mul_span] at this ⊢
    exact span_le.2 fun b p => this b (subset_span p)) w457948.cert (by rw [v657442, span_pow]; exact span_le.2 h0) (Fintype.card κ * J + 1)
  choose g m q using fun α : κ → Fin (J + 1) => t (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (mem_span_singleton_self θ) _)
    (w583846 (fun i => subset_span (w457948.mem (.inr ⟨i, rfl⟩))) (subset_span (w457948.mem (.inl rfl))) α (by omega)))
  exact ⟨g, v957874 (E := algebraicClosure E S) (fun c b h => ⟨⟨b, mem_algebraicClosure_iff.2 (hA c b h)⟩, rfl⟩) q (mono (a.extendScalars _) _ (pow_ne_zero _ w457948.ne)), m⟩
theorem frames (w102785 : w866873) [CharZero k] [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L] [Fintype τ] [DecidableEq τ] [l : IsLocalHom φ] (fg : v021549 k L) {t : τ → Ω}
    (tb : IsTranscendenceBasis k t) {y : κ → L} {i : τ} (w269440 : w220459 k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i)) (w592866 : Function.Surjective φ)
    (hc : ∀ c, (algebraMap k L c, algebraMap k S c) ∈ w779923 φ) {s : {j // j ≠ i} → S} (hs : ∀ j, (algebraMap Ω L (t j.1), s j) ∈ w779923 φ) :
    IsTranscendenceBasis Ω y ∧ AlgebraicIndependent k s ∧ ∃ y' : κ → S, (∀ j, (y j, y' j) ∈ w779923 φ) ∧ IsTranscendenceBasis (adjoin k (range s)) y' := by
  obtain ⟨-, m, -, -, -, h⟩ := w102785 k L fg _ O _ _ w269440
  obtain ⟨-, b⟩ := h S φ (fun j => φ ⟨_, m j.1⟩) w592866 l (fun c => w357954.1 (hc c)) fun j => ⟨_, rfl⟩
  have e : ∀ j, φ ⟨_, m (.inl j.1)⟩ = s j := fun j => (w357954.1 (hs j)).2
  obtain ⟨t', a⟩ := gen (k := k) s
  refine ⟨w580646 w269440.1 tb.isAlgebraic_field ?_ (by simp [add_comm]), ?_, fun j => φ ⟨_, m (.inr j)⟩, fun j => w357954.2 ⟨_, rfl⟩, w580646 b a ?_ ?_⟩
  · rintro _ ⟨j | j, rfl⟩
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin ⟨j, rfl⟩]
  · convert b.1.comp (fun j : {j // j ≠ i} => ⟨.inl j.1, Sum.inl_injective.ne j.2⟩) fun _ _ e => Subtype.ext (Sum.inl_injective (congrArg Subtype.val e)) using 1
    exact (funext e).symm
  · rintro _ ⟨⟨j | j, n⟩, rfl⟩
    · have := Subalgebra.algebraMap_mem (Algebra.adjoin (adjoin k (range s)) (range fun j => φ ⟨_, m (.inr j)⟩)) ⟨s ⟨j, fun e => n (congrArg _ e)⟩, subset_adjoin _ _ ⟨_, rfl⟩⟩
      exact mem_of_eq_of_mem (e ⟨j, fun e => n (congrArg _ e)⟩) this
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
  · have := Fintype.card_pos_iff.2 ⟨i⟩
    simp
    omega
end join
end w803620.w897272
