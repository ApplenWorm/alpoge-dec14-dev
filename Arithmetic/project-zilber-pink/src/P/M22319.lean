import P.M89191

set_option autoImplicit false
noncomputable section
namespace w399838.w909238.w475924
open MvPolynomial
open scoped Classical
theorem w361913 {κ : Type} [Fintype κ] (w ω M : ℕ) : ∃ S : Finset (κ →₀ ℕ), S.card ≤ (ω + 1) ^ Fintype.card κ * (M + 1) ^ w ∧
    ∀ μ : κ →₀ ℕ, μ.degree = M → Fintype.card {i // ω ≤ μ i} ≤ w + 1 → μ ∈ S := by
  have : ∀ L : κ → Prop, ∃ e : Fin (w + 1) → Option κ, Fintype.card {i // L i} ≤ w + 1 → ∀ i, L i → ∃ t, e t = some i := fun L => by
    by_cases h : Fintype.card {i // L i} ≤ w + 1
    · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (h.trans (Fintype.card_fin _).ge)
      exact ⟨Function.extend f (fun i => some i.1) fun _ => none, fun _ i u => ⟨f ⟨i, u⟩, f.injective.extend_apply ..⟩⟩
    exact ⟨fun _ => none, fun u => (h u).elim⟩
  choose e he using this
  refine ⟨(Finsupp.finite_of_degree_eq M).toFinset.filter fun μ => Fintype.card {i // ω ≤ μ i} ≤ w + 1, ?_,
    fun μ u v => Finset.mem_filter.2 ⟨by simpa using u, v⟩⟩
  refine le_of_le_of_eq (Finset.card_le_card_of_injOn
    (t := (Fintype.piFinset fun _ => Finset.range (ω + 1)) ×ˢ Fintype.piFinset fun _ => Finset.range (M + 1))
    (fun μ : κ →₀ ℕ => (fun i => min (μ i) ω, fun t : Fin w => (e (ω ≤ μ ·) t.succ).elim 0 μ)) (fun μ u => ?_) fun μ u μ' u' q => ?_) (by simp)
  · replace u : μ.degree = M := by simpa using (Finset.mem_filter.1 u).1
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => by simp, Fintype.mem_piFinset.2 fun t => Finset.mem_range_succ_iff.2 ?_⟩
    show (e (ω ≤ μ ·) t.succ).elim 0 μ ≤ M
    cases e (ω ≤ μ ·) t.succ
    exacts [M.zero_le, u ▸ Finsupp.le_degree _ μ]
  have a := (Finset.mem_filter.1 u).2
  replace u : μ.degree = M := by simpa using (Finset.mem_filter.1 u).1
  replace u' : μ'.degree = M := by simpa using (Finset.mem_filter.1 u').1
  obtain ⟨w087246, w105579⟩ := Prod.ext_iff.1 q
  replace w087246 : ∀ i, min (μ i) ω = min (μ' i) ω := congrFun w087246
  have l : (ω ≤ μ' ·) = (ω ≤ μ ·) := funext fun i => propext (by have := w087246 i; omega)
  have o : ∀ i, e (ω ≤ μ ·) 0 ≠ some i → μ i = μ' i := fun i n => by
    by_cases c : ω ≤ μ i
    · obtain ⟨t, h⟩ := he (ω ≤ μ ·) (by convert a) i c
      obtain rfl | ⟨t, rfl⟩ := t.eq_zero_or_eq_succ
      · exact (n h).elim
      have := congrFun w105579 t
      simpa only [l, h, Option.elim_some] using this
    have := w087246 i
    omega
  refine Finsupp.ext fun i => by_contra fun n => n ?_
  have c := not_not.1 (mt (o i) n)
  rw [← u', Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl fun j h => o j fun z =>
      (Finset.mem_erase.1 h).1 (Option.some.inj (z.symm.trans c))] at u
  exact Nat.add_right_cancel u
theorem v040221 {κ L V : Type} [Fintype κ] [Field L] [Algebra L ℂ] [CommRing V] [Algebra ℂ V] [Module L V] [IsScalarTower L ℂ V] {w ω M : ℕ}
    (ε : MvPolynomial κ ℂ →ₐ[ℂ] V) (U : Submodule L V) (h : ∀ c : Fin (w + 2) → κ, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ (∃ d ≤ ω, Q.IsHomogeneous d) ∧
      (∀ m, Q.coeff m ∈ Set.range (algebraMap L ℂ)) ∧ ε (rename c Q) = 0)
    (s : ∀ μ : κ →₀ ℕ, μ.degree = M → Fintype.card {i // ω ≤ μ i} ≤ w + 1 → ε (monomial μ 1) ∈ U) {G : MvPolynomial κ ℂ}
    (g : G.IsHomogeneous M) (c : ∀ m, G.coeff m ∈ Set.range (algebraMap L ℂ)) : ε G ∈ U := by
  have w942729 : ∀ a ∈ Set.range (algebraMap L ℂ), ∀ v ∈ U, a • v ∈ U := by
    rintro _ ⟨a, rfl⟩ v u
    rw [algebraMap_smul]
    exact U.smul_mem a u
  have ex : ∀ τ (Q : MvPolynomial κ ℂ), ε (monomial τ 1 * Q) = ∑ μ ∈ Q.support, Q.coeff μ • ε (monomial (τ + μ) 1) := fun τ Q => by
    conv_lhs => rw [Q.as_sum, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [← map_smul, monomial_mul_monomial, smul_monomial, one_mul, smul_eq_mul, mul_one]
  have dg : ∀ {d} {Q : MvPolynomial κ ℂ}, Q.IsHomogeneous d → ∀ μ ∈ Q.support, μ.degree = d := fun h μ u =>
    (congrFun (congrArg _ Finsupp.degree_eq_weight_one) μ).trans (h (mem_support_iff.1 u))
  let := LinearOrder.lift' _ (Fintype.equivFin κ).injective
  let m : MonomialOrder κ := .lex
  have key : ∀ x μ, m.toSyn μ = x → μ.degree = M → ε (monomial μ 1) ∈ U := fun x => by
    induction x using WellFoundedLT.induction with | _ x ih
    rintro μ rfl d
    refine (le_or_gt _ _).elim (s μ d) fun n => ?_
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin (w + 2)).trans_le n)
    have i := Subtype.val_injective.comp f.injective
    obtain ⟨Q, q0, ⟨e, l, w087246⟩, w105579, w358612⟩ := h (Subtype.val ∘ f)
    have r1 := dg (w087246.rename_isHomogeneous (f := Subtype.val ∘ f))
    have r2 : ∀ ν ∈ (rename (Subtype.val ∘ f) Q).support, (rename (Subtype.val ∘ f) Q).coeff ν ∈ Set.range (algebraMap L ℂ) ∧ ν ≤ μ := fun ν u => by
      obtain ⟨u', rfl, -⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 u)
      refine ⟨coeff_rename_mapDomain _ i Q u' ▸ w105579 u', fun j => ?_⟩
      by_cases z : j ∈ Set.range (Subtype.val ∘ f)
      · obtain ⟨t, rfl⟩ := z
        exact ((Finsupp.le_degree _ _).trans ((r1 _ u).trans_le l)).trans (f t).2
      exact (Finsupp.mapDomain_of_notMem_range _ _ z).trans_le (Nat.zero_le _)
    have w575353 := m.degree_mem_support ((map_ne_zero_iff _ (rename_injective _ i)).2 q0)
    generalize rename (Subtype.val ∘ f) Q = Q at *
    obtain ⟨τ, t⟩ := exists_add_of_le (r2 _ w575353).2
    rw [add_comm] at t
    have z := ex τ Q
    rw [map_mul, w358612, mul_zero, ← Finset.add_sum_erase _ _ w575353, ← t, eq_comm, add_eq_zero_iff_eq_neg, ← eq_inv_smul_iff₀ (mem_support_iff.1 w575353)] at z
    obtain ⟨a, o⟩ := (r2 _ w575353).1
    refine z ▸ w942729 _ ⟨a⁻¹, by rw [map_inv₀, o]⟩ _ (neg_mem (sum_mem fun ν u => ?_))
    obtain ⟨u1, w780697⟩ := Finset.mem_erase.1 u
    refine w942729 _ (r2 ν w780697).1 _ (ih _ ?_ _ rfl ?_)
    · rw [t, map_add, map_add]
      exact lt_of_le_of_ne (add_le_add_right (m.le_degree w780697) _) fun x => u1 (add_left_cancel (a := τ) (m.toSyn.injective (by rwa [map_add, map_add])))
    rw [← d, t, map_add, map_add, r1 ν w780697, r1 _ w575353]
  have := ex 0 G
  rw [monomial_zero', C_1, one_mul] at this
  exact this ▸ sum_mem fun μ u => w942729 _ (c μ) _ (key _ _ rfl (by rw [zero_add, dg g μ u]))
theorem v952775 {b : ℕ} (h : 16 ≤ b) : (b + 1) * (b * b * (b * (b + 1) + 1) ^ b + 1) ≤ 2 ^ 2 ^ b := by
  have a : b * (2 * b + 3) ≤ 2 ^ b := by
    induction b, h using Nat.le_induction with
    | base => norm_num
    | succ b h k => rw [pow_succ]; nlinarith
  have c : (b * (b + 1) + 1) ^ b ≤ (b + 1) ^ (2 * b) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) b
  have d := Nat.one_le_pow' (2 * b) b
  calc _ ≤ (b + 1) * ((b + 1) ^ 2 * (b + 1) ^ (2 * b)) := Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (b * b) c])
    _ = (b + 1) ^ (2 * b + 3) := by ring
    _ ≤ (2 ^ b) ^ (2 * b + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos a
theorem v616128 {K L V ι ν : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V]
    [Fintype ι] [Fintype ν] {b : ℕ} (rk : Module.rank K L ≤ b) (S : Finset V) {v : ι → ν → V} (h : ∀ i j, v i j ∈ Submodule.span L (S : Set V))
    (l : Fintype.card ν * (b * S.card) < Fintype.card ι) : ∃ c : ι → K, (∀ j, ∑ i, c i • v i j = 0) ∧ ∃ i, c i ≠ 0 := by
  have : Module.Finite K L := Module.rank_lt_aleph0_iff.1 (rk.trans_lt Cardinal.natCast_lt_aleph0)
  have : Module.Finite K (Submodule.span L (S : Set V)) := Module.Finite.trans L _
  refine ((Fintype.not_linearIndependent_iff (R := K) (v := fun i j => (⟨_, h i j⟩ : Submodule.span L (S : Set V)))).1 fun i => l.not_ge ?_).imp
    fun c => And.imp_left fun e j => by simpa using congrArg Subtype.val (congrFun e j)
  refine i.fintype_card_le_finrank.trans ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, ← Module.finrank_mul_finrank K L]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Module.finrank_le_of_rank_le rk) (finrank_span_finset_le_card _))
theorem w425870 : w446624 := fun B κ ν _ _ θ K K' w ω k b W g le rk w380176 w351312 w821038 w091031 w388893 d hg => by
  let L := IntermediateField.extendScalars le
  rw [IntermediateField.relrank_eq_rank_of_le le] at rk
  have w250711 : ∀ z ∈ K', z ∈ Set.range (algebraMap L ℂ) := fun z u => ⟨⟨z, u⟩, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = b * b * (b * (b + 1) + 1) ^ b * (ω + 1) ^ b + 1 := ⟨_, rfl⟩
  let ε : MvPolynomial κ ℂ →ₐ[ℂ] W → ℂ := aeval fun i y => θ y i
  have ev : ∀ P (y : W), ε P y = aeval (θ y) P := fun P y => comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ : W => ℂ) y) P
  obtain ⟨S, s1, s2⟩ := w361913 (κ := κ) w ω (k * ((w + 1) * T))
  let U := Submodule.span L (S.image fun μ => ε (monomial μ 1) : Set (W → ℂ))
  let ex : (Fin (w + 1) → Fin T) → Fin (w + 2) →₀ ℕ := fun α =>
    Finsupp.equivFunOnFinite.symm (Fin.cons ((w + 1) * T - ∑ i, (α i : ℕ)) fun i => α i)
  have e1 : ∀ α, (ex α).degree = (w + 1) * T := fun α => by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => (α i : ℕ)) T fun i _ => (α i).2.le
    rw [Finset.card_fin, smul_eq_mul] at this
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    exact Nat.sub_add_cancel this
  have e2 : ex.Injective := fun α β e => funext fun i => Fin.ext (DFunLike.congr_fun e i.succ)
  have mem : ∀ α j, ε (aeval (g j) (monomial (ex α) (1 : ℂ))) ∈ U := fun α j => v040221 ε U (fun c => (d c).imp fun Q q =>
    ⟨q.1, q.2.1.1, fun m => w250711 _ (q.2.1.2 m), funext fun y => (ev _ y).trans ((aeval_rename ..).trans (q.2.2 y y.2))⟩)
    (fun μ u v => Submodule.subset_span (Finset.mem_image_of_mem _ (s2 μ u v))) ((isHomogeneous_monomial _ (e1 α)).aeval _ fun i => (hg j i).1)
    fun m => by
      obtain ⟨G, e⟩ : aeval (g j) (monomial (ex α) (1 : ℂ)) ∈ (map (algebraMap L ℂ)).range := by
        rw [aeval_monomial, map_one, one_mul]
        exact prod_mem fun i _ => pow_mem (mem_range_map_iff_coeffs_subset.2 fun x (u : x ∈ (g j i).coeffs) =>
          let ⟨m, _, e⟩ := mem_coeffs_iff.1 u; e ▸ w250711 _ ((hg j i).2 m)) _
      exact ⟨_, (coeff_map ..).symm.trans (congrArg (·.coeff m) e)⟩
  obtain ⟨c, c1, α, c2⟩ := v616128 rk _ mem (by
    have t : k * ((w + 1) * T) + 1 ≤ (b * (b + 1) + 1) * T := by
      rw [add_one_mul (b * (b + 1)), mul_assoc]; exact add_le_add (Nat.mul_le_mul w091031 (Nat.mul_le_mul_right T (by omega))) (by omega)
    refine (Nat.mul_le_mul w351312 (Nat.mul_le_mul_left b (Finset.card_image_le.trans (s1.trans (Nat.mul_le_mul (Nat.pow_le_pow_right ω.succ_pos w380176)
      ((Nat.pow_le_pow_left t w).trans ((mul_pow _ _ _).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) w821038))))))))).trans_lt ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_right_comm (b * b)]
    exact Nat.mul_lt_mul_of_pos_right (hT ▸ Nat.lt_succ_self _) (pow_pos (by omega) w))
  refine ⟨∑ α, monomial (ex α) (c α : ℂ), fun z => c2 (Subtype.ext ?_), ⟨⟨_, ?_, .sum _ _ _ fun α _ => isHomogeneous_monomial _ (e1 α)⟩,
    fun m => ?_⟩, fun y u j => ?_⟩
  · simpa [coeff_sum, coeff_monomial, e2.eq_iff] using congrArg (·.coeff (ex α)) z
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (v952775 (b := b) w388893))
    rw [hT, mul_assoc (b + 1), add_one_mul _ ((ω + 1) ^ b)]
    exact Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.one_le_pow' _ _) _)
  · rw [coeff_sum]
    exact sum_mem (S := K) fun α _ => by rw [coeff_monomial]; split_ifs; exacts [(c α).2, zero_mem _]
  have := congrFun (c1 j) ⟨y, u⟩
  rw [Finset.sum_apply] at this
  rw [map_sum]
  refine (Finset.sum_congr rfl fun α _ => ?_).trans this
  show _ = (c α : ℂ) * ε _ ⟨y, u⟩
  rw [ev, comp_aeval_apply, aeval_monomial, map_one, one_mul, eval_monomial]
  rfl

end w399838.w909238.w475924
