module
public import P.M09629
import P.M25989
import P.M69170
import P.M36901
import P.M72050

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

open w439130.w843312 w439130.w843312.w283680 in
private theorem w431780 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} {n : ℕ} (hC : w030724 F K) (hM : w387988.w897473.w887255 G t y)
    (w795580 : w027929 G n) : w236986 F K ≤ n * (2 * n ^ 2 + 1) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have ht : Transcendental F t := hM.transcendental
  have : FiniteDimensional F⟮t⟯ K := w528202 hM
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hK : w106222 F K := w421369 hC hM
  have w846707 : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have w147043 := transcendental_iff_injective.1 ht
  have w736210 : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have w262404 : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 w736210
  have hmem : ∀ p : F[X], aeval t p ∈ F⟮t⟯ := fun p ↦
    IntermediateField.algebra_adjoin_le_adjoin F _
      (Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := p))
  have w606044 : aeval t G.leadingCoeff ≠ 0 := fun h ↦ w262404 (w147043 (h.trans (map_zero _).symm))
  set z := aeval t G.leadingCoeff * y with hz
  have hzint : IsIntegral (Algebra.adjoin F ({t} : Set K)) z := w665491 ht G hM.root
  have hgen : IntermediateField.adjoin F⟮t⟯ ({z} : Set K) = ⊤ :=
    w400277 (hmem _) w606044 (w065500 hM)
  set δ := aeval z (derivative (minpoly F⟮t⟯ z)) with hδ
  have w522544 : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮t⟯ z).aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ z)
  have w653943 : (minpoly F⟮t⟯ z).natDegree = G.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), hgen,
      IntermediateField.finrank_top', hM.natDegree_eq]
  obtain ⟨lt, w242314, hlt⟩ := w638511 hK ht
  have w896599 : ∀ w ∈ w387988.w897473.w097822 F K, δ ^ 2 * lt w ∈ w848205 F K t :=
    fun w hw O hO w686547 ↦ w071882 ht hzint hgen lt w242314 hw hO w686547
  have hu : Transcendental F t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  have heq : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2
      (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))
  have : FiniteDimensional F⟮t⁻¹⟯ K := by rw [heq]; infer_instance
  obtain ⟨w573261, w510495, -⟩ := w638511 hK hu
  have w378312 : w573261 (KaehlerDifferential.D F K t) = -t ^ 2 := by
    have h0 : (0 : Ω[K⁄F]) =
        t • KaehlerDifferential.D F K t⁻¹ + t⁻¹ • KaehlerDifferential.D F K t := by
      rw [← Derivation.leibniz, mul_inv_cancel₀ w846707, Derivation.map_one_eq_zero]
    have h1 := congrArg w573261 h0
    rw [map_zero, map_add, map_smul, map_smul, w510495, smul_eq_mul, smul_eq_mul] at h1
    have h2 : t⁻¹ * w573261 (KaehlerDifferential.D F K t) = -t := by linear_combination -h1
    calc w573261 (KaehlerDifferential.D F K t)
        = t * (t⁻¹ * w573261 (KaehlerDifferential.D F K t)) := by field_simp
      _ = -t ^ 2 := by rw [h2]; ring
  have hlu : ∀ w, w573261 w = -t ^ 2 * lt w := by
    intro w
    conv_lhs => rw [hlt w]
    rw [map_smul, w378312, smul_eq_mul, mul_comm]
  have w485161 : IntermediateField.AdjoinSimple.gen F t ≠ 0 := fun h ↦
    w846707 (by simpa using congrArg ((↑) : F⟮t⟯ → K) h)
  set c : F⟮t⟯ := (IntermediateField.AdjoinSimple.gen F t ^ n)⁻¹ with hc
  have w982931 : (c : K) = (t ^ n)⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ w485161)
  set θ := c • z with hθ
  have w145591 : θ = (t ^ n)⁻¹ * z := by rw [hθ, Algebra.smul_def, ← w982931]; rfl
  have w188311 : IsIntegral (Algebra.adjoin F ({t⁻¹} : Set K)) θ := by
    have h := w665491 hu (w241088 n G)
      (by rw [w858013 w846707 w795580.2, hM.root, zero_div])
    rw [w202220 w736210,
      w367642 (p := G.leadingCoeff) w846707 (w795580.2 G.natDegree)] at h
    rw [w145591, hz]
    convert h using 1
    field_simp
  have w633196 : IntermediateField.adjoin F⟮t⟯ ({θ} : Set K) = ⊤ := by
    rw [w145591]
    exact w400277 (inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F t) n))
      (inv_ne_zero (pow_ne_zero _ w846707)) hgen
  set δ' := aeval θ (derivative (minpoly F⟮t⟯ θ)) with w472162
  have hrel : δ = (t ^ n) ^ (G.natDegree - 1) * δ' := by
    have h1 : minpoly F⟮t⟯ θ = (minpoly F⟮t⟯ z).scaleRoots c :=
      IsIntegrallyClosed.minpoly_smul hc0 (Algebra.IsIntegral.isIntegral z)
    have h2 := w005357 (minpoly F⟮t⟯ z) c z
    rw [← h1, w653943] at h2
    simp only [Algebra.smul_def, map_pow] at h2
    change (c : K) * δ' = (c : K) ^ G.natDegree * δ at h2
    rw [w982931] at h2
    obtain ⟨e, he⟩ : ∃ e, G.natDegree = e + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hM.natDegree_pos).symm⟩
    rw [he, pow_succ] at h2
    rw [he, Nat.add_sub_cancel]
    have hT : t ^ n ≠ 0 := pow_ne_zero _ w846707
    have h3 : δ' = ((t ^ n)⁻¹) ^ e * δ := mul_left_cancel₀ (inv_ne_zero hT) (by rw [h2]; ring)
    rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, one_mul]
  set M := 2 * n ^ 2 with hM2
  have hinf : ∀ w ∈ w387988.w897473.w097822 F K, δ ^ 2 * lt w * (t ^ M)⁻¹ ∈ w780280 F K t := by
    intro w hw O hO w686547
    have w548326 : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left w686547
    have h := w472101 hu heq w188311 w633196 w573261 w510495 hw hO w548326
    have hle : 2 * n * (G.natDegree - 1) ≤ M := by
      calc 2 * n * (G.natDegree - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by have := w795580.1; omega)
        _ = M := by rw [hM2]; ring
    obtain ⟨j, hj⟩ : ∃ j, 2 * n * (G.natDegree - 1) + j = M + 2 :=
      ⟨M + 2 - 2 * n * (G.natDegree - 1), by omega⟩
    have w462571 : t ^ M * t ^ 2 = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j := by
      rw [← pow_add, ← hj, pow_add, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hinv : ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹ = t ^ 2 * (t ^ j)⁻¹ := by
      calc ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹
          = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by field_simp
        _ = t ^ M * t ^ 2 * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by rw [w462571]
        _ = t ^ 2 * (t ^ j)⁻¹ := by field_simp
    have key : δ ^ 2 * lt w * (t ^ M)⁻¹ = δ' ^ 2 * w573261 w * -(t⁻¹ ^ j) := by
      rw [hlu, hrel, inv_pow]
      calc ((t ^ n) ^ (G.natDegree - 1) * δ') ^ 2 * lt w * (t ^ M)⁻¹
          = δ' ^ 2 * lt w * (((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹) := by ring
        _ = δ' ^ 2 * (-t ^ 2 * lt w) * -(t ^ j)⁻¹ := by rw [hinv]; ring
    rw [key]
    exact mul_mem h (neg_mem (pow_mem w548326 j))
  obtain ⟨m₁, e, he1, w441559, w166399⟩ := w656368 F K hK t ht
  obtain ⟨m₂, f, hf1, hf2, w698407⟩ := w283501 F K hK t ht
  have hm₁ : Module.finrank F⟮t⟯ K = m₁ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he1 w441559.ge), Fintype.card_fin]
  have hm₂ : Module.finrank F⟮t⟯ K = m₂ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hf1 hf2.ge), Fintype.card_fin]
  obtain rfl : m₂ = m₁ := hm₂.symm.trans hm₁
  obtain ⟨ω, d, w418967⟩ := w310928 w874571 F K hK t ht m₂ e f he1 w441559 w166399 hf1 hf2 w698407
  obtain ⟨ω', d', l₀, hnb⟩ := w476036 w084294 F K hK t ht m₂ ω d w418967
  let b : Module.Basis (Fin m₂) F⟮t⟯ K := Module.Basis.mk hnb.indep hnb.span.ge
  have hb : ∀ l, b l = ω' l := fun l ↦ Module.Basis.mk_apply _ _ _
  have hd' : ∀ l, 0 ≤ d' l := fun l ↦ by
    by_cases h : l = l₀
    · rw [h, hnb.zero]
    · exact (hnb.pos l h).le
  set g := IntermediateField.AdjoinSimple.gen F t with hg
  have w333139 : (g : K) = t := IntermediateField.AdjoinSimple.coe_gen F t
  have hcoe : ∀ q : F[X], ((aeval g q : F⟮t⟯) : K) = aeval t q := fun q ↦ by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply,
      IntermediateField.algebraMap_apply, w333139]
  have w721131 : ∀ x ∈ w848205 F K t, x * (t ^ M)⁻¹ ∈ w780280 F K t →
      ∀ l, ∃ q ∈ Polynomial.degreeLT F (M + 1), aeval g q = b.repr x l := by
    intro x hx hx' l
    obtain ⟨p, hp⟩ := (hnb.fin x).1 hx
    obtain ⟨a, b', w055743, hab, w896121⟩ := (hnb.inf _).1 hx'
    have w042980 : ∀ l, t ^ (-d' l) = (t ^ (d' l).toNat)⁻¹ := fun l ↦ by
      rw [zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (hd' l)]
    simp only [w042980] at w896121
    have w430188 : b.repr x l = aeval g (p l) := by
      have : x = ∑ l, aeval g (p l) • b l := by
        rw [hp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb, Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
      rw [this, b.repr_sum_self]
    have hsum : ∑ l, (aeval g (p l) * (g ^ M)⁻¹ - aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) •
        ω' l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ l, (aeval g (p l) * (g ^ M)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, w333139]
        ring
      have e2 : ∑ l, (aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) • ω' l =
          x * (t ^ M)⁻¹ := by
        rw [w896121]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hcoe, w333139]
        ring
      rw [e1, e2]
    have w734129 := congrArg ((↑) : F⟮t⟯ → K) (Fintype.linearIndependent_iff.1 hnb.indep _ hsum l)
    push_cast at w734129
    rw [hcoe, hcoe, hcoe, w333139] at w734129
    have hbt : aeval t (b' l) ≠ 0 := fun h ↦ w055743 l (w147043 (h.trans (map_zero _).symm))
    have w724196 : p l * b' l * X ^ (d' l).toNat = a l * X ^ M := by
      apply w147043
      simp only [map_mul, map_pow, aeval_X]
      field_simp at w734129
      linear_combination w734129
    suffices hle : (p l).natDegree ≤ M from ⟨p l, Polynomial.mem_degreeLT.2 ((degree_le_natDegree).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hle)), w430188.symm⟩
    by_cases hp0 : p l = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    have ha0 : a l ≠ 0 := by
      rintro h
      rw [h, zero_mul] at w724196
      exact mul_ne_zero (mul_ne_zero hp0 (w055743 l)) (pow_ne_zero _ X_ne_zero) w724196
    have h1 := congrArg natDegree w724196
    rw [natDegree_mul (mul_ne_zero hp0 (w055743 l)) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 (w055743 l),
      natDegree_mul ha0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_X_pow] at h1
    have := hab l
    omega
  have : Module.Finite F (Polynomial.degreeLT F (M + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (M + 1)).symm
  let V : Submodule F (Fin m₂ → F⟮t⟯) := LinearMap.range (LinearMap.pi fun l : Fin m₂ ↦
    ((aeval g).toLinearMap.comp (Polynomial.degreeLT F (M + 1)).subtype).comp (LinearMap.proj l))
  have w249954 : Module.finrank F V ≤ m₂ * (M + 1) := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (M + 1)).finrank_eq, Module.finrank_fin_fun]
  let Ψ : Ω[K⁄F] →ₗ[F] (Fin m₂ → F⟮t⟯) :=
    { toFun := fun w l ↦ b.repr (δ ^ 2 * lt w) l
      map_add' := fun w w' ↦ by funext l; simp [mul_add]
      map_smul' := fun r w ↦ by
        funext l
        simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply, mul_smul_comm]
        rw [← algebraMap_smul (A := F⟮t⟯) r (δ ^ 2 * lt w), map_smul, Finsupp.smul_apply,
          algebraMap_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : b.repr (δ ^ 2 * lt w) = 0 := Finsupp.ext fun l ↦ congrFun hw l
    rw [LinearEquiv.map_eq_zero_iff, mul_eq_zero] at h1
    rw [hlt w, h1.resolve_left (pow_ne_zero _ w522544), zero_smul]
  have hrange : ∀ w ∈ w387988.w897473.w097822 F K, Ψ w ∈ V := by
    intro w hw
    choose q hq hq' using w721131 _ (w896599 w hw) (hinf w hw)
    exact ⟨fun l ↦ ⟨q l, hq l⟩, funext fun l ↦ hq' l⟩
  let Φ : w387988.w897473.w097822 F K →ₗ[F] V :=
    (Ψ.domRestrict _).codRestrict V fun w ↦ hrange w w.2
  have hΦ : Function.Injective Φ := fun w w' h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))
  calc w387988.w897473.w236986 F K = Module.finrank F (w387988.w897473.w097822 F K) := rfl
    _ ≤ Module.finrank F V := LinearMap.finrank_le_finrank_of_injective hΦ
    _ ≤ m₂ * (M + 1) := w249954
    _ ≤ n * (2 * n ^ 2 + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [← hm₁, ← hM.natDegree_eq]
      exact w795580.1

private theorem w933571 (n : ℕ) : n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ 4 := by
          nlinarith [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3)]
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w726331 {G G' : ℕ → ℕ} (hL : w439130.V.w618655.Lift G G') (n : ℕ) :
    n ^ 2 * (2 * n - 1) ≤ G' n ∧ n * (2 * n ^ 2 + 1) ≤ G' n := by
  have w759487 : id ≤ G := fun x =>
    calc x ≤ x + 2 := Nat.le_add_right x 2
      _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G x := hL.1.2 x
  have hG : n * (2 * n ^ 2 + 1) ≤ G' n :=
    calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := w933571 n
      _ ≤ G n := hL.1.2 n
      _ ≤ G^[98] (G n) := Function.id_le_iterate_of_id_le w759487 98 (G n)
      _ = G^[99] n := (Function.iterate_succ_apply G 98 n).symm
      _ ≤ G' n := hL.2 n
  refine ⟨le_trans ?_ hG, hG⟩
  calc n ^ 2 * (2 * n - 1) ≤ n ^ 2 * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = n * (2 * n ^ 2) := by ring
    _ ≤ n * (2 * n ^ 2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem w437746 : w179461 := by
  intro _ G G' hL k K _ _ _ _ P t y n hC hM hD
  obtain ⟨w523213, hgen⟩ := w726331 hL n
  refine ⟨fun hP => ?_, (w431780 hC hM hD).trans hgen⟩
  calc {p : k × k | P.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 ≠ 0} ∪
          {p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative P).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (v566686 k K).encard + ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) :=
        add_le_add
          (w439130.w843312.w006580.w189891
            w439130.w843312.w702968 hC hM hP)
          (by push_cast; exact w439130.w843312.w184966 k K P t y n hM hD hP)
    _ ≤ _ := add_le_add le_rfl (Nat.cast_le.2 w523213)

end w387988.w897473
