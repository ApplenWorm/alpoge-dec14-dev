import P.M22062

set_option autoImplicit false
noncomputable section
namespace w581521.w030224
open w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.v169275.P w581521.w243304 MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {y y' : T.X} {p : ℕ}

theorem w479215 {F κ : Type} [Field F] [Field κ] (φ : F →+* κ) (q : p.Prime) [CharP κ p] {y : κ} (a : y ^ p ∈ φ.range) (n : y ∉ φ.range)
    (c : Fin p → F) (e : ∑ i, φ (c i) * y ^ i.1 = 0) (i : Fin p) : c i = 0 := by
  let _ := φ.toAlgebra
  have := Fact.mk q
  obtain ⟨b, a⟩ := a
  have d := minpoly.eq_of_irreducible_of_monic (x := y) (X_pow_sub_C_irreducible_of_prime q (a := b) fun z o => n ⟨z, frobenius_inj κ p
    ((map_pow φ z p).symm.trans ((congrArg φ o).trans a))⟩) (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]; exact a.symm) (Polynomial.monic_X_pow_sub_C b q.ne_zero)
  have l := linearIndependent_pow (K := F) y
  rw [← d, Polynomial.natDegree_X_pow_sub_C] at l
  exact Fintype.linearIndependent_iff.1 l c e i
theorem w891123 (w842588 : w256031) (G : w161820 m V p) (h : m.w300491 V y) (h' : m.w300491 V y') (e : ∀ a ∈ m.A V ⊤, V.valuation (T.ev y a - T.ev y' a) < 1) :
    ∃ I τ τ', w082618 m V y I τ ∧ w082618 m V y' I τ' ∧ ∀ a ∈ m.A V ⊤, w943200 V (τ a - τ' a) := by
  obtain ⟨I, τ, w130284⟩ := (w842588 T m V p G y).1 h
  obtain ⟨c, d, u⟩ := w130284.2.1
  have u' := (V.valuation.map_eq_of_sub_lt (((Valuation.map_sub_swap _ _ _).trans_lt (e _ (w705612 G c I))).trans_eq u.symm)).trans u
  obtain ⟨Θ, t⟩ := w456816 T m V p G c d I (w713276 u).2
  obtain ⟨τ', k, k'⟩ := t.ev y' (w713276 u').1
  have w924072 : w082618 m V y' I τ' := ⟨h', ⟨c, d, u'⟩, k⟩
  refine ⟨I, τ, τ', w130284, w924072, fun a q μ => ?_⟩
  obtain ⟨N, g, r, s⟩ := t.reg a μ
  have := V.valuation.map_sub_lt (e g (s q)) (w702315 (e _ (pow_mem (w705612 G c I) N)) (((w842588 T m V p G y').2 I τ' w924072 ⟨a, q⟩).1 μ))
  rwa [← w205255 G d (w713276 u).1 t w130284.2.2 a μ _ g r, ← k' a μ _ g r, sub_mul, sub_sub_sub_cancel_right, ← mul_sub, map_mul, map_pow, map_pow,
    u, one_pow, one_mul, ← map_sub] at this
theorem w065928 {κ ι : Type} [Field κ] [Fintype ι] {r : m.A V ⊤ →+* κ} (h : w583508 r) (b : ι → κ) :
    ∃ d, r d ≠ 0 ∧ ∀ i, ∃ a, b i * r d = r a := by
  choose a d z e using fun i => w348245 h (b i)
  exact ⟨∏ i, d i, (map_prod r _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => z i), fun i =>
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).elim fun c q => ⟨a i * c, by rw [q, map_mul, ← mul_assoc, e, map_mul]⟩⟩
theorem w464795 {σ ι : Type} {s : Finset ι} {F : ι → MvPowerSeries σ ℂ} (h : ∀ i ∈ s, w943200 V (F i)) : w943200 V (∑ i ∈ s, F i) := fun μ => by
  rw [map_sum]; exact V.valuation.map_sum_lt one_ne_zero fun i q => h i q μ

theorem v489123 (w842588 : w256031) (w368920 : w158891) (gp : w348657) (cn : w911734) : w260169 := by
  intro T m _ V p κ _ _ _ r _ G _ R _ cp s g Φ φ A y y' pf w899098 l e w962180 r1 _ cg h1 h2
  have w085426 := m.w152723 (V := V) l.2.1
  have l' : m.v080436 A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨I, τ, τ', c1, c2, u⟩ := w891123 w842588 G cg.1 cg.2.1 fun a q => cg.2.2 a (w085426 q)
  obtain ⟨e1, e2⟩ := w368920 T m V p G A l.1 l.2.1 e
  have m1 := w096400 pf c1 h1
  have w066881 := w096400 pf c2 h2
  have w674330 := (w842588 T m V p G y).2 I τ c1
  have w766889 : ∀ {y τ}, w082618 m V y I τ → m.w300491 V (s • g • y) → ∀ f ∈ m.B V A, w387077 V (τ (Φ f)) := fun {y τ} c h f q =>
    ((w842588 T m V p G _).1 h).elim fun I' ⟨τ', c'⟩ => (v113546 G pf.pb c.2.2.1 c' (fun j => (w096400 pf c h (w470140 m V j)).1) f).1 (e1 _ _ _ c' f q)
  have w918499 : ∀ f ∈ m.B V A, w943200 V (τ f - τ' f) := fun f q => by
    let a := fun y τ (c : w082618 m V y I τ) => ((τ : T.R →+* v071449 T ℂ).comp (m.B V A).subtype).codRestrict (w958087 V _)
      fun f => w647310.1 (e1 y I τ c f.1 f.2)
    have k : ∀ F : w958087 V (Fin (T.n + 1)), IsUnit (w955467 V F) ↔ ¬ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [w667732, isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact ((residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).not
    have := e2 _ (maximalIdeal _) ((w955467 V).comp (a y τ c1)) ((w955467 V).comp (a y' τ' c2)) (maximalIdeal.isMaximal _).ne_top
      (fun f q => sub_eq_zero.1 ((map_sub (w955467 V) (a y τ c1 f) (a y' τ' c2 f)).symm.trans
        ((w783424 (a y τ c1 f - a y' τ' c2 f)).1 (u f.1 q)))) (cg.1.2.imp fun c o => ⟨o.1, fun f z =>
        (k (a y τ c1 f)).2 ((congrArg V.valuation ((c1.2.2.1 f.1).trans (congrArg (T.ev y) z))).trans o.2).not_lt⟩) fun f o => (k (a y τ c1 f - a y' τ' c2 f)).1
          ((congrArg IsUnit (map_sub (w955467 V) _ _)).mpr o) ((congrArg V.valuation ((map_sub constantCoeff (τ f.1) (τ' f.1)).trans
            (congrArg₂ (· - ·) (c1.2.2.1 _) (c2.2.2.1 _)))).trans_lt (cg.2.2 _ f.2))
    exact (w783424 (a y τ c1 ⟨f, q⟩ - a y' τ' c2 ⟨f, q⟩)).2 ((map_sub _ _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun this _)))
  have w958079 : ∀ c : m.A V ⊤, w943200 V (τ (Φ c.1) - τ' (Φ c.1)) := fun c => by
    obtain ⟨a, b, z, q⟩ := w348245 R (φ (r c))
    refine ((w243204 (w080399 (m1 c).1 (w066881 c).1) (w674330 b).1).1 ?_).resolve_right fun o => z ((R.1 b).2 ((w674330 b).2.1 o))
    convert w802456 (w193066 (w802456 ((m1 c).2 a b q) ((w066881 c).2 a b q)) (u _ a.2)) (w047662 (u _ b.2) (w066881 c).1) using 1
    simp only [map_sub, map_mul]
    ring
  obtain ⟨K, π, t, w309973, w113447⟩ := G.2
  obtain ⟨w, w247127, w187560⟩ := gp T m V p G y I τ c1
  have st : ∀ f ∈ m.B V A, w943200 V (τ f) → ∀ γ ∈ m.Γ, w943200 V (τ (T.ρ γ f)) := fun f q o γ a => (w187560 _ (e1 _ _ _ c1 _ (l'.w006465 V a q))).2.1
    (w584038 (T.ρ γ).toRingEquiv f ▸ (v974137.T.w308652 w _ _).1 (cn T m V K π t p G.1 w309973 w113447 cp A l.1 l.2.1 e w _ w247127 (w247127.v663963 a) f q
      ((w187560 f (e1 _ _ _ c1 f q)).2.2 o)))
  have := m.w836007 l.1
  have := Fintype.ofFinite (m.w309457 A)
  have := (CharP.charP_iff_prime_eq_zero G.1).2 ((map_natCast r p).symm.trans ((R.1 _).2 w113447.w657953))
  obtain ⟨ε, s1, s2, w624511⟩ := w941449 G l e cg.1 r1
  obtain ⟨a₀, n⟩ : ∃ a, r a ∉ φ.range := not_forall.1 fun o => pf.ins.2 fun b => (R.2 b).elim fun a ⟨a', q⟩ =>
    q ▸ φ.fieldRange.div_mem (o a) (o a')
  obtain ⟨x, hx⟩ : ∃ x : m.w309457 A × Fin p → T.R, ∀ j, x j = a₀.1 ^ j.2.1 * T.ρ j.1.out.1 ε := ⟨_, fun _ => rfl⟩
  have w625762 : ∀ j, x j ∈ m.B V A := fun j => hx j ▸ mul_mem (pow_mem (w085426 a₀.2) _) (l'.w006465 V j.1.out.2 s1)
  have ind : ∀ c : m.w309457 A × Fin p → m.A V ⊤, w943200 V (τ (∑ j, Φ (c j).1 * x j)) → ∀ j, c j ∈ m.v657442 V ⊤ := fun c o j => by
    obtain ⟨b, z, q⟩ := w065928 R fun j => φ (r (c j))
    choose a q using q
    have o : w943200 V (τ (∑ j, (a j).1 * x j)) := by
      convert w802456 (w047662 o (w674330 b).1) (w464795 fun j (_ : j ∈ Finset.univ) => w047662 ((m1 _).2 _ b (q j)) (e1 _ _ _ c1 _ (w625762 j))) using 1
      simp only [map_sum, map_mul, map_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    let M : Matrix (m.w309457 A) (m.w309457 A) (w958087 V _) := fun i j => ⟨_, w647310.1 (e1 _ _ _ c1 _ (l'.w006465 V (i.out⁻¹ * j.out).2 s1))⟩
    let d : m.w309457 A → w958087 V _ := fun j => ⟨_, w647310.1 (w674330 (∑ i, a (j, i) * a₀ ^ i.1)).1⟩
    have k : ∀ F : w958087 V (Fin (T.n + 1)), constantCoeff (w955467 V F) = 0 ↔ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [w667732]
      exact (residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
    have := congrFun (eq_zero_of_mulVec_eq_zero (M := M.map (w955467 V)) (v := w955467 V ∘ d) (fun z => by
      have := congrArg constantCoeff z
      rw [RingHom.map_det, ← IsDiag.diagonal_diag (A := RingHom.mapMatrix _ _) fun i j n => (k (M i j)).2 (c1.2.2.1 _ ▸ w624511 _
        (i.out⁻¹ * j.out).2 fun o => n (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 o))), det_diagonal, map_zero] at this
      obtain ⟨i, -, o⟩ := Finset.prod_eq_zero_iff.1 this
      exact ((k (M i i)).1 o).ne (by simpa [M, c1.2.2.1] using s2)) (funext fun i => ((w955467 V).map_mulVec M d i).symm.trans ((w783424 _).1 (by
        convert st _ (sum_mem fun j _ => mul_mem (w085426 (a j).2) (w625762 j)) o _ i.out⁻¹.2 using 1
        simp only [mulVec, dotProduct, M, d, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Fintype.sum_prod_type,
          map_sum, map_mul, map_pow, hx, m.w887954 (a _).2 _ i.out⁻¹.2, m.w887954 a₀.2 _ i.out⁻¹.2, Finset.mul_sum, AlgEquiv.mul_apply]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j _ => by ring)))) j.1
    have := (R.1 _).2 ((w674330 _).2.1 ((w783424 (d j.1)).2 this))
    simp only [map_sum, map_mul, map_pow, ← q, mul_right_comm _ (r b), ← Finset.sum_mul] at this
    exact (R.1 _).1 (w479215 φ G.1 (pf.ins.1 _) n (fun i => r (c (j.1, i))) ((mul_eq_zero.1 this).resolve_right z) j.2)
  refine ⟨h1, h2, fun f q => by_contra fun ne => ?_⟩
  have fx : ∀ j, Φ.symm (x j) ∈ T.v062926 (m.Γ ⊓ w391106 g⁻¹ A) := fun j a o => Φ.injective (by
    rw [w425797 pf.pb, Φ.apply_symm_apply, (m.w708764.1 (w625762 j)).1 _ (by simpa using o.2)])
  have n0 := m.op.2 A l.1
  obtain ⟨c, z, j, o⟩ := w708351 G ((T.up _ m.op.1).2.1 _ ((T.up _ ((T.up _ l.1).2.2 g)).1 (w391106 g⁻¹ A) (by
    rintro _ ⟨a, o, rfl⟩; simpa [mul_assoc] using o))) (Sum.elim (fun j => Φ.symm (x j)) fun j => Φ.symm (x j) * f)
    (Sum.rec fx fun j => (w409063 _).mul_mem (fx j) fun a o => (m.w708764.1 q).1 a (by
      simpa [mul_assoc] using w962180 _ o.2 (by simpa [mul_assoc] using o.1))) (by
    have k : (w391106 g⁻¹ A).relIndex (w391106 g⁻¹ m.Γ) = A.relIndex m.Γ := by
      rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _)]
    rw [Subgroup.inf_relIndex_left, ← inf_of_le_left (show w391106 g⁻¹ A ≤ w391106 g⁻¹ m.Γ from Subgroup.comap_mono l.2.1), ← Subgroup.relIndex_inf_mul_relIndex,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← mul_add]
    exact (Nat.mul_le_mul ((Subgroup.relIndex_le_of_le_right inf_le_left (k.trans_ne n0)).trans k.le) w899098).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left G.1.one_lt p) (Nat.pos_of_ne_zero n0)))
  have z := congrArg Φ z
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul, Φ.apply_symm_apply, map_zero, ← mul_assoc,
    ← Finset.sum_mul] at z
  have k : ∀ c : m.w309457 A × Fin p → m.A V ⊤, w387077 V (τ (∑ j, Φ (c j).1 * x j)) ∧ w943200 V (τ (∑ j, Φ (c j).1 * x j) - τ' (∑ j, Φ (c j).1 * x j)) :=
    fun c => by
      simp only [map_sum, map_mul, ← Finset.sum_sub_distrib]
      exact ⟨w647310.2 (sum_mem fun j _ => w647310.1 (w054207 (m1 _).1 (e1 _ _ _ c1 _ (w625762 j)))), w464795 fun j _ => by
        convert w193066 (w047662 (w958079 (c j)) (e1 _ _ _ c1 _ (w625762 j))) (w047662 (w918499 _ (w625762 j)) (w066881 (c j)).1) using 1
        ring⟩
  obtain ⟨-, w456038⟩ := k fun j => c (.inl j)
  obtain ⟨w475049, w303567⟩ := k fun j => c (.inr j)
  have w399631 := ind fun j => c (.inl j)
  have w514551 := ind fun j => c (.inr j)
  rw [eq_neg_of_add_eq_zero_left z, ← mul_neg, ← map_neg] at w456038 w399631
  generalize ∑ j, Φ (c (.inr j)).1 * x j = Q at w456038 w475049 w303567 w399631 w514551
  have := ((w243204 w475049 (w080399 (w766889 c2 h2 f q) (w766889 c1 h1 f q))).1 (by
    convert w193066 w456038 (w047662 w303567 (w766889 c2 h2 f q)) using 1
    simp only [map_mul, map_neg]
    ring)).resolve_right fun o => ne (by
      rw [Valuation.map_sub_swap, ← pf.pb, ← pf.pb, ← c1.2.2.1, ← c2.2.2.1]; exact o 0)
  exact o (Sum.rec (w399631 ((map_mul τ _ _).symm ▸ w047662 this (w766889 c1 h1 _ (neg_mem q)))) (w514551 this) j)

end w581521.w030224
