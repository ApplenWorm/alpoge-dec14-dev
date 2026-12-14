module
public import P.M13135

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace w461327.A
noncomputable section
variable {O : ValuationSubring ℂ} {a b : ℂ} {θ c F G : w196953 → ℂ} {P Q : w196953}

theorem v558972 (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [O.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans_lt hb
theorem w204465 (ha : a ∉ O.nonunits) (hb : b ∉ O.nonunits) : a * b ∉ O.nonunits := by
  rw [O.mem_nonunits_iff, not_lt] at ha hb ⊢
  rw [map_mul]; exact one_le_mul ha hb
theorem v056575 : (1 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff]
theorem w615437 (ha : a ∉ O.nonunits) : a ≠ 0 ∧ a⁻¹ ∈ O := by rwa [O.mem_nonunits_iff_or, not_or, not_not] at ha
theorem w916319 (ha : a ∉ O.nonunits) (hb : b - a ∈ O.nonunits) : b ∉ O.nonunits :=
  fun h => ha (by simpa using sub_mem h hb)
theorem w871141 (ha : a ∈ O) (hb : b - a ∈ O.nonunits) : b ∈ O := by simpa using add_mem (O.nonunits_subset hb) ha

theorem w630204 {ι κ : Type} [Finite ι] [Fintype κ] (d : ι → κ → ℂ) (h1 : ∀ i a, d i a ∈ O)
    (h2 : ∀ i, ∃ a, d i a ∉ O.nonunits) : ∃ u : κ → ℂ, (∀ a, u a ∈ O) ∧ ∀ i, ∑ a, u a * d i a ∉ O.nonunits := by
  have w744206 : ∀ x : O, IsLocalRing.residue O x = 0 ↔ (x : ℂ) ∈ O.nonunits := fun x =>
    (IsLocalRing.residue_eq_zero_iff x).trans O.coe_mem_nonunits_iff.symm
  have : Infinite (IsLocalRing.ResidueField O) := ⟨fun fin => by
    have := Fintype.ofFinite (IsLocalRing.ResidueField O)
    have l : 1 < Fintype.card (IsLocalRing.ResidueField O) := Fintype.one_lt_card
    have e := FiniteField.pow_card (K := IsLocalRing.ResidueField O)
    generalize Fintype.card (IsLocalRing.ResidueField O) = n at l e
    have dg : (X + C 1 : ℂ[X]).degree < n := by rw [degree_X_add_C]; exact_mod_cast l
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ n - (X + C 1) : ℂ[X]) (by
      rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]; exact_mod_cast (by omega))
    have m := w506504 (O := O) (monic_X_pow_sub dg) (fun i => by
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C]
      refine sub_mem ?_ (add_mem ?_ ?_) <;> split_ifs <;> simp) hz
    have q : (⟨z, m⟩ : O) ^ n = ⟨z, m⟩ + 1 := Subtype.ext (by simpa [sub_eq_zero] using hz)
    have := congrArg (IsLocalRing.residue O) q
    rw [map_pow, e, map_add, map_one] at this
    simp at this⟩
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => Fintype.linearCombination (IsLocalRing.ResidueField O) fun a => IsLocalRing.residue O ⟨_, h1 i a⟩)
    fun i => let ⟨a, h⟩ := h2 i; ⟨Pi.single a 1, by simpa using mt (w744206 ⟨_, h1 i a⟩).1 h⟩
  choose u hu using fun a => IsLocalRing.residue_surjective (x a)
  refine ⟨fun a => u a, fun a => (u a).2, fun i h => hx i ?_⟩
  have := (w744206 (∑ a, u a * ⟨_, h1 i a⟩)).2 (by simpa using h)
  simpa [hu, Fintype.linearCombination_apply] using this

theorem w740787 (h : F ∈ w682062 O θ) (h4 : P.c₄ ∈ O) (ht : θ P ∈ O) : F P ∈ O := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [h, h4, w103971 two_ne_zero (by rw [← w014286, w309507]; exact sub_mem (pow_mem h4 3) (ofNat_mem O 1728)), ht]
  | zero => exact zero_mem _
  | one => exact one_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | neg _ _ a => exact neg_mem a
  | mul _ _ _ _ a b => exact mul_mem a b

variable (O θ c P Q) in
def w385141 (F : w196953 → ℂ) : Prop := ∃ G ∈ w682062 O θ, ∃ F' ∈ w682062 O θ, G P ∉ O.nonunits ∧ ∀ R, w161820 R → G R * F R = (c R - c Q) * F' R
theorem w385141.v248192 {F₁ F₂ A₁ A₂ : w196953 → ℂ} (h₁ : w385141 O θ c P Q F₁) (h₂ : w385141 O θ c P Q F₂) (a₁ : A₁ ∈ w682062 O θ)
    (a₂ : A₂ ∈ w682062 O θ) (g : G ∈ w682062 O θ) (u : G P ∉ O.nonunits)
    (e : ∀ R, w161820 R → G R * F R = A₁ R * F₁ R + A₂ R * F₂ R) : w385141 O θ c P Q F := by
  obtain ⟨G₁, p1, H₁, p2, w042049, w182631⟩ := h₁
  obtain ⟨G₂, w087246, H₂, w105579, w358612, w862949⟩ := h₂
  refine ⟨G₁ * G₂ * G, mul_mem (mul_mem p1 w087246) g, A₁ * G₂ * H₁ + A₂ * G₁ * H₂,
    add_mem (mul_mem (mul_mem a₁ w087246) p2) (mul_mem (mul_mem a₂ p1) w105579), w204465 (w204465 w042049 w358612) u, fun R r => ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply]
  linear_combination G₁ R * G₂ R * e R r + A₁ R * G₂ R * w182631 R r + A₂ R * G₁ R * w862949 R r
theorem w131771 (e : ∀ R, F R = 0) : w385141 O θ c P Q F := ⟨1, one_mem _, 0, zero_mem _, v056575, by simp [e]⟩
theorem w665156 {θ' : w196953 → ℂ} (l : w682062 O θ' ≤ w682062 O θ) (w490815 : Q.c₄ ∈ O) (w326395 : θ Q ∈ O)
    (h4 : w385141 O θ c P Q fun R => R.c₄ - Q.c₄) (w911673 : w385141 O θ c P Q fun R => R.c₆ - Q.c₆)
    (ht : w385141 O θ c P Q fun R => θ' R - θ' Q) (h : F ∈ w682062 O θ') : w385141 O θ c P Q fun R => F R - F Q := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [w131771 (by simp), h4, w911673, ht]
  | zero => exact w131771 (by simp)
  | one => exact w131771 (by simp)
  | add _ _ _ _ a b => exact a.v248192 b (one_mem _) (one_mem _) (one_mem _) v056575 fun R _ => by simp; ring
  | neg _ _ a => exact a.v248192 a (neg_mem (one_mem _)) (zero_mem _) (one_mem _) v056575 fun R _ => by simp; ring
  | mul _ _ p q a b => exact a.v248192 b (w780066 (w740787 (l q) w490815 w326395)) (l p) (one_mem _) v056575 fun R _ => by simp; ring

theorem w258714 (T : Finset w196953) (l : w196953 → Filter w196953) (ne : ∀ Q, (l Q).NeBot) (hc : c ∈ w682062 O θ)
    (w130284 : ∀ F ∈ w682062 O θ, ∀ Q, Tendsto F (l Q) (𝓝 (F Q))) (ev : ∀ Q ∈ T, ∀ᶠ R in l Q, w161820 R ∧ c R ≠ c Q)
    (inj : Set.InjOn c T) (w269440 : ∀ Q ∈ T, ∀ F ∈ w682062 O θ, w385141 O θ c P Q fun R => F R - F Q) (k : ℕ) :
    ∀ n : w196953 → ℕ, ∑ Q ∈ T, n Q = k → ∀ F ∈ w682062 O θ, (∀ Q ∈ T, F =O[l Q] fun R => (c R - c Q) ^ n Q) →
      ∃ G ∈ w682062 O θ, ∃ F' ∈ w682062 O θ, G P ∉ O.nonunits ∧
        ∀ R, w161820 R → G R * F R = (∏ Q ∈ T, (c R - c Q) ^ n Q) * F' R := by
  induction k with
  | zero =>
    refine fun n h F m _ => ⟨1, one_mem _, F, m, v056575, fun R _ => ?_⟩
    rw [Finset.prod_eq_one fun Q q => by rw [Finset.sum_eq_zero_iff.1 h Q q, pow_zero]]; rfl
  | succ k ih =>
    intro n h F m o
    obtain ⟨Q, q, n0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne k.succ_ne_zero)
    obtain ⟨n, rfl⟩ : ∃ n' : w196953 → ℕ, n = fun R => n' R + if R = Q then 1 else 0 :=
      ⟨fun R => n R - if R = Q then 1 else 0, funext fun R => by beta_reduce; split_ifs with e <;> subst_vars <;> omega⟩
    have := ne Q
    have z : F Q = 0 := tendsto_nhds_unique (w130284 F m Q) ((o Q q).trans_tendsto (by
      simpa using ((w130284 c hc Q).sub_const (c Q)).pow (n Q + 1)))
    obtain ⟨G, g1, H, g2, w731638, w969539⟩ := w269440 Q q F m
    simp only [z, sub_zero] at w969539
    obtain ⟨G', p1, H', p2, w042049, w182631⟩ := ih n (by simpa [Finset.sum_add_distrib, q] using h) H g2 fun Q' q' => by
      have b := (((w130284 G g1 Q').isBigO_one ℂ).mul (o Q' q'))
      by_cases e : Q' = Q
      · subst e
        refine (b.mul (isBigO_refl (fun R => (c R - c Q')⁻¹) _)).congr' ?_ ?_ <;> filter_upwards [ev Q' q'] with R r <;>
          have := sub_ne_zero.2 r.2
        · rw [w969539 R r.1]; field_simp
        · rw [if_pos rfl]; field_simp; ring
      · have n1 : c Q' - c Q ≠ 0 := sub_ne_zero.2 fun k => e (inj q' q k)
        have t := (w130284 c hc Q').sub_const (c Q)
        refine (b.mul ((t.inv₀ n1).isBigO_one ℂ)).congr' ?_ (.of_forall fun R => by simp [e])
        filter_upwards [ev Q' q', t.eventually_ne n1] with R r k
        rw [w969539 R r.1]; field_simp
    refine ⟨G' * G, mul_mem p1 g1, H', p2, w204465 w042049 w731638, fun R r => ?_⟩
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', if_pos q, Pi.mul_apply]
    linear_combination G' R * w969539 R r + (c R - c Q) * w182631 R r

def w667821 (Q : w196953) (τ : ℍ) : w196953 := ⟨τ, Q.u * (w062041 τ / w062041 Q.τ) ^ ((6 : ℕ) : ℂ)⁻¹, by
  rw [mul_pow, Complex.cpow_nat_inv_pow _ (by norm_num), Q.w739387, mul_div_cancel₀ _ (w803799 _)]⟩
theorem w567451 {N k : ℕ} [Fact (1 < N)] (h : Hom O N k F) (Q : w196953) :
    Tendsto F (map (w667821 Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  obtain ⟨_, ⟨f, A, φ, a, b⟩, rfl⟩ := h
  have d : Continuous w062041 := by
    rw [funext w717956]; exact continuous_const.mul CuspForm.discriminant.holo'.continuous
  have e : Tendsto (fun τ => (w667821 Q τ).u) (𝓝 Q.τ) (𝓝 Q.u) := by
    have := (((d.tendsto Q.τ).div_const (w062041 Q.τ)).cpow (tendsto_const_nhds (x := ((6 : ℕ) : ℂ)⁻¹))
      (by simp [w803799])).const_mul Q.u
    rwa [div_self (w803799 _), Complex.one_cpow, mul_one] at this
  rw [tendsto_map'_iff]
  simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, b, v204373]
  exact (((a.w634477 (zero_lt_one.trans Fact.out)).continuous.tendsto _).mul
    ((tendsto_const_nhds.div e (w714672 Q)).pow k)).mono_left nhdsWithin_le_nhds
theorem w341494 {N k : ℕ} [Fact (1 < N)] (t : Hom O N k θ) (h : F ∈ w682062 O θ) (Q : w196953) :
    Tendsto F (map (w667821 Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [tendsto_const_nhds, w567451 (O := O) (N := N) w869207 Q, w567451 (O := O) (N := N) w293610 Q, w567451 t Q]
  | zero => exact tendsto_const_nhds
  | one => exact tendsto_const_nhds
  | add _ _ _ _ a b => exact a.add b
  | neg _ _ a => exact a.neg
  | mul _ _ _ _ a b => exact a.mul b

theorem w960752 (h : w192991 Q.τ) : w161820 Q := by
  have k : Nat.card {g : SL(2, ℤ) // g • Q.τ = Q.τ} ≤ Nat.card ({1, -1} : Set SL(2, ℤ)) := by
    refine Nat.card_mono (s := {g : SL(2, ℤ) | g • Q.τ = Q.τ}) (Set.toFinite _) fun g e => ?_
    obtain ⟨k, hk⟩ := h g.1 ⟨by simp, by
      have := congrArg UpperHalfPlane.coe (show g • Q.τ = Q.τ from e)
      have a := w260034 g Q
      rw [coe_specialLinearGroup_apply, div_eq_iff (by simpa [v752461.w071800] using a)] at this
      simpa [mul_comm] using this⟩
    have d := g.2
    rw [hk, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at d
    rcases d with rfl | rfl
    exacts [.inl (Subtype.ext (by simpa using hk)), .inr (Subtype.ext (by simpa using hk))]
  rw [w793698.2.2.2.2.2, Nat.card_coe_set_eq] at k
  have := k.trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at this
  split_ifs at this with a b
  · omega
  · omega
  exact ⟨fun e => a (by rw [w309507, e]; simp), fun e => b (sub_eq_zero.1 (by rw [w014286, e]; simp))⟩

theorem w871582 {f : ℍ → ℂ} (hf : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f) (g : w161820 Q) :
    (∀ᶠ τ in 𝓝[≠] Q.τ, w949631 τ ≠ w949631 Q.τ) ∧
      ∀ m : ℕ, m ≤ v121985 f Q.τ → f =O[𝓝[≠] Q.τ] fun τ => (w949631 τ - w949631 Q.τ) ^ m := by
  have w464246 : ∀ f : ℍ → ℂ, MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f →
      AnalyticAt ℂ (fun z => f (ofComplex z)) Q.τ := fun f h =>
    (UpperHalfPlane.mdifferentiable_iff.1 h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds Q.τ.2)
  have t : Tendsto UpperHalfPlane.coe (𝓝[≠] Q.τ) (𝓝 Q.τ) :=
    (UpperHalfPlane.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
  have o := w793698.2.1 Q.τ
  rw [if_neg (by rw [w309507]; exact pow_ne_zero _ g.1), if_neg fun e => pow_ne_zero 2 g.2 (by rw [← w014286, e, sub_self])] at o
  obtain ⟨h, h1, h2, h3⟩ := (((w464246 _ w793698.2.2.2.2.1.choose_spec.2.1).sub analyticAt_const).analyticOrderAt_eq_natCast
    (n := 1)).1 o
  replace h3 := t.eventually h3
  simp only [Pi.sub_apply, ofComplex_apply, pow_one, smul_eq_mul] at h3
  have h4 := h1.continuousAt.tendsto.comp t
  refine ⟨?_, fun m l => ?_⟩
  · filter_upwards [h3, h4.eventually_ne h2, self_mem_nhdsWithin] with τ a b c
    exact sub_ne_zero.1 (a ▸ mul_ne_zero (sub_ne_zero.2 (mt UpperHalfPlane.ext c)) b)
  obtain ⟨k, w456038, w475049⟩ := (natCast_le_analyticOrderAt (w464246 f hf)).1 l
  replace w475049 := t.eventually w475049
  simp only [ofComplex_apply, smul_eq_mul] at w475049
  refine ((isBigO_refl (fun τ => (w949631 τ - w949631 Q.τ) ^ m) _).mul
    (((w456038.continuousAt.tendsto.comp t).div (h4.pow m) (pow_ne_zero _ h2)).isBigO_one ℂ)).congr' ?_ (by simp)
  filter_upwards [h3, h4.eventually_ne h2, w475049] with τ a b c
  simp only [Function.comp, Pi.div_apply] at b ⊢
  rw [a, c, mul_pow]; field_simp
end
end w461327.A
