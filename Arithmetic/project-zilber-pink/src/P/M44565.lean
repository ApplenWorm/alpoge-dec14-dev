import P.M24900

set_option autoImplicit false
noncomputable section
namespace w581521.v977017
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

theorem w029969 {O L K : Type} [CommRing O] [IsDomain O] [Field L] [Field K] [Algebra O L] [Algebra O K] [Algebra L K] [IsScalarTower O L K]
    [IsTorsionFree O L] [FiniteDimensional L K] [IsGalois L K] {I : Ideal O} (j : I ≤ Ideal.jacobson ⊥) (b : Basis Gal(K/L) L K)
    (e : ∀ g, b g = g (b 1)) (m : ∀ g h, b g * b h ∈ I • Submodule.span O (Set.range b)) : ∃ W : AddSubgroup (w141995 K),
      (∀ x, x ∈ W ↔ u x - 1 ∈ Submodule.span O (Set.range b)) ∧ (∀ (g : Gal(K/L)) x y, u y = g (u x) → x ∈ W → y ∈ W) ∧
      ∀ x, (∀ (g : Gal(K/L)) y, u y = g (u x) → y - x ∈ W) → ∃ y c, u y = algebraMap L K c ∧ y - x ∈ W := by
  generalize hΛ : Submodule.span O (Set.range b) = Λ at m
  have w221899 : ∀ g, b g ∈ Λ := fun g => hΛ.le (Submodule.subset_span ⟨g, rfl⟩)
  have mu : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ I • Λ := Submodule.mul_le.1 (by
    nth_rw 1 2 [← hΛ]
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    exact m g h)
  have w183657 : ∀ t : Gal(K/L) → K, (∀ g, t g - 1 ∈ Λ) → Λ ≤ Submodule.span O (Set.range fun g => t g * b g) := fun t h =>
    Submodule.le_of_le_smul_of_le_jacobson_bot (hΛ ▸ Submodule.fg_span (Set.finite_range b)) j (hΛ.ge.trans (Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      rw [show b g = t g * b g - (t g - 1) * b g by ring]
      exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨g, rfl⟩)) (Submodule.mem_sup_right (mu _ (h g) _ (w221899 g))))))
  refine ⟨{ carrier := {x | u x - 1 ∈ Λ}
            zero_mem' := show (1 : K) - 1 ∈ Λ from (sub_self (1 : K)).symm ▸ zero_mem Λ
            add_mem' := fun {x y} p q => ?_
            neg_mem' := fun {x} p => ?_ }, fun _ => Iff.rfl, fun g x y q p => ?_, fun x h => ?_⟩
  · rw [Set.mem_setOf, w405770, show u x * u y - 1 = (u x - 1) * (u y - 1) + (u x - 1) + (u y - 1) by ring]
    exact add_mem (add_mem (Submodule.smul_le_right (mu _ p _ q)) p) q
  · obtain ⟨z, q, r⟩ := (Submodule.span_le (p := Λ.map (LinearMap.mulLeft O (u x)))).2
      (by rintro _ ⟨g, rfl⟩; exact ⟨_, w221899 g, rfl⟩) (w183657 _ (fun _ => p) p)
    rw [Set.mem_setOf, ← zero_sub, w606517, div_sub_one (w004220 x), ← neg_sub, show u x - u 0 = u x * z from r.symm, neg_div,
      mul_div_cancel_left₀ _ (w004220 x)]
    exact neg_mem q
  · change u y - 1 ∈ Λ
    rw [q, ← map_one g, ← map_sub]
    exact (Submodule.span_le (p := Λ.comap (g.toLinearMap.restrictScalars O))).2
      (by rintro _ ⟨h, rfl⟩; exact show g (b h) ∈ Λ from ((e (g * h)).trans (congrArg g (e h).symm)) ▸ w221899 (g * h)) (hΛ.ge p)
  have x0 := w004220 x
  have t : ∀ g : Gal(K/L), g (u x) / u x - 1 ∈ Λ := fun g => (w606517 (mk _ ((map_ne_zero g).2 x0)) x) ▸ h g _ rfl
  have le := w183657 _ t
  obtain ⟨c, hc⟩ : ∃ c : Basis Gal(K/L) L K, ⇑c = fun g => g (u x) / u x * b g := ⟨_, coe_basisOfTopLeSpanOfCardEqFinrank _
    (b.span_eq.ge.trans (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact Submodule.span_le_restrictScalars O L _ (le (w221899 g)))))
    (finrank_eq_card_basis b).symm⟩
  rw [← hc] at le
  have w040329 : ∀ g, u x * c g = g (u x * b 1) := fun g => by rw [hc, map_mul, ← e]; field_simp
  have k : algebraMap L K (c.repr 1 1 * Algebra.trace L K (u x * b 1)) / u x - 1 ∈ Λ := by
    rw [map_mul, trace_eq_sum_automorphisms, ← Finset.sum_congr rfl fun g _ => w040329 g, ← Finset.mul_sum, mul_div_assoc,
      mul_div_cancel_left₀ _ x0, ← Algebra.smul_def, Finset.smul_sum]
    nth_rw 2 [← c.sum_repr 1]
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    obtain ⟨r, q⟩ := (c.mem_span_iff_repr_mem O _).1 (le (t g)) g
    have : g (u x) / u x = ∑ h, c.repr 1 h • c (g * h) := by
      rw [div_eq_iff x0, Finset.sum_mul, ← congrArg g (mul_one (u x)), ← congrArg (fun z => g (u x * z)) (c.sum_repr 1),
        Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [mul_smul_comm, map_smul, smul_mul_assoc, mul_comm (c _), w040329, w040329]; rfl
    rw [← sub_smul, show c.repr 1 1 - c.repr 1 g = algebraMap O L r by simp [q, this, Finsupp.single_apply], algebraMap_smul, hc]
    exact Λ.smul_mem r (Set.mem_of_eq_of_mem (by ring) <| add_mem (Submodule.smul_le_right (mu _ (t g) _ (w221899 g))) (w221899 g))
  refine ⟨mk _ fun z => b.ne_zero 1 ?_, _, rfl, (congrArg (· - 1 ∈ Λ) (w606517 _ x)).mpr k⟩
  rw [z, zero_div] at k
  simpa using w183657 _ (fun _ => k) (w221899 1)

variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] (φ : L →+* K) (w : v921748 K) {R : Set (v921748 L)} {k : ℕ}
def v163401 : v921748 L := letI := φ.toAlgebra; w.under (𝓞 L)
omit [NumberField L] [NumberField K] in
def w656176 : w141995 L →+ w141995 K := (Units.map φ.toMonoidHom).toAdditive
theorem w279859 : ∃ e : ℕ, e ≠ 0 ∧ (∀ x, w161593 w (φ x) = w161593 (v163401 φ w) x ^ e) ∧ ∀ x, v121985 w (w656176 φ x) = e * v121985 (v163401 φ w) x := by
  let _ := φ.toAlgebra
  have : w.asIdeal.LiesOver (v163401 φ w).asIdeal := ⟨rfl⟩
  have k := fun x : L => (valuation_liesOver K (v163401 φ w) w x).symm
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ (ne_bot _), k, fun x => v323729.2 ((k (u x)).trans (by
    rw [show valuation L (v163401 φ w) (u x) = _ from v994837, ← exp_nsmul, nsmul_eq_mul, mul_neg]))⟩
theorem w915065 (x : L) : (w161593 w (φ x) < 1 ↔ w161593 (v163401 φ w) x < 1) ∧ (w161593 w (φ x) ≤ 1 ↔ w161593 (v163401 φ w) x ≤ 1) := by
  obtain ⟨e, z, h, -⟩ := w279859 φ w
  rw [h]
  exact ⟨pow_lt_one_iff_of_nonneg zero_le' z, pow_le_one_iff_of_nonneg zero_le' z⟩
theorem w371528 (x : w141995 L) : v121985 w (w656176 φ x) = 0 ↔ v121985 (v163401 φ w) x = 0 := by
  obtain ⟨e, z, -, h⟩ := w279859 φ w
  rw [h, mul_eq_zero, or_iff_right (Int.natCast_ne_zero.2 z)]
theorem w761042 (v : v921748 L) : ∃ w, v163401 φ w = v := by
  let _ := φ.toAlgebra
  have := v.isMaximal
  obtain ⟨Q, p, q⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  exact ⟨⟨Q, p.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext q.over.symm⟩
theorem w850761 (f : R.Finite) : (v163401 φ ⁻¹' R).Finite := (w243900 f 1 0).elim fun x h =>
  (w269440 (w656176 φ x)).hasFiniteSupport.subset fun w m z => one_ne_zero ((h _ m).1.symm.trans ((w371528 φ w x).1 z))
theorem w802611 {x : w141995 L} (h : x ∈ V R k) : w656176 φ x ∈ V (v163401 φ ⁻¹' R) k := fun w m => by
  obtain ⟨e, z, p, -⟩ := w279859 φ w
  rw [show u (w656176 φ x) - 1 = φ (u x - 1) by rw [map_sub, map_one]; rfl, p]
  exact (pow_le_of_le_one zero_le' ((h _ m).le.trans (w780557 k)) z).trans_lt (h _ m)
def w733712 : Prop := (∀ x, w161593 w (φ x) = w161593 (v163401 φ w) x) ∧ ∀ x, v121985 w (w656176 φ x) = v121985 (v163401 φ w) x
variable {φ w} in
theorem w036286 {x : w141995 L} (h : v121985 w (w656176 φ x) = 1) : w733712 φ w := by
  obtain ⟨e, -, p, q⟩ := w279859 φ w
  obtain rfl : e = 1 := Int.natCast_dvd_natCast.1 ⟨_, h.symm.trans (q x)⟩ |> Nat.dvd_one.1
  exact ⟨fun x => (p x).trans (pow_one _), fun x => (q x).trans (one_mul _)⟩
theorem w942729 (f : R.Finite) {ι : Type} [Finite ι] (c : ι → L) : ∃ ρ : L, ρ ≠ 0 ∧ ∀ v ∈ R, w161593 v ρ < 1 ∧ ∀ i, w161593 v (ρ * c i) ≤ 1 := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L)) c
  obtain ⟨x, h⟩ := w243900 f 1 0
  refine ⟨u x * w271445 d.1, mul_ne_zero (w004220 x) (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2), fun v m => ?_⟩
  have : w161593 v (u x) < 1 := (v323729.1 (h v m).1).trans_lt (exp_lt_exp.2 (show (-1 : ℤ) < 0 by omega))
  refine ⟨by rw [map_mul]; exact (mul_le_of_le_one_right' (w554971 _)).trans_lt this, fun i => (e i).elim fun r q => ?_⟩
  rw [mul_assoc, ← q.trans (Algebra.smul_def _ _), map_mul]
  exact mul_le_one' this.le (w554971 r)

variable [Algebra L K] (g : Gal(K/L))
variable (L) in
abbrev w807418 : v921748 K → v921748 L := v163401 (algebraMap L K)
variable (K) in
abbrev up : w141995 L →+ w141995 K := w656176 (algebraMap L K)
abbrev v413562 : w141995 K →+ w141995 K := w656176 (g : K →+* K)
abbrev w398963 : v921748 K → v921748 K := v163401 (g : K →+* K)
variable (L) in
def v558972 : w141995 K →+ w141995 L := (Units.map (Algebra.norm L)).toAdditive
theorem w992461 : w733712 (g : K →+* K) w := (w243900 (Set.finite_singleton w) 1 0).elim fun x h =>
  w036286 (x := v413562 g⁻¹ x) ((congrArg (v121985 w) (w931046 (g.apply_symm_apply _))).trans (h w rfl).1)
theorem w611963 : w807418 L (w398963 g w) = w807418 L w := congrArg (v163401 · w) g.toAlgHom.comp_algebraMap
theorem w485818 (h : Gal(K/L)) : w398963 (g * h) w = w398963 h (w398963 g w) := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
theorem w499298 : w398963 (1 : Gal(K/L)) w = w := HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
variable (L K) in
omit [NumberField L] [NumberField K] in
def w687699 : Gal(K/L) →* AddMonoid.End (w141995 K) :=
  ⟨⟨fun g => v413562 g, AddMonoidHom.ext fun _ => w931046 rfl⟩, fun _ _ => AddMonoidHom.ext fun _ => w931046 rfl⟩
theorem w087463 {y : w141995 K} (h : y ∈ V (w807418 L ⁻¹' R) k) : v413562 g y ∈ V (w807418 L ⁻¹' R) k :=
  w915289 (fun w m => show w807418 L (w398963 g w) ∈ R from (w611963 w g).symm ▸ m) le_rfl (w802611 _ h)
theorem w300715 {y : w141995 K} (h : y ∈ U (w807418 L ⁻¹' R)) : v413562 g y ∈ U (w807418 L ⁻¹' R) := fun w m =>
  ((w992461 w g).2 y).trans (h _ (show w807418 L (w398963 g w) ∈ R from (w611963 w g).symm ▸ m))
variable [IsGalois L K]
theorem w555023 (y : w141995 K) : up K (v558972 L y) = ∑ g : Gal(K/L), v413562 g y := w931046 ((Algebra.norm_eq_prod_automorphisms L (u y)).trans
  ((congrArg Units.val (toMul_sum _ fun g => v413562 g y)).trans (Units.coe_prod _ _)).symm)
theorem w378817 (y : w141995 K) : v121985 w (up K (v558972 L y)) = ∑ g : Gal(K/L), v121985 (w398963 g w) y := by
  rw [w555023, map_sum]; exact Finset.sum_congr rfl fun g _ => (w992461 w g).2 y
theorem v892529 (v : v921748 K) : ∃ y : w141995 K, ∀ w, w807418 L w = w807418 L v → v121985 w (up K (v558972 L y)) = ∑ g : Gal(K/L), if w398963 g w = v then 1 else 0 :=
  (w243900 (w850761 _ (Set.finite_singleton (w807418 L v))) (fun w => if w = v then 1 else 0) 0).imp fun y h w e =>
    (w378817 w y).trans (Finset.sum_congr rfl fun g _ => (h _ ((w611963 w g).trans e)).1)
variable {w} in
theorem w902978 {v : v921748 K} (e : w807418 L w = w807418 L v) : ∃ g : Gal(K/L), w398963 g w = v := by_contra fun n => (v892529 (L := L) v).elim fun y h => by
  have := (w371528 _ v _).2 ((congrArg (v121985 · (v558972 L y)) e).symm.trans
    ((w371528 _ w _).1 ((h w e).trans (Finset.sum_eq_zero fun g _ => if_neg fun z => n ⟨g, z⟩))))
  rw [h v rfl, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at this
  exact one_ne_zero ((if_pos rfl).symm.trans (this 1 (Finset.mem_univ _)))
variable (K) in
theorem v807956 (f : R.Finite) : ∃ (W : AddSubgroup (w141995 K)) (k : ℕ), V (w807418 L ⁻¹' R) k ≤ W ∧ (∀ g : Gal(K/L), ∀ x ∈ W, v413562 g x ∈ W) ∧
    (∀ x, (∀ g : Gal(K/L), v413562 g x - x ∈ W) → ∃ c : w141995 L, up K c - x ∈ W) ∧ W ≤ U (w807418 L ⁻¹' R) := by
  obtain rfl | ⟨v₀, m₀⟩ := R.eq_empty_or_nonempty
  · exact ⟨⊤, 0, le_top, fun _ _ _ => trivial, fun _ _ => ⟨0, trivial⟩, fun _ _ _ => False.elim⟩
  obtain ⟨O, hO⟩ : ∃ O : Subring L, ∀ x, x ∈ O ↔ ∀ v ∈ R, w161593 v x ≤ 1 := ⟨⨅ v ∈ R, (w161593 v).integer, fun x => by
    simp only [Subring.mem_iInf]; rfl⟩
  let n := IsGalois.normalBasis L K
  obtain ⟨ρ, z, h⟩ := w942729 f fun p : Gal(K/L) × Gal(K/L) × Gal(K/L) => n.repr (n p.1 * n p.2.1) p.2.2
  let r : O := ⟨ρ, (hO ρ).2 fun v m => (h v m).1.le⟩
  obtain ⟨b, hb⟩ : ∃ b : Basis Gal(K/L) L K, ∀ g, b g = (ρ * ρ) • n g :=
    ⟨n.isUnitSMul fun _ => (mul_ne_zero z z).isUnit, n.isUnitSMul_apply _⟩
  have mm : ∀ g i, b g * b i ∈ Ideal.span {r} • Submodule.span O (Set.range b) := fun g i => by
      rw [show b g * b i = r • ∑ p, (⟨_, (hO _).2 fun v m => (h v m).2 (g, i, p)⟩ : O) • b p by
        rw [hb, hb, smul_mul_smul_comm, ← n.sum_repr (n g * n i), Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun p _ => by simp only [hb, Subring.smul_def, smul_smul, r, n.sum_repr]; congr 1; ring]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r)
        (sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  obtain ⟨W, w247127, w187560, w850106⟩ := w029969 (I := Ideal.span {r}) ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_jacobson_bot.2 fun y => by
    have o : ∀ v ∈ R, w161593 v (ρ * y + 1) = 1 := fun v m => v863990 _ (by
      rw [add_sub_cancel_right, map_mul]; exact (mul_le_of_le_one_right' ((hO _).1 y.2 v m)).trans_lt (h v m).1)
    exact IsUnit.of_mul_eq_one ⟨(ρ * y + 1)⁻¹, (hO _).2 fun v m => by rw [map_inv₀, o v m, inv_one]⟩ (Subtype.ext (mul_inv_cancel₀
      ((Valuation.ne_zero_iff _).1 ((o v₀ m₀).trans_ne one_ne_zero)))))) b
    (fun g => by rw [hb, hb, Algebra.smul_def, Algebra.smul_def, map_mul g, g.commutes, ← IsGalois.normalBasis_apply]) mm
  obtain ⟨τ, z', h'⟩ := w942729 (w850761 (algebraMap L K) f) b.traceDual
  obtain ⟨k, hk⟩ := v616128 (w850761 (algebraMap L K) f) fun w => w127435 (v := w) z'
  refine ⟨W, k, fun x p => (w247127 x).2 ((b.mem_span_iff_repr_mem O _).2 fun i => ⟨⟨b.repr (u x - 1) i, (hO _).2 fun v m => ?_⟩, rfl⟩),
    fun g x => w187560 g x _ rfl, fun x p => ?_, fun x p w m => ?_⟩
  · obtain ⟨w, rfl⟩ := w761042 (algebraMap L K) v
    rw [← (w915065 _ w _).2, ← b.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply, trace_eq_sum_automorphisms]
    refine Valuation.map_sum_le _ fun g _ => (((w992461 w g).1 _).trans (map_mul _ _ _)).trans_le ?_
    have q : w807418 L (w398963 g w) ∈ R := (w611963 w g).symm ▸ m
    exact (mul_le_mul' ((p _ q).le.trans (hk _ q)) le_rfl).trans ((map_mul _ _ _).ge.trans ((h' _ q).2 i))
  · obtain ⟨y, c, e, q⟩ := w850106 x fun g y e => w931046 (y := v413562 g x) e ▸ p g
    exact ⟨mk c fun z => w004220 y (by rw [e, z, map_zero]), (congrArg (· - x ∈ W) (w931046 (x := y) (y := up K (mk c _)) e)).mp q⟩
  obtain ⟨g, hg⟩ := Finite.exists_max fun g => w161593 w (b g)
  have w456038 : ∀ z ∈ Submodule.span O (Set.range b), w161593 w z ≤ w161593 w (b g) := fun z q => by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun i e => e ▸ hg i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
    | smul a z _ q =>
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((w915065 (algebraMap L K) w a.1).2.2 ((hO _).1 a.2 _ m))).trans q
  have w475049 : ∀ y ∈ W, -v121985 w y ≤ 0 := fun y q => exp_le_exp.1 (v994837.ge.trans (by
    rw [← sub_add_cancel (u y) 1]
    exact Valuation.map_add_le _ ((w456038 _ ((w247127 y).1 q)).trans ((mul_le_iff_le_one_right (zero_lt_iff.2 (w127435 (b.ne_zero g)))).1
      ((map_mul _ _ _).ge.trans (w456038 _ (Submodule.smul_le_right (mm g g)))))) (map_one _).le))
  have := w475049 _ (neg_mem p)
  rw [map_neg] at this
  linarith [w475049 x p]

end w581521.v977017
