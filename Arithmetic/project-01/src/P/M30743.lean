import P.M19926
import P.M78117
import P.M77715
set_option autoImplicit false

namespace w740347.w196953.N
open MvPolynomial IntermediateField Set Function Submodule w955610 Filter Matrix
noncomputable section
variable {Ω R L : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L]
theorem w795022 {ι : Type} [Fintype ι] (ψ : R →+* L) (O : ValuationSubring L) (s : ι → R) :
    ∃ e, w874281 (O.comap ψ) s = (O.comap ψ).valuation e ∧ ∀ c, O.valuation (c * ψ e) ≤ w874281 O (c • (ψ ∘ s)) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by rw [map_zero]; exact le_antisymm (w471735 isEmptyElim) zero_le', fun c => by simp⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (O.comap ψ).valuation (s i)
  exact ⟨s i, e, fun c => w198960 (x := c • (ψ ∘ s)) i⟩
theorem move {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] (ψ : R →+* L) (O : ValuationSubring L) {b : ι → R} {X : ι' → ι'' → R}
    {g : R} {s k w : ℕ} (h : (O.comap ψ).valuation g ^ s < max 1 (w874281 (O.comap ψ) b) ^ k * ∏ i, w874281 (O.comap ψ) (X i) ^ w) {c : ι' → L}
    (z : ∀ i, c i ≠ 0) : O.valuation (ψ g * ∏ i, c i ^ w) ^ s < max 1 (w874281 O (ψ ∘ b)) ^ k * ∏ i, w874281 O (c i ^ s • (ψ ∘ X i)) ^ w := by
  choose e p q using fun i => w795022 ψ O (X i)
  obtain ⟨d, u, v⟩ : ∃ d, max 1 (w874281 (O.comap ψ) b) = (O.comap ψ).valuation d ∧ O.valuation (ψ d) ≤ max 1 (w874281 O (ψ ∘ b)) := by
    obtain ⟨d, u, v⟩ := w795022 ψ O b
    rcases max_choice 1 (w874281 (O.comap ψ) b) with t | t
    · exact ⟨1, by rw [t, map_one], by rw [map_one, map_one]; exact le_max_left _ _⟩
    · exact ⟨d, t.trans u, le_max_of_le_right (by simpa using v 1)⟩
  simp only [p, u, ← map_pow, ← map_prod, ← map_mul, v387518] at h
  rw [map_mul, mul_pow, ← map_pow _ (ψ g), ← map_pow ψ]
  refine (mul_lt_mul_of_pos_right h (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ =>
    pow_ne_zero _ (z i)))) s)).trans_le ?_
  simp only [map_mul, map_pow, map_prod, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine mul_le_mul' (pow_le_pow_left' v k) (Finset.prod_le_prod' fun i _ => le_trans (le_of_eq ?_) (pow_le_pow_left' (q i (c i ^ s)) w))
  rw [map_mul, map_pow, mul_pow, mul_comm, pow_right_comm]
variable [w682062 Ω] {Φ : w889322 ℚ Ω} {ℓ : Fin (Φ.κ + 1) → w387038 Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem w529002 (f : R →ₐ[Ω] L) (c : L) (ν : ℕ) : (v987712 Φ.F)^[ν] (c • (f ∘ x)) = c ^ Φ.δ ^ ν • (f ∘ (v987712 Φ.F)^[ν] x) := by
  induction ν with
  | zero => rw [pow_zero, pow_one]; rfl
  | succ ν ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, pow_succ Φ.δ, pow_mul]
    exact _root_.funext fun j => (w387345 (Φ.w169362 j) _ _).trans (congrArg _ (w468006 f _ _))
theorem w406037 (z : w430761 Φ.I x) (ν : ℕ) : w430761 Φ.I ((v987712 Φ.F)^[ν] x) ∧ span Ω (range ((v987712 Φ.F)^[ν] x)) ≤ span Ω (range x) ^ Φ.δ ^ ν ∧
    ∀ O : ValuationSubring R, (∀ c : ℚ, algebraMap Ω R (algebraMap ℚ Ω c) ∈ O) → (∀ i, algebraMap Ω R (Φ.b i) ∈ O) →
      w874281 O ((v987712 Φ.F)^[ν] x) = w874281 O x ^ Φ.δ ^ ν := by
  induction ν with
  | zero => exact ⟨z, (pow_one _).ge, fun _ _ _ => (pow_one _).symm⟩
  | succ ν ih =>
    rw [iterate_succ_apply', pow_succ Φ.δ, pow_mul]
    exact ⟨w228591 ih.1, span_le.2 (range_subset_iff.2 fun j => pow_le_pow_left' ih.2.1 _ (w234702 _ j)),
      fun O a b => by rw [Φ.w455305 R O _ a b ih.1, ih.2.2 O a b, pow_mul]⟩
theorem w892023.v179057 (g : w892023 Φ ℓ x) (U : Fin 2 → Submodule Ω R) {Δ : R} {e : ℕ} (z : Δ ≠ 0) (o : 1 ∈ U 0) (u : U 1 = span Ω (range x) * U 0)
    (d : ∀ a ∈ U 0, Δ * a ∈ span Ω (range x) ^ e) : ∃ (A : v393366 Φ.I) (G : ∀ a, Fin (A.r a) → R),
      ∀ a, span Ω (range (G a)) = U a ∧ ∀ j, aeval x (A.P a j) = Δ * G a j := by
  have d0 : ∀ a ∈ U 0, Δ * a ∈ span Ω (range x) ^ (e + 1) := fun a m => pow_le_pow_right' g.v122109 (Nat.le_succ e) (d a m)
  have d1 : ∀ i : Fin 2, ∀ a ∈ U i, Δ * a ∈ span Ω (range x) ^ (e + 1 + i) := Fin.forall_fin_two.2 ⟨d0, fun a m =>
    (mul_le (P := (span Ω (range x) ^ (e + 1 + 1)).comap (LinearMap.mulLeft Ω Δ))).2 (fun v p w q => by
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_left_comm, pow_succ']
      exact mul_mem_mul p (d0 w q)) (u.le m)⟩
  have i : Injective (LinearMap.mulLeft Ω Δ) := mul_right_injective₀ z
  have : ∀ a, Module.Finite Ω (span Ω (U a : Set R)) := fun a => by
    have := Module.Finite.of_fg ((fg_span (R := Ω) (finite_range x)).pow (e + 1 + a))
    rw [span_eq]
    exact .of_injective ((LinearMap.mulLeft Ω Δ).restrict (d1 a)) fun v w t => Subtype.ext (i (congrArg Subtype.val t))
  choose G m s l using fun a => exists_fun_fin_finrank_span_eq Ω (U a : Set R)
  replace s := fun a => (s a).trans (span_eq _)
  choose P p q using fun a j => w675248.1 (d1 a _ (m a j))
  have w043532 := fun r : Fin (Φ.M + 1) × _ => add_comm 1 _ ▸ (isHomogeneous_X Ω r.1).mul (p 0 r.2)
  refine ⟨⟨e, _, P, p, fun a => .of_comp (Ideal.Quotient.liftₐ Φ.I (aeval x) g.w951349.1).toLinearMap (by
    convert (l a).map' _ (LinearMap.ker_eq_bot.2 i) using 1
    exact _root_.funext (q a)), le_antisymm (w468190 (fun P => g.ker P _) (p 1) w043532 fun j => ?_) (w468190 (fun P => g.ker P _) w043532 (p 1) fun r => ?_),
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, subset_span o⟩, fun t => one_ne_zero (congrArg Subtype.val t)⟩⟩, G, fun a => ⟨s a, q a⟩⟩
  · have t := (u.trans ((congrArg (span Ω (range x) * ·) (s 0).symm).trans (span_mul_span _ _ _))).le (m 1 j)
    rw [q]
    refine (span_le (p := (span Ω _).comap (LinearMap.mulLeft Ω Δ))).2 ?_ t
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact subset_span ⟨(i, k), by simp only [map_mul, aeval_X, q]; exact mul_left_comm _ _ _⟩
  · rw [map_mul, aeval_X, q, mul_left_comm]
    refine (span_le (p := (span Ω _).comap (LinearMap.mulLeft Ω Δ))).2 ?_ ((s 1).ge (u.ge (mul_mem_mul (subset_span ⟨_, rfl⟩) (m 0 _))))
    rintro _ ⟨k, rfl⟩
    exact subset_span ⟨k, q 1 k⟩
theorem w892023.w715738 (g : w892023 Φ ℓ x) {m : ℕ} {w : Fin m → Fin (Φ.M + 1) → L} (h : v658437 Φ.I Φ.κ w) :
    ∃ (c : Fin m → adjoin Ω (range (uncurry w))) (z : Fin m → _ → _), (∀ i, c i ≠ 0 ∧ w i = (adjoin Ω (range (uncurry w))).val ∘ (c i • z i)) ∧
      w997872 Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤ := by
  refine g.w408590.v777704 Φ.pos (fun i => ⟨h.1 i, ?_⟩) ?_
  · have := h.2 {i}
    rwa [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = w k j} = range (w i) from Set.ext fun a => by
      simp [eq_comm]] at this
  · have := h.2 Finset.univ
    rwa [Finset.card_fin, show {a | ∃ k ∈ Finset.univ, ∃ j, a = w k j} = range (uncurry w) from Set.ext fun a => by simp [eq_comm]] at this

theorem w659359 (fx : w935359) (mv : w042696) (nu : w435170) (w627172 : w618294) : w579552 := by
  intro fin w407692 Ω _ _ Φ
  have : w682062 Ω := { fg := Φ.top ▸ IntermediateField.fg_adjoin_of_finite (finite_range _), reg := Φ.reg }
  obtain ⟨R, _, _, ℓ, x, g⟩ := w358310 Φ
  have := w510753 g.top g.v675756
  obtain ⟨q, t, ht, w320200⟩ : ∃ q, ∃ t : Fin q → Ω, IsTranscendenceBasis ℚ t ∧ range t ⊆ range Φ.b := by
    have := w735673 (Algebra.adjoin ℚ (range Φ.b)) Φ.top (w237661 _)
    obtain ⟨s, a, b⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (range Φ.b)
    have := ((finite_range _).subset a).fintype
    exact ⟨_, _, (isTranscendenceBasis_equiv (Fintype.equivFin s).symm).2 b, range_subset_iff.2 fun i => a (Subtype.coe_prop _)⟩
  obtain ⟨Y, _, _, _, _, y, hy, ty⟩ : ∃ (Y : Type) (_ : Field Y) (_ : Algebra Ω Y) (_ : Algebra Y R) (_ : IsScalarTower Ω Y R)
      (y : Fin Φ.κ → Y), algebraMap Y R ∘ y = w580876 ℓ x ∧ adjoin Ω (range y) = ⊤ := ⟨_, _, _, _, inferInstance, w333897 Ω (w580876 ℓ x)⟩
  have := w510753 ty fun c h => by
    obtain ⟨d, e⟩ := IntermediateField.mem_bot.1 (g.v675756 _ (h.algebraMap (A := R)))
    exact IntermediateField.mem_bot.2 ⟨d, (algebraMap Y R).injective ((IsScalarTower.algebraMap_apply Ω Y R d).symm.trans e)⟩
  obtain ⟨c, d, D, S, ok, rfl, rfl, rfl⟩ := g.sd fx nu w627172 ht hy ty
  obtain ⟨a, n, e, w085608, f1, em⟩ := fin _ Ω Y R S ok
  obtain ⟨Δ, -, z, del⟩ := w085608.del
  have o : ∀ a, 1 ∈ S.E n a := fun a => S.w225458 (one_le.1 (one_le_pow_of_one_le' g.v122109 _))
  obtain ⟨A, G, hA⟩ := g.v179057 (fun i => S.E n (a + i)) z (o _) em del
  refine ⟨A, _, q + 1, Φ.b, fun i => a + i, fun i m ν => ?_⟩
  by_cases ex : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (z : Fin m → _ → K), w997872 Φ.I ℓ Ω z ∧ adjoin Ω (range (uncurry z)) = ⊤
  swap
  · exact ⟨1, by simp, fun L _ _ _ _ _ _ _ w _ h _ => let ⟨_, z, _, p⟩ := g.w715738 h; absurd ⟨_, _, _, z, p⟩ ex⟩
  obtain ⟨K, _, _, w, p, w731930⟩ := ex
  have := w510753 w731930 fun c => g.w408590.v675756 p w731930
  choose ι hι using fun i => g.hom (p.1 i) (p.v122109 i)
  obtain ⟨-, w399631, w514551⟩ := w406037 g.w951349.1 ν
  have s0 : 0 < Φ.δ ^ ν := pow_pos (by have := Φ.two; omega) ν
  obtain ⟨k, hk⟩ := (nu Ω R _ _ S.x _ _ s0 (fun O o => (w514551 O (fun _ => o _) fun _ => o _).ge) fun j => w399631 (subset_span ⟨j, rfl⟩)).exists
  obtain ⟨E, fr⟩ := (fx K _ (S.Z ι) w682062.fg (by
    convert v042171 ht (p.2.isTranscendenceBasis_iff_isAlgebraic.2 (g.w408590.v784864 p.1 w731930)) using 1
    exact _root_.funext (Sum.rec (fun _ => rfl) fun r => show ι r.1 (algebraMap Y R (S.y r.2)) = w580876 ℓ (w r.1) r.2 by
      rw [← hι, w338570, ← hy]; rfl))).1
  obtain ⟨M, sp, hM⟩ := w407692 _ (a + i) n e Ω Y R S ok ((Fin.forall_fin_two (p := fun i : Fin 2 => S.v359527 (a + i) n e)).2 ⟨w085608, f1⟩ i) K m ι _
    ((v987712 Φ.F)^[ν] S.x) _ k _ Φ.b ⟨E, fr⟩ s0 (le_antisymm (by rw [pow_add]; exact mul_le_mul_left w399631 _) hk) w320200
    fun O o b => (w514551 O (fun c => IsScalarTower.algebraMap_apply ℚ Ω R c ▸ o c) b).ge
  have ne : M.Nonempty := nonempty_iff_ne_empty.2 fun t => by
    have : 1 ≤ span Ω M := sp.symm ▸ Finset.one_le_prod' fun r _ => Submodule.one_le.2 (Submodule.mem_map.2 ⟨1, o _, map_one (ι r)⟩)
    rw [t, span_empty, Submodule.one_le, Submodule.mem_bot] at this
    exact one_ne_zero this
  obtain ⟨C, C0, hC⟩ := w554289 (Ω := Ω) (fun J : Fin m → Fin (A.r i) => ∏ r, ι r (G i (J r))) ne (by rw [sp, ← w970647, (hA i).1])
  refine ⟨C, C0, fun L _ _ _ _ n' D' y' v cr h hy' => ?_⟩
  obtain ⟨u, w', hu, p', w035625⟩ := g.w715738 h
  generalize adjoin Ω (range (uncurry v)) = F at u w' hu p' w035625 hy' ⊢
  obtain ⟨ψ, hψ⟩ := w468310 w731930 (g.w408590.w805378 p p')
  have ev : ∀ r, v r = (u r : L) • ((F.val.comp ψ).comp (ι r) ∘ S.x) := fun r => (hu r).2.trans (_root_.funext fun j =>
    congrArg (fun a : F => (u r : L) * a) ((hψ (r, j)).symm.trans (congrArg ψ (congrFun (hι r) j).symm)))
  have sj : ∀ b : F, ∃ c, ψ c = b := fun b => (adjoin_le_iff (T := ψ.fieldRange)).2 (range_subset_iff.2 fun s => ⟨_, hψ s⟩)
    (w035625.ge (IntermediateField.mem_top (x := b)))
  obtain ⟨j, w271445, hj⟩ := mv K L _ (F.val.comp ψ).toRingHom _ E n' D' y' fr cr fun r =>
    (sj ⟨y' r, hy' r⟩).imp fun _ e => congrArg Subtype.val e
  have w450000 : (∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ =>
    mul_ne_zero (pow_ne_zero _ (hu r).1) ((map_ne_zero _).2 ((map_ne_zero _).2 z))
  refine ⟨F.val ((ψ j * ∏ r, u r ^ (a + i)) / ∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)), by rw [coe_val]; exact SetLike.coe_mem _,
    (map_ne_zero _).2 (div_ne_zero
    (mul_ne_zero ((map_ne_zero _).2 w271445) (Finset.prod_ne_zero_iff.2 fun r _ => pow_ne_zero _ (hu r).1)) w450000), fun J O U w085426 => ?_⟩
  obtain ⟨w702372, u', r', E', fr', w269440, le⟩ := hj O U w085426
  have key := move _ O (hM _ (hC J) _ u' r' E' fr' w269440) (c := fun r => (u r : L)) fun r t => (hu r).1 (Subtype.ext t)
  have e1 : (C.map (algebraMap Ω L) *ᵥ w401430 (A.P i) v) J =
      F.val ((∏ r, u r ^ (A.e + 1 + i) * ψ (ι r Δ)) * ψ (∑ J', C J J' • ∏ r, ι r (G i (J' r)))) := by
    simp only [mulVec, dotProduct, w401430, ev, w387345 (A.hom i _), w468006, (hA i).2, map_sum, map_prod, map_mul, map_pow, Finset.mul_sum,
      Algebra.smul_def (C J _), AlgHom.commutes, Finset.prod_mul_distrib, map_apply, AlgHom.comp_apply]
    exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).trans ((congrArg _ (mul_left_comm _ _ _)).trans (mul_assoc _ _ _).symm)
  generalize ∑ J', C J J' • ∏ r, ι r (G i (J' r)) = γ at key e1
  have e2 := fun r => (congrArg (v987712 Φ.F)^[ν] (ev r)).trans (w529002 _ _ ν)
  beta_reduce
  simp only [e2]
  rw [e1, ← map_mul, ← mul_assoc, div_mul_cancel₀ _ w450000, show algebraMap Ω L ∘ Φ.b = (F.val.comp ψ).toRingHom ∘ algebraMap Ω K ∘ Φ.b from
    _root_.funext fun s => ((F.val.comp ψ).commutes _).symm]
  refine lt_of_le_of_lt ((pow_le_pow_left' ?_ _).trans_eq (mul_pow _ _ _)) (mul_lt_mul_of_pos_left key
    (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 w702372)) _))
  refine le_trans (le_of_eq ?_) ((mul_le_mul_left le (O.valuation (F.val (ψ γ) * ∏ r, (u r : L) ^ (a + i)))).trans_eq ?_) <;>
    simp only [← map_mul O.valuation] <;> congr 1 <;> simp <;> ring
end
end w740347.w196953.N
theorem w740347.w196953.w659359 : w740347.w196953.w579552 := w740347.w196953.N.w659359 w740347.w196953.w474649 w740347.w196953.move w740347.w196953.w814753 w740347.w196953.w220956
