module
public import P.M60378
public import P.M59692
public import P.M35538
public import P.M34903

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w591293
open Polynomial

theorem v259204 {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (A : Module.End ℤ M)
    (B : Module.End ℤ N) (h : ∀ m, g (A m) = B (g m)) (P : ℤ[X]) (m : M) :
    g (aeval A P m) = aeval B P (g m) := by
  have w462571 : ∀ (k : ℕ) (m : M), g ((A ^ k) m) = (B ^ k) (g m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ]
  induction P using Polynomial.induction_on' generalizing m with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial k a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, w462571]

theorem w347408 : w591293 := by
  intro w736504 hCE w889387 w239323 S O hO w537724 q σ hq hσ
  obtain ⟨H, H₁, hH, hH₁, w803135⟩ := w889387 S O hO
  obtain ⟨law, c, hc⟩ := w297290 S O hO H H₁ hH w803135
  haveI := w179376 O
  have w201214 : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have w000548 : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have w278159 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (w201214 a w278159)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a w278159
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have w740289 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have w924089 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d w924089) h2
    rwa [sub_add_cancel] at this
  have w418967 : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← w550280 O ha, w437367 O (w201214 a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have w830589 : ∀ y, S.v661921 O y → S.v661921 O fun l => σ (y l) := fun y hy =>
    ⟨fun l => w201214 _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, w000548 _ hy.2.choose_spec.2⟩
  have w242735 : ∀ p ∈ H, S.v089970 σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.w508735 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, w830589 y hyp⟩
  have w476703 : ∀ p ∈ H₁, S.v089970 σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.w508735 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, w830589 x hxp,
      fun l => ?_⟩
    · have := S.G.w508735 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · show O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact w740289 _ (hxy l)
  let w417213 : H →+ H := ((S.v089970 σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => w242735 p p.2
  let Hσ : Module.End ℤ H := w417213.toIntLinearMap
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap w417213 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact w476703 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ w417213 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x w573381
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 w573381
    refine (hc _ _).2 ⟨Hσ p, rfl, fun l => σ (y l), S.G.w508735 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      w830589 y hyp, ?_⟩
    funext l
    exact (w418967 (y l) (hyp.1 l)).symm
  obtain ⟨H₀, hcomp⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨n, w143865, hn⟩ := w192698.w448409.w385762 S hcomp
  have w157548 : v140306 H₀ := hcomp.2.2.1
  let W : AddSubgroup (S.G.v294081 S.E) := (AddCommGroup.torsion (S.G.v294081 S.E)).map (nsmulAddMonoidHom n)
  have w012153 : ∀ w, w ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ n • u = w := fun w => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have w042843 : ∀ w ∈ W, IsOfFinAddOrder w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (w012153 w).1 hw
    exact hu.nsmul
  have w676292 : W ≤ H := fun w hw => (hH w).2 (w537724 w (w042843 w hw))
  have w485397 : ∀ w ∈ W, S.v089970 σ w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (w012153 w).1 hw
    obtain ⟨N, hN, w070485⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (w012153 _).2 ⟨S.v089970 σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, (map_nsmul _ _ _).symm⟩
    rw [← map_nsmul, w070485, map_zero]
  let s : Module.End ℤ W :=
    (((S.v089970 σ).toAddMonoidHom.comp W.subtype).codRestrict W fun w => w485397 w w.2).toIntLinearMap
  let f : W →+ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion w676292)
  have w596599 : ∀ w, f (s w) = π (f w) := fun w => rfl
  have w736328 : v140306 (⊤ : AddSubgroup W) := by
    intro m hm w _
    obtain ⟨u, hu, hw⟩ := (w012153 w).1 w.2
    obtain ⟨t, -, hmt⟩ := w157548 (m * n) (mul_ne_zero hm w143865) (n • u) (hn u (AddSubgroup.mem_top u))
    have w654578 : IsOfFinAddOrder t := by
      obtain ⟨N, hN, w070485⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * (m * n), Nat.mul_pos hN
        (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero w143865)), ?_⟩
      calc (N * (m * n)) • t = N • ((m * n) • t) := (smul_smul _ _ _).symm
        _ = N • (n • u) := by rw [hmt]
        _ = n • (N • u) := smul_comm _ _ _
        _ = 0 := by rw [w070485, smul_zero]
    refine ⟨⟨n • t, (w012153 _).2 ⟨t, w654578, rfl⟩⟩, AddSubgroup.mem_top _, Subtype.ext ?_⟩
    change m • n • t = (w : S.G.v294081 S.E)
    rw [smul_smul, hmt, hw]
  have w782277 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨N, hN, w226332⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (w042843 w w.2)
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext w226332⟩
  have w753226 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite := fun m hm =>
    ((w736504 S m hm).preimage Subtype.val_injective.injOn).subset fun w hw => congrArg Subtype.val hw
  obtain ⟨F₀, hF₀, w709945⟩ := w239323 (IsLocalRing.ResidueField O) S.r S.G.n law (H ⧸ H₁.addSubgroupOf H) c q π hq hπ
    W s f w596599 w736328 w782277 w753226
  refine ⟨C (n : ℤ) * F₀, fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, R, hR, hab⟩ := hF₀ j hj
    refine ⟨a, C (n : ℤ) * b, n * R, mul_ne_zero (by exact_mod_cast w143865) hR, ?_⟩
    rw [C_mul, ← hab]
    ring
  · have hw : n • u ∈ W := (w012153 _).2 ⟨u, hu, rfl⟩
    let P : H := ⟨n • u, w676292 hw⟩
    have hsub := v259204 H.subtype Hσ (S.v089970 σ) (fun _ => rfl) F₀ P
    have w062960 := v259204 (QuotientAddGroup.mk' (H₁.addSubgroupOf H)) Hσ π (fun _ => rfl) F₀ P
    have h0 : QuotientAddGroup.mk' (H₁.addSubgroupOf H) (aeval Hσ F₀ P) = 0 := by
      rw [w062960]
      exact w709945 ⟨n • u, hw⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    have key : aeval (S.v089970 σ) (C (n : ℤ) * F₀) u = aeval (S.v089970 σ) F₀ (n • u) := by
      rw [map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_nsmul, natCast_zsmul]
    rw [key]
    have := (hH₁ _).1 h0
    rw [AddSubgroup.coe_subtype] at hsub
    rw [hsub] at this
    exact this

end w591293
end w387988.w430892
