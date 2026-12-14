import P.M46559

section

open w403962.w732699
namespace w595962

open Matrix

theorem w768229 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : AddSubgroup E} (closed : IsClosed (H : Set E)) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) {K : Set E}
    (hK : IsCompact K) : (H ∩ K : Set E).Finite := by
  by_contra infinite
  obtain ⟨x₀, -, acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact infinite hK Set.inter_subset_right
  have mem : x₀ ∈ (H : Set E) := by
    rw [← closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, hy, -⟩ := accPt_iff_nhds.mp acc U hU
    exact ⟨y, hy.1, hy.2.1⟩
  have small (k : ℕ) : ∃ y ∈ H, y ≠ 0 ∧ ‖y‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨y, hy, ne⟩ :=
      accPt_iff_nhds.mp acc _ (Metric.ball_mem_nhds x₀ (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨y - x₀, H.sub_mem hy.2.1 mem, sub_ne_zero.mpr ne, by simpa [dist_eq_norm] using hy.1⟩
  choose x xH x0 xlt using small
  have pos (k : ℕ) : 0 < ‖x k‖ := norm_pos_iff.mpr (x0 k)
  have sphere (k : ℕ) : ‖x k‖⁻¹ • x k ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, (pos k).ne']
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨v, w573381, φ, hφ, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq sphere
  have w940452 : Filter.Tendsto (fun k => ‖x (φ k)‖) Filter.atTop (nhds 0) :=
    (squeeze_zero (fun k => (pos k).le) (fun k => (xlt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have zero : v = 0 := by
    refine line v fun t => ?_
    have w114677 :
      Filter.Tendsto (fun k => (⌊t / ‖x (φ k)‖⌋ : ℝ) * ‖x (φ k)‖) Filter.atTop (nhds t) := by
      have lower : Filter.Tendsto (fun k => t - ‖x (φ k)‖) Filter.atTop (nhds t) := by
        simpa using w940452.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun k =>
        ?_) fun k => ?_
      · have h := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (t / ‖x (φ k)‖)).le
          (pos (φ k)).le
        rwa [sub_mul, div_mul_cancel₀ _ (pos _).ne', one_mul] at h
      · have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / ‖x (φ k)‖)) (pos (φ k)).le
        rwa [div_mul_cancel₀ _ (pos _).ne'] at h
    refine closed.mem_of_tendsto (w114677.smul lim) (Filter.Eventually.of_forall fun k => ?_)
    have h := H.zsmul_mem (xH (φ k)) ⌊t / ‖x (φ k)‖⌋
    rw [← Int.cast_smul_eq_zsmul ℝ] at h
    simpa [smul_smul, mul_assoc, (pos _).ne'] using h
  simp [zero] at w573381

theorem w929257 {g n : ℕ} (n₀ : n ≠ 0) {H Λ : AddSubgroup (w340506 (Fin g))}
    (closed : IsClosed (H : Set (w340506 (Fin g)))) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) (le : Λ ≤ H)
    (lattice : ∀ l, n • w099752 l ∈ Λ) : Λ.relIndex H ≠ 0 := by
  have w252948 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero n₀)
  have := (w768229 closed line (isCompact_closedBall
    (0 : w340506 (Fin g)) n)).to_subtype
  have bound (a : ℝ) : |a - n * (⌊a / n⌋ : ℝ)| ≤ n := by
    have h₁ := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (a / n)).le w252948.le
    have h₂ := mul_le_mul_of_nonneg_right (Int.floor_le (a / n)) w252948.le
    rw [sub_mul, div_mul_cancel₀ _ w252948.ne', one_mul] at h₁
    rw [div_mul_cancel₀ _ w252948.ne'] at h₂
    rw [abs_le]
    constructor <;> linarith
  have : Finite (H ⧸ Λ.addSubgroupOf H) := by
    refine Finite.of_surjective
      (fun k : ((H : Set (w340506 (Fin g))) ∩ Metric.closedBall 0 n : Set _) =>
        (QuotientAddGroup.mk (⟨k.1, k.2.1⟩ : H) : H ⧸ Λ.addSubgroupOf H)) fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let l : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => ⌊x.1.1 i / n⌋, fun i => ⌊x.1.2 i / n⌋)
    refine ⟨⟨x.1 - n • w099752 l, H.sub_mem x.2 (le (lattice l)), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg w252948.le).mpr fun i => ?_,
        (pi_norm_le_iff_of_nonneg w252948.le).mpr fun i => ?_⟩
      · simpa [w099752, l] using bound (x.1.1 i)
      · simpa [w099752, l] using bound (x.1.2 i)
    · rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      simpa using lattice l
  exact AddSubgroup.index_ne_zero_of_finite

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : w340506 (Fin g) →ₗ[ℝ] w340506 (Fin g)} {T : w340506 (Fin c) →ₗ[ℝ] w340506
    (Fin g)} {Λ : AddSubgroup (w340506 (Fin g))}

private theorem w657311 {ι : Type} (y : ι → w340506 (Fin g))
    (hy : ∀ i j, y i - y j ∈ w489908 Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => w244397 (2 * w040172 (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => w244397 (2 * w040172 (y i) l.toAdd.1)
      map_one' := by simp [w040172, w244397]
      map_mul' := fun l l' => by simp [w685715, mul_add, w928827] }
  suffices inj :
    Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl =>
    w739347 (r := w040172 (y i - y j) l) ?_
  have e' : w244397 (2 * w040172 (y i) l) = w244397 (2 * w040172 (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e
      (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * w040172 (y i - y j) l : ℝ) : ℂ) + 2 * w040172
    (y j) l = 2 * w040172 (y i) l := by
    rw [sub_eq_add_neg, w626434, w684154]
    push_cast
    ring
  exact mul_right_cancel₀ (w232323 _) ((w928827 _ _).symm.trans
    ((congrArg w244397 sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def v022325 (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ w340506 (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • w099752 l) fun l l' => by rw [w340534, smul_add]

private theorem w897098 (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem w880261 (le : Λ ≤ w213331 g) :
    w213331 g ≤ w489908 Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, w699023 l l'⟩

private theorem w684061 (δ₀ : δ ≠ 0) (le : Λ ≤ w213331 g)
    (exponent : ∀ l, δ • w099752 l ∈ Λ) :
    (w213331 g).relIndex (w489908 Λ) * ((w489908 Λ).comap (v022325 g δ)).index =
      δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : w489908 Λ ≤ (v022325 g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ :=
      w073633 (x := (δ : ℝ) • y) fun l =>
      (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [w844390, ← w478646, w925503,
        Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (w213331 g).comap (v022325 g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, w099752, Prod.ext_iff,
      funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← w897098, ← h₂,
    ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (w880261 le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem w099743 (h : w021954 Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0)
    (le : Λ ≤ w213331 g)
    (exponent : ∀ l, δ • w099752 l ∈ Λ) {α : Type} [Fintype α] {F : α → w340506 (Fin g) →
      ℂ} (w499379 : ∀ i, w547856 Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, w360844 q ((N : ℝ) • l) (F i) = F i)
      (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (w213331 g).relIndex (w489908 Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := w684061 δ₀ le exponent
  set D := (w489908 Λ).comap (v022325 g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → w340506 (Fin g) := fun x => v022325 g δ x.out
  let G : (_ ⧸ D) × α → w340506 (Fin g) → ℂ :=
    fun p => w360844 q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have w991115 : ∀ p, ∀ l ∈ Λ, w360844 q ((N : ℝ) • l) (G p) = w244397
    (2 * w040172 (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [w089151, w089151, smul_smul, ← w928827,
      add_comm ((N : ℝ) • l), w925503 ((N : ℝ) • l), w478646,
      w844390]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, w884518 (N * δ) Ω q (G p) := fun p => ⟨(w499379 p.2).w360844 h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, w991115 p _ (exponent l),
      ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • w099752 p.1.out from rfl, w478646,
        w844390, inv_mul_cancel_left₀ δ₁,
      w699023, Complex.ofReal_intCast, w487193,
        one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := w657311 (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 :=
      fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (w244397 (q * w040172 ((N : ℝ) • l.1) a) * ·)
        (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, w244397 (q * w040172 ((N : ℝ) • l.1) a) * G p
        (a + (N : ℝ) • l.1) = w244397 (2 * w040172 (y p.1) l) * G p a :=
        fun p => congrFun (w991115 p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm (w244397 _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc,
        mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, w360844, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (w232323 _)
  have count := w884518.v728609 h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin,
    mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem w379060 (δ₀ : δ ≠ 0) (le : Λ ≤ w213331 g) (exponent : ∀ l,
    δ • w099752 l ∈ Λ) :
    (w213331 g).relIndex (w489908 Λ) ≠ 0 ∧
      (w213331 g).relIndex (w489908 Λ) ^ 2 ≤ Λ.relIndex (w489908 Λ) := by
  have h₁ := left_ne_zero_of_mul ((w684061 δ₀ le exponent).trans_ne
    (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (w213331 g) ≠ 0 := by
    rw [w213331, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((w897098 g δ).trans_ne (pow_ne_zero _ δ₀))
      (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (w880261 le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := w213331 g
  have χ := w657311 (Λ := L) (fun x : w489908 Λ ⧸ L.addSubgroupOf _ =>
    x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := w073633 fun l => (e _ ⟨l, rfl⟩).elim fun n e =>
      ⟨-n, by
      rw [w925503, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : w489908 Λ ⧸ L.addSubgroupOf _)
    (z : L ⧸ Λ.addSubgroupOf L) =>
      w244397 (2 * w040172 x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine w205253 n ?_
    rw [hm, AddSubgroup.coe_add, w685715,
      show w040172 x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex,
    AddSubgroup.index]
    using indep.fintype_card_le_finrank

end w595962

end
