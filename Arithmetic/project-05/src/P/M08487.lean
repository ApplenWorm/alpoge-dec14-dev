module
public import P.M37235
public import P.M91384
public import P.M35996
public import P.M19635
public import P.M77772
public import P.M14317

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w775300
open Polynomial w439130.V.w618655 w316152 w591293

theorem w129167 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have w728137 : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans
        (Finset.sum_mul _ _ _).symm.le)
  have := MvPolynomial.le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  exact w728137.trans (Nat.mul_le_mul_right D this)

theorem w504734 {S : w192698} {g : ℕ} {θ : S.k} (h : S.w534570 g θ) (j : Fin S.G.n)
    (l : Fin (S.r + 1)) : (S.G.law j l).totalDegree ≤ g := by
  obtain ⟨_, -, w451795⟩ := h
  obtain ⟨q, hq, w329053⟩ := w451795 j l
  rw [← w329053]
  refine (w129167 (D := 1) _ (fun o => ?_) q).trans (by simpa using hq.1)
  cases o with
  | none => simp
  | some i => simp

theorem w786056 {S : w192698} {g : ℕ} {θ : S.k} (h : S.w534570 g θ) : S.r + 1 ≤ g := by
  obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := h
  exact hr

theorem w307698 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') {g : ℕ} (hg : 2 ≤ g) : G (5 * (g + 2) ^ 2) ≤ G' g := by
  have h1 : 5 * (g + 2) ^ 2 ≤ G g := by
    have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hx : 5 ≤ (g + 2) ^ 2 := by nlinarith
    have h5 : 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 4 :=
      calc 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ hx
        _ = (g + 2) ^ 4 := by ring
    exact h5.trans (h4.trans (w513829.1.2 g))
  have h2 : G (5 * (g + 2) ^ 2) ≤ G^[2] g := w513829.1.1 h1
  have h3 : G^[2] g ≤ G^[G^[99] g] g := w513829.1.w324033 (by have := w513829.1.w877084 99 g; omega) le_rfl
  exact h2.trans (h3.trans (w513829.2 g))

end w775300

open Polynomial w439130.V.w618655 w316152 w591293 w775300 in
theorem w848816 : w775300 := by
  intro w795580 _ hCE w889387 G G' w513829 w239323 S g θ hab O hO q σ hq w377427 hσ
  obtain ⟨hsize, hΛ, K₀, _, _, _, _, Z, -, -, -, -, w512847⟩ := hab
  obtain ⟨H, H₁, hH, hH₁, w803135⟩ := w889387 S O hO
  obtain ⟨law, c, w169822, hc⟩ := w732624 S O hO H H₁ hH w803135
  have := w179376 O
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
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hd (by omega)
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
    · change O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact w740289 _ (hxy l)
  let w417213 : H →+ H := ((S.v089970 σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => w242735 p p.2
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap w417213 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact w476703 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ w417213 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x w573381
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 w573381
    refine (hc _ _).2 ⟨w417213 p, rfl, fun l => σ (y l), S.G.w508735 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      w830589 y hyp, ?_⟩
    funext l
    exact (w418967 (y l) (hyp.1 l)).symm
  have hint : ∀ p, p ∈ H := fun p => (hH p).2 (w130920 S hΛ O p)
  have w646765 := w307692 S hCE w512847
  let φ : S.G.v294081 S.E →+ H ⧸ H₁.addSubgroupOf H :=
    (QuotientAddGroup.mk' _).comp ((AddMonoidHom.id _).codRestrict H hint)
  have hφ : ∀ p, φ (S.v089970 σ p) = π (φ p) := fun _ => rfl
  let W : AddSubgroup (H ⧸ H₁.addSubgroupOf H) := (AddCommGroup.torsion (S.G.v294081 S.E)).map φ
  have w012153 : ∀ v, v ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ φ u = v := fun v => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have w736328 : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w := by
    intro m hm w hw
    obtain ⟨u, hu, rfl⟩ := (w012153 w).1 hw
    obtain ⟨t, -, hmt⟩ := w646765 m hm u (AddSubgroup.mem_top u)
    have w654578 : IsOfFinAddOrder t := by
      obtain ⟨N, hN, w070485⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * m, Nat.mul_pos hN (Nat.pos_of_ne_zero hm), ?_⟩
      rw [mul_nsmul', hmt, w070485]
    exact ⟨φ t, (w012153 _).2 ⟨t, w654578, rfl⟩, by rw [← map_nsmul, hmt]⟩
  have w335621 : ∀ w ∈ W, π w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (w012153 w).1 hw
    obtain ⟨N, hN, w070485⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (w012153 _).2 ⟨S.v089970 σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, hφ u⟩
    rw [← map_nsmul, w070485, map_zero]
  let s : Module.End ℤ W :=
    ((π.toAddMonoidHom.comp W.subtype).codRestrict W fun w => w335621 w w.2).toIntLinearMap
  have w690272 : v140306 (⊤ : AddSubgroup W) := fun m hm w _ => by
    obtain ⟨w', hw', h⟩ := w736328 m hm w w.2
    exact ⟨⟨w', hw'⟩, AddSubgroup.mem_top _, Subtype.ext h⟩
  have w782277 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨u, hu, hw⟩ := (w012153 w).1 w.2
    obtain ⟨N, hN, w070485⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, ← hw, ← map_nsmul, w070485, map_zero, AddSubgroup.coe_zero]
  obtain ⟨C, hC⟩ := w515607 c w795580 W w736328
  have hg : 2 ≤ g := hq.trans w377427
  have hL : w874027 law ≤ g :=
    Finset.sup_le fun p _ => (w169822 p.1 p.2).trans (w504734 hsize _ _)
  have hr := w786056 hsize
  have hgg : g ≤ 5 * (g + 2) ^ 2 := by nlinarith
  have w354342 : 4 * (w874027 law + 2) * (S.r + 1) ≤ 5 * (g + 2) ^ 2 := by
    have h1 : 4 * (w874027 law + 2) * (S.r + 1) ≤ 4 * (g + 2) * g :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
    exact h1.trans (by nlinarith)
  obtain ⟨Φ, hΦ, hΦs, w769486⟩ := w239323 (5 * (g + 2) ^ 2) (IsLocalRing.ResidueField O) S.r S.G.n law _ c q π hq
    (by nlinarith) (fun j l => (w169822 j l).trans ((w504734 hsize j l).trans hgg)) hπ W s W.subtype
    (fun _ => rfl) w690272 w782277 (fun m hm => (hC m hm).1)
    ⟨C, fun m hm => (hC m hm).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) w354342))⟩
  have hb := w307698 w513829 hg
  refine ⟨Φ, hΦ, ⟨hΦs.1.trans hb, fun i => (hΦs.2 i).trans hb⟩, fun u hu => ?_⟩
  have h0 := w769486 ⟨φ u, (w012153 _).2 ⟨u, hu, rfl⟩⟩
  have w428092 := v259204 φ (S.v089970 σ) π hφ Φ u
  change aeval π Φ (φ u) = 0 at h0
  rw [← w428092] at h0
  change ((⟨_, hint _⟩ : H) : H ⧸ H₁.addSubgroupOf H) = 0 at h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  exact (hH₁ _).1 h0

end w387988.w430892
