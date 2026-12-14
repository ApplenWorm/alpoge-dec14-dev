import P.M67818
import P.M07810
import P.M91952
import P.M84747

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (w954675)
open Lie (v298013)
open E.w344946 (v325187 w327887 w112261 w155052)
open IsUltrametricDist
variable {n : ℕ} {L : w148367 n}

theorem w305471 (w874362 : w476069.w334230) (w255345 : w753542) (hk : (w825663 L ℚ).det ≠ 0) {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {g : w427199 n F} (a : v298013 L g) {r : ℝ} (w575353 : 0 ≤ r) (hr : ∀ l : ℕ, (l + 1).Prime → r ^ l < ‖(l + 1 : F)‖)
    (h : ∀ i j, ‖(g - 1) i j‖ ≤ r) : g ∈ U L F := by
  have r1 : r < 1 := ((pow_one r).symm.trans_lt (hr 1 Nat.prime_two)).trans_le (by
    rw [← Nat.cast_succ]; exact norm_natCast_le_one F _)
  have n1 : ∀ u : F, ‖u - 1‖ ≤ r → ‖u‖ = 1 := fun u e => by
    have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact (e.trans_lt r1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (e.trans r1.le)] at this
  let Γ : Subgroup Fˣ :=
    { carrier := {u | ‖u.1 - 1‖ ≤ r}
      one_mem' := by simpa using w575353
      mul_mem' := fun {u v} a b => by
        rw [Set.mem_setOf_eq, Units.val_mul, show u.1 * v.1 - 1 = u.1 * (v.1 - 1) + (u.1 - 1) by ring]
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, n1 _ a, one_mul]; exact b) a)
      inv_mem' := fun {u} a => by
        rw [Set.mem_setOf_eq, ← one_mul ‖_‖, ← n1 _ a, ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
        exact a }
  haveI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun b w747348 w583709 => by
    obtain ⟨l, l1, w079641⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 w747348)
    have o := IsPrimitiveRoot.orderOf (b ^ (orderOf b / l))
    rw [orderOf_pow_orderOf_div w583709.orderOf_pos.ne' w079641] at o
    generalize b ^ (orderOf b / l) = c at o
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l1.ne_zero
    refine (hr l l1).not_ge ?_
    rw [← (o.map_of_injective (f := (Units.coeHom F).comp Γ.subtype)
      (Units.val_injective.comp Subtype.val_injective)).prod_one_sub_pow_eq_order, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
    rw [← map_pow, norm_sub_rev]
    exact (c ^ (i + 1)).2
  obtain ⟨s, e, -, -, s1, s2, -, e1, rfl, e2, -⟩ := w874362 n L F hk g a
  refine mul_mem (v456095 w255345 hk s1.2 s2.iSup_eigenspace_eq_top Γ fun μ ⟨v, o, c⟩ => ?_) (w993743 e1)
  obtain ⟨k, w456038, w475049⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ad L F e ^ k *ᵥ v = 0)
    (by rwa [pow_zero, one_mulVec]) (e1.imp fun k z => by rw [z, zero_mulVec])
  have c' : s *ᵥ ad L F e ^ k *ᵥ v = μ • ad L F e ^ k *ᵥ v := by
    rw [mulVec_mulVec, w975880 ((s1.2 e).trans (by rw [e2])), ← mulVec_mulVec, c, mulVec_smul]
  rw [pow_succ', ← mulVec_mulVec] at w475049
  generalize ad L F e ^ k *ᵥ v = w at w456038 w475049 c'
  have t := w812465 (A := (0 : w427199 1 F)) (W := replicateCol (Fin 1) w) .zero e1 (by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, w475049, replicateCol_zero])
  rw [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] at t
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w456038
  haveI : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have b : ‖∑ j, (s * exp (ad L F e) - 1) i j * w j‖ ≤ r * ‖w i‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i j) (hi j) (norm_nonneg _) w575353)
  replace b : ‖((s * exp (ad L F e) - 1) *ᵥ w) i‖ ≤ r * ‖w i‖ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← t, c', one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_right b ((norm_pos_iff.2 hj).trans_le (hi j))
  exact ⟨⟨.mk0 μ (norm_ne_zero_iff.1 ((n1 _ b').trans_ne one_ne_zero)), b'⟩, rfl⟩

theorem w241278 {D : w063846} (w597550 : E.w102596 D) {α : w427199 D.n ℚ} {w009972 : w427199 D.n ℂ} (k : ∀ x, ∀ y ∈ D.X, D.w046811 y *ᵥ w009972 *ᵥ x = 0)
    (h : w009972 ∈ v325187 D.L ℂ ∧ w009972 * w009972 = w009972 ∧ ∃ u ∈ U D.L ℂ, (1 - w009972) * w933418.v083616 α = (1 - w009972) * u) : w933418.v083616 α ∈ U D.L ℂ := by
  obtain ⟨η, m, w544947⟩ := (InvImage.wf (fun η : w427199 D.n ℂ => LinearMap.range η.mulVecLin) wellFounded_lt).has_min
    {η | η ∈ v325187 D.L ℂ ∧ η * η = η ∧ ∃ u ∈ U D.L ℂ, (1 - η) * w933418.v083616 α = (1 - η) * u} ⟨w009972, h⟩
  obtain ⟨c, i, u, u1, w780697⟩ := m
  have le : ∀ η', (η' ∈ v325187 D.L ℂ ∧ η' * η' = η' ∧ ∃ u ∈ U D.L ℂ, (1 - η') * w933418.v083616 α = (1 - η') * u) → η' * η = η := by
    rintro η' ⟨c', i', v, v1, v2⟩
    have cm := w155052 D.mem c c'
    obtain ⟨u', a1, a2, a3⟩ := w590967 (sub_mem (one_mem _) c) (by rw [sub_mul, one_mul, mul_sub, mul_one, i, sub_self, sub_zero]) u1
    obtain ⟨v', w747348, w583709, w462446⟩ := w590967 c i v1
    rw [sub_sub_cancel] at a3
    have e := (LinearMap.range_comp_le_range η'.mulVecLin η.mulVecLin).eq_of_not_lt (mulVecLin_mul η η' ▸ w544947 (η * η')
      ⟨mul_mem c c', by rw [mul_assoc, ← mul_assoc η', ← cm, mul_assoc, i', ← mul_assoc, i], _, mul_mem a1 w747348, by
        have t := w164677 (sub_mem (one_mem _) c) u1
        linear_combination (norm := noncomm_ring) w780697 - a2 * v' - t * v' - u * w462446 + t + η * v2 - (1 - η') * a3 * v' - (1 - η') * w583709
          + cm * (u' * v' - v)⟩)
    refine ext_iff_mulVec.2 fun x => ?_
    obtain ⟨y, hy⟩ := e.ge ⟨x, rfl⟩
    rw [← mulVec_mulVec, show η *ᵥ x = η *ᵥ η' *ᵥ y from hy.symm, mulVec_mulVec _ η, cm, mulVec_mulVec, ← mul_assoc, i']
  have w391106 : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix η ∈ v325187 D.L ℂ ∧ σ.mapMatrix η * η = η := fun σ => by
    have c' : σ.mapMatrix η ∈ v325187 D.L ℂ := w327887.2 fun x => by
      rw [show ad D.L ℂ x = σ.mapMatrix (ad D.L ℂ (σ.symm ∘ x)) from ((w600122 σ.toRingHom _).trans (congrArg _
        (funext fun i => σ.apply_symm_apply _))).symm, ← map_mul, ← map_mul, w327887.1 c]
    refine ⟨c', le _ ⟨c', by rw [← map_mul, i], σ.mapMatrix u, w676020 σ.toRingHom u1, ?_⟩⟩
    rw [← map_one σ.mapMatrix, ← map_sub, ← map_mul, ← w780697, map_mul]
    exact congrArg _ (Matrix.ext fun _ _ => (map_ratCast σ _).symm)
  choose a ha using fun j i => w240050.w769822.w223935 (w810138.F.w774639 w810138.F.w094303) (c := η i j) fun σ => by
    have := congrArg σ.mapMatrix (w391106 σ.symm).2
    rw [map_mul, ← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply, w155052 D.mem c (w391106 σ).1, (w391106 σ).2] at this
    exact (congrFun₂ this i j).symm
  have z : η = 0 := Matrix.ext fun i j => by
    have e : η *ᵥ Pi.single j 1 = v337716 (w729349 (a j)) := funext fun i => by simp [v337716, w729349, ha]
    rw [← ha, w597550 (a j) fun y m => funext fun i => Complex.ofReal_eq_zero.1 (by
      have := k (η *ᵥ Pi.single j 1) y m
      rw [mulVec_mulVec _ w009972, le _ h, e, w063846.w046811, w581521.L.w108612, ← w581521.L.w801708] at this
      exact congrFun this i)]
    exact Rat.cast_zero
  rw [z, sub_zero, one_mul, one_mul] at w780697
  exact w780697 ▸ u1

theorem w292208 : w587707 := fun rel aut n l H σ => by
  obtain ⟨c, -, rel⟩ := rel n l H σ
  obtain ⟨c', -, aut⟩ := aut n l H σ
  have ok : ∀ c, w476069.v364617 c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  obtain ⟨r1, r2, w080042⟩ := rel ⊤ ℂ ⊤ (ok c)
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  let A : Subgroup (w427199 n ℂ)ˣ := ⟨⟨⟨{g | w954675 H.L g.1}, w954675.mul⟩, w476069.w762015⟩, fun {g} h => w954675.v308409 h g.mul_inv⟩
  let φ : A →* w427199 n ℂ := (Units.coeHom _).comp A.subtype
  have w842588 : Function.Injective φ := Units.val_injective.comp Subtype.val_injective
  have w384715 : ∀ g, v298013 H.L g → ∃ a, φ a = g := fun g h => ⟨⟨h.1.unit, h.2⟩, rfl⟩
  have w136914 : ∀ a, (φ a)⁻¹ = φ a⁻¹ := fun a => (coe_units_inv a.1).symm
  let B : Subgroup A := ⟨(w476069.G H ⊤ ⊤).comap φ, fun {a} h => let ⟨_, m, e⟩ := (r2 _ h).2.2
    show φ a⁻¹ ∈ w476069.G H ⊤ ⊤ by rw [← w136914, inv_eq_right_inv e]; exact m⟩
  choose δ d1 k w456038 w475049 using fun a : A => ((aut ℂ (ok c') (φ a)).1 ⟨a.1.isUnit, a.2⟩).exists
  rw [r1] at w456038
  haveI : Finite (A ⧸ B) := .of_injective (fun x => (⟨δ x.out, d1 _⟩ : 𝒟)) fun x y e => by
    rw [← x.out_eq', ← y.out_eq']
    obtain ⟨k', m, i⟩ := (r2 _ (w456038 x.out)).2.2
    suffices z : φ (x.out⁻¹ * y.out) = k' * k y.out from QuotientGroup.eq.2 (show φ _ ∈ w476069.G H ⊤ ⊤ by
      rw [z]; exact mul_mem m (w456038 y.out))
    refine x.out.1.isUnit.mul_left_cancel (smul_right_injective _ (Nat.cast_ne_zero.2 c'.factorial_ne_zero : (_ : ℂ) ≠ 0) ?_)
    show _ • (φ _ * _) = _ • (φ _ * _)
    rw [← map_mul, mul_inv_cancel_left, ← smul_mul_assoc, w475049, w475049, mul_assoc, ← mul_assoc (k _), i, one_mul,
      show δ x.out = δ y.out from congrArg Subtype.val e]
  haveI : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have w314287 : B.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have w857491 : ∀ h ∈ w476069.G H ⊤ (⊤ : Subring ℂ), h ^ B.normalCore.index ∈ B.normalCore.toSubmonoid.map φ := fun h m =>
    let ⟨a, e⟩ := w384715 h (r2 h m).1; ⟨_, B.normalCore.pow_index_mem a, e ▸ map_pow φ a _⟩
  have le : w476069.G H ⊤ (⊤ : Subring ℂ) ≤ B.normalCore.toSubmonoid.map φ := by
    generalize B.normalCore.index = N at w314287 w857491
    refine sup_le (Submonoid.closure_le.2 ?_) (Submonoid.closure_le.2 ?_)
    · rintro _ ⟨ν, z, -, -, rfl⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (Nat.pos_of_ne_zero w314287)
      obtain ⟨r, rfl⟩ : IsUnit r := (ne_zero_pow w314287 (hr.trans_ne z.ne_zero)).isUnit
      obtain rfl : r ^ N = z := Units.ext hr
      exact Set.mem_of_eq_of_mem (map_pow (⟨⟨H.w857491 ν, w476069.w880083 ν⟩, fun a b => (w476069.w019502 ν a b).symm⟩ : ℂˣ →* _) r N)
        (w857491 _ (Submonoid.mem_sup_left (Submonoid.subset_closure ⟨ν, r, trivial, trivial, rfl⟩)))
    · rintro _ ⟨i, o, -, a, -, rfl⟩
      have e : ∀ (b : ℂ) (k : ℕ), w476069.x H i (k * b) = w476069.x H i b ^ k := fun b k => by
        induction k with
        | zero => rw [Nat.cast_zero, zero_mul, w476069.v757584, pow_zero]
        | succ k ih => rw [pow_succ, ← ih, (w080042 i o).1, Nat.cast_succ, add_one_mul]
      rw [← mul_div_cancel₀ a (Nat.cast_ne_zero.2 w314287), e]
      exact w857491 _ (Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, o, trivial, _, trivial, rfl⟩))
  haveI nb : B.Normal := ⟨fun a m g => let ⟨_, m', e⟩ := le m; w842588 e ▸ m' g⟩
  refine ⟨B.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g h => ?_, Function.extend φ
    (fun a => Finite.equivFin (A ⧸ B) a) fun _ => Finite.equivFin (A ⧸ B) 1, fun g g' h h' e => ?_⟩
  · obtain ⟨a, rfl⟩ := w384715 g h
    refine ⟨map_pow φ a _ ▸ B.pow_index_mem a, fun k m => ?_⟩
    obtain ⟨b, rfl⟩ := w384715 k (r2 k m).1
    rw [w136914, ← map_mul, ← map_mul]
    exact nb.conj_mem b m a
  · obtain ⟨a, rfl⟩ := w384715 g h
    obtain ⟨b, rfl⟩ := w384715 g' h'
    replace e := (w842588.extend_apply _ _ a).symm.trans (e.trans (w842588.extend_apply _ _ b))
    rw [w136914, ← map_mul]
    exact nb.mem_comm (QuotientGroup.eq.1 (Equiv.injective _ e).symm)

theorem w847157 (w292208 : w983227) {l : ℕ} {H : w692049.w555103 n l} (σ : w476069.Std H) : U H.L ℂ ≤ w476069.G H ⊤ ⊤ := fun _ =>
  w701117 (P := (· ∈ w476069.G H ⊤ ⊤)) (one_mem _) (fun x a => by
    obtain ⟨N, w314287, h, -⟩ := w292208 n l H σ
    have b : IsNilpotent (ad H.L ℂ ((N : ℂ)⁻¹ • x)) := by rw [w581521.L.w758509]; exact a.smul _
    have := (h _ (w316026 b)).1
    rwa [← v901248 b, w581521.L.w758509, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 w314287.ne')] at this)
    fun _ _ _ _ => mul_mem

end w581521.w380013.B
