import P.M94749
import P.M64476
import P.M50620

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  {Y : w051455 g q m C Γ} {Y' : w051455 g q m' C' Γ}

noncomputable def v748001.w961953 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω) (q₀ : q ≠ 0)
    (j : w340506 (Fin g) →+ C)
    (w069986 : Function.Surjective j) (integral : ∀ a, j a = 0 → ∃ l,
      a = w099752 l) (exponent : ∀ l, j (q • w099752 l) = 0) :
    v748001 g q C ⊥ where
  Ω := Ω
  map := j
  action := 1
  w499241 := h
  ne_zero := q₀
  surjective := w069986
  integral := integral
  exponent := exponent
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨w498431 Ω, h.w515119, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨?_, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    · obtain ⟨l, rfl⟩ := integral l hl
      rw [show 16 • w099752 l = w099752 (16 • l) from (map_nsmul (w089635 g) 16 l).symm]
      refine (h.w065110 _).trans ?_
      rw [Even.neg_one_zpow, one_smul]
      rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
      exact Even.mul_right (by decide) _
    · rfl

theorem w737193 {R ι : Type} [Field R] {x y : ι → R} (h : y ≠ 0) :
    (∃ c, ∀ i, x i = c * y i) ↔ ∀ i j, x i * y j = x j * y i := by
  refine ⟨fun ⟨c, hc⟩ i j => by rw [hc, hc, mul_right_comm], fun k => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact ⟨x j / y j, fun i => by rw [div_mul_eq_mul_div, ← k, mul_div_cancel_right₀ _ hj]⟩

theorem w119904 {ι : Type} {Q : MvPolynomial ι ℂ} (h : Q.IsHomogeneous d) (c : ℂ)
    (x : ι → ℂ) :
    eval (fun i => c * x i) Q = c ^ d * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have e : ∑ v ∈ s.support, s v = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 hs)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem w458396 (w : (Fin d → Fin m) → ℂ) :
    ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous d ∧
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) :=
  ⟨∑ μ, MvPolynomial.C (w μ) * ∏ t, X (μ t), IsHomogeneous.sum _ _ _ fun μ _ =>
    IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _,
      fun x => by simp⟩

theorem w995284 {Q : MvPolynomial (Fin m) ℂ} (h : Q.IsHomogeneous d) :
    ∃ w : (Fin d → Fin m) → ℂ,
    ∀ x, eval x Q = ∑ μ, w μ * ∏ t, x (μ t) := by
  obtain ⟨w, rfl⟩ := v834990.w354140 _ Q h
  exact ⟨w, fun x => by simp⟩

theorem w302028 (k₀ : k ≠ 0) : w019135 g k ≠ 0 := by
  unfold w019135 w100696
  positivity

namespace w051455

theorem w882237 (a : w340506 (Fin g)) : Y.w817967 a ≠ 0 := by
  obtain ⟨f, Λ, h⟩ := Y.w175774.w039242
  obtain ⟨c, -, hc⟩ := h.value a
  exact right_ne_zero_of_smul (hc.symm.trans_ne (h.embeds.ne_zero _))

theorem w075864 {a b : w340506 (Fin g)} :
    Y.cover.map a = Y.cover.map b ↔ ∃ c : ℂ, ∀ i, Y.w817967 a i = c * Y.w817967 b i := by
  obtain ⟨f, Λ, h⟩ := Y.w175774.w039242
  obtain ⟨P, hP⟩ := Y.cover.w499241.w643088
  obtain ⟨s, s₀, hs⟩ := h.value a
  obtain ⟨t, t₀, ht⟩ := h.value b
  rw [← sub_eq_zero, ← map_sub, ← h.mem_iff, ← hP, map_sub, hP, ← h.embeds.fibre, hs, ht]
  refine ⟨fun ⟨c, hc⟩ => ⟨s⁻¹ * (c * t), fun i => ?_⟩, fun ⟨c, hc⟩ => ⟨s * c * t⁻¹, funext fun i =>
    ?_⟩⟩
  · rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ s₀]
    exact congrFun hc i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel_left₀ t₀, mul_assoc]
    exact congrArg _ (hc i)

theorem w107686 {σ : Γ} {a b : w340506 (Fin g)} :
    Y.action σ (Y.cover.map a) = Y.cover.map b ↔
    ∃ c : ℂ, ∀ i, σ.1 (Y.w817967 a i) = c * Y.w817967 b i := by
  refine ⟨Y.conjugate σ a b, fun ⟨c, hc⟩ => ?_⟩
  obtain ⟨a', ha⟩ := Y.cover.surjective (Y.action σ (Y.cover.map a))
  obtain ⟨t, ht⟩ := Y.conjugate σ a a' ha.symm
  have t₀ : t ≠ 0 := fun z => w882237 a (funext fun i =>
    (map_eq_zero σ.1).1 ((ht i).trans (by rw [z, zero_mul])))
  exact ha.symm.trans (w075864.2 ⟨t⁻¹ * c, fun i => by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ t₀]
    exact (ht i).symm.trans (hc i)⟩)

noncomputable def w278148 (l : w920138 g k) : w340506 (Fin g) :=
  (16 : ℝ)⁻¹ • v422919 (w019135 g k) (w881019 l)

theorem w124139.w817967 {e : w687479 →+* ℂ} {c : w838412 g k m} (h : Y.w124139 e c) (l i) :
    Y.w817967 (w278148 l) i = e (c.value i l) :=
  (congrArg (Y.ψ i) (w067903 (n := 16) (by decide) _)).trans (h i l)

theorem w165343 (k₀ : k ≠ 0) (hq : q ∣ k) {l : w920138 g k} {x t}
    (h : w881019 l = x + (16 * k * w019135 g k) • t) :
    Y.cover.map (w278148 l) = Y.cover.map (((16 * w019135 g k : ℕ) : ℝ)⁻¹ • w099752
      x) := by
  obtain ⟨r, rfl⟩ := hq
  have M₀ : (w019135 g (q * r) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (w302028 k₀)
  have e : w278148 l = ((16 * w019135 g (q * r) : ℕ) : ℝ)⁻¹ • w099752 x +
    r • q • w099752 t := by
    rw [w278148, v422919, h, w340534,
      show w099752 (_ • t) = _ • w099752 t from map_nsmul (w089635 g) _ _]
    push_cast
    match_scalars <;> field_simp
  rw [e, map_add, map_nsmul, Y.cover.exponent, smul_zero, add_zero]

theorem w137186 (k₀ : k ≠ 0) (hq : q ∣ k) {P : C} (h : (16 * w019135 g k) • P = 0) :
    ∃ l : w920138 g k, Y.cover.map (w278148 l) = P := by
  have M₀ := w302028 (g := g) k₀
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  obtain ⟨a, rfl⟩ := Y.cover.surjective P
  obtain ⟨x, hx⟩ := Y.cover.integral _ ((map_nsmul _ _ a).trans h)
  obtain ⟨l, hl⟩ := w158364 (m := 16 * k * w019135 g k) x
  obtain ⟨t, ht⟩ := hl 0
  rw [show w881019 (0 : w920138 g k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at ht
  refine ⟨l, (w165343 k₀ hq (x := x) (t := -t) (by
    rw [ht, smul_neg, add_neg_cancel_right])).trans ?_⟩
  rw [← hx, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by positivity))]

end w051455

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.w730781 w403962.w732699
namespace w595962

open Matrix

open CategoryTheory in
private theorem w969175 {K : w158202} (A : w440208 K) (e : w687479 →+* ℂ) :
    ∃ φ : w523151 (e '' K) →* Module.End ℤ (w511088 A (e.comp (algebraMap K w687479))),
      ∀ σ P, (φ σ P).v036027 = w134788 (σ.1 : ℂ →+* ℂ) ≫ P.v036027 :=
  ⟨{ toFun σ :=
    (w511088.w560990 A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z =>
    σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => w765524.ext (A := w552837.w209709 A) (by
       change w894328 (RingHom.id ℂ) ≫ P.v036027 = _
       simp [w894328]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => w765524.ext (A := w552837.w209709 A) (by
       change w894328 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v036027 =
         w894328 (σ.1 : ℂ →+* ℂ) ≫ w894328 (τ.1 : ℂ →+* ℂ) ≫ P.v036027
       simp [w894328]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem w972911 (K : w158202) [NumberField K] {e : w687479 →+* ℂ}
    {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : w208862 e Λ f) (w050415 : ∀ σ : w523151
      (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : w440208 K) (F : w683817 A e g) (c : w874488 A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, v760179 e y (f z) → ∃ P,
        w511088.w560990 A e rfl P = F.exp (T z)) ∧
        (∀ (P : w620177 A) y z, w511088.w560990 A e rfl P = F.exp (T z) →
          (c.w375031 P.v036027 y ↔ v760179 e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z',
          (F.exp (T z')).v036027 = w134788 σ ≫ (F.exp (T z)).v036027 →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.w701717 K fun σ hσ => by
    let τ : w523151 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine w805960 tor (w050415 τ).2 (fun w => ?_) (w050415 τ).1
    obtain ⟨z, a, q⟩ := (w050415 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (w759781 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : w752377 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.w298663 tor).trans (by simp)
  obtain ⟨F⟩ := ((w700985 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.w740060 tor (w := F.exp) ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.w255389, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.w875561 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).w690989.1 (w150003.w511621.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      w150003.w511621.v478784 c (algebraMap K w687479) e (P := (u z).w361092)
      ((hu.co z).w690989.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      w446669 B e ((w765524.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := w150003.w511621.map c σ (hu.co z)
    obtain ⟨a, ha⟩ :=
      (hu.co z').w690989.1 (show c.w511621 (u z').v036027 _ from (congrArg
      (c.w511621 · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem w838412.v225906.w195284 {K : w158202} [NumberField K] {g k m n q R : ℕ}
    {c : w838412 g k m} {ζ : w687479}
    (v : c.v225906 K n) (w253013 : c.w514595 ζ q R) {e : w687479 →+* ℂ}
      (he : e ζ = w244397 (1 / (w019135 g k : ℂ) ^ 2)) :
    ∃ (A : w440208 K) (F : w683817 A e g) (Y : w051455 g q m _ _),
      c.w012522 A ∧ F.w528823 Y ∧ Y.w124139 e c := by
  have k₀ := v.ne_zero
  have M₀ : w019135 g k ≠ 0 := by
    unfold w019135 w100696
    positivity
  obtain ⟨Ω, κ, w976298, w568087, table⟩ :=
    w253013.table.w412611 M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : v422919 (w019135 g k)
    (w881019 (0 : v892385 (Fin g) (16 * k * w019135 g k))) = 0 :=
    (congrArg _ w677266).trans (smul_zero _)
  have hy (b) : w595962.w071700 8 Ω b = κ * e (c.w071700 b) := by
    obtain ⟨b', q⟩ := w867931 (s := 2 * k) (t := 16 * k) (by positivity) (by
      ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, w944069 w976298, w360844, w497796,
      zero_add, w881204 b', q,
      show w099752 ((2 * k) • w881019 b) = (2 * k) • w099752
        (w881019 b) from map_nsmul (w089635 g) _ _, w595962.w071700,
        w881204]
    simp only [Complex.ofReal_zero, mul_zero, w922061, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := w457869 w976298 k₀ (L := c.v922057) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by
    rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.w780163 w568087 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show w595962.w071700 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ w568087]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table
      (v.w223354.trans (by
      simp only [c.w392247 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.w039242
  have cone := @h.w838394 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := w976298.w643088
  have w622566 : v760179 e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : w523151 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, w281695, coord, conj⟩ := w972911 K tor
    fun σ => ⟨w622566.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.w129731.1 i), ← mul_assoc, r.1]⟩, fun z =>
        (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.w129731.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have w069986 : Function.Surjective j := F.w930496.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans w253013.dvd
  have exponent (l) : j (q • w099752 l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := w158364 (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show w881019 (0 : v892385 (Fin g) k) = 0 from rfl, zero_add, zero_add,
      natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, w253013.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (w089635 g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := v748001.w961953 w976298 (left_ne_zero_of_mul (hr ▸ k₀)) j w069986 (fun a ha =>
    X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.v907411 G ↔ X.v907411 G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := w969175 A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i =>
    (theta.2 (s.isTheta i)).w192247 σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.w223354)
      (w348252 _ _ _ _ X _ (theta.1 (v748001.w415959 b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 w622566, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ :=
      conj σ.1 (P a) (P a') ((congrArg w511088.v036027 q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (w635763 Ω a) = _ from hb, show f (w635763 Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have w382262 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.w382262, ∑ μ, Q μ * ∏ j,
      y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := w069986 (w511088.w560990 A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (w382262 y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (w382262 y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : v760179 e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (w281695 _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end w595962

end
