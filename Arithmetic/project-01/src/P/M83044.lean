import P.M49330
import P.M90278
import P.M52092
import P.M32229

namespace w595962

open w242173.K w242173.K.w561525 Matrix w807688

open CategoryTheory in
private theorem w969175 {K : w870640} (A : w589644 K) (e : w340002 →+* ℂ) :
    ∃ φ : w807688.v050344 (e '' K) →* Module.End ℤ (w300491 A (e.comp (algebraMap K w340002))),
      ∀ σ P, (φ σ P).v207258 = w756521 (σ.1 : ℂ →+* ℂ) ≫ P.v207258 :=
  ⟨{ toFun σ := (w300491.map A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => v790910.w300491.ext (A := w357067.w664428.w321856 A) (by
       change v790910.w756521 (RingHom.id ℂ) ≫ P.v207258 = _
       simp [v790910.w756521]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => v790910.w300491.ext (A := w357067.w664428.w321856 A) (by
       change v790910.w756521 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v207258 =
         v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ v790910.w756521 (τ.1 : ℂ →+* ℂ) ≫ P.v207258
       simp [v790910.w756521]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem w972911 (K : w870640) [NumberField K] {e : w340002 →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : w123946.v261831 e Λ f) (w050415 : ∀ σ : w807688.v050344 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : w589644 K) (F : w683817 A e g) (c : w874488 A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, v760179 e y (f z) → ∃ P, w300491.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : w207321 A) y z, w300491.map A e rfl P = F.exp (T z) → (c.w375031 P.v207258 y ↔ v760179 e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z', (F.exp (T z')).v207258 = w756521 σ ≫ (F.exp (T z)).v207258 →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.w493826 K fun σ hσ => by
    let τ : w807688.v050344 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine w805960 tor (w050415 τ).2 (fun w => ?_) (w050415 τ).1
    obtain ⟨z, a, q⟩ := (w050415 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (w123946.w558611 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((w700985 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.w255389, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.w281695 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (w123946.v209447.w588642.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := w123946.v209447.w588642.v478784 c (algebraMap K w340002) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := w123946.v748150 B e ((v790910.w300491.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := w123946.v209447.w588642.map c σ (hu.co z)
    obtain ⟨a, ha⟩ := (hu.co z').smul.1 (show c.w588642 (u z').v207258 _ from (congrArg (c.w588642 · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem w838412.v225906.w195284 {K : w870640} [NumberField K] {g k m n q R : ℕ} {c : w838412 g k m} {ζ : w340002}
    (v : c.v225906 K n) (w253013 : c.w514595 ζ q R) {e : w340002 →+* ℂ} (he : e ζ = ex (1 / (w019135 g k : ℂ) ^ 2)) :
    ∃ (A : w589644 K) (F : w683817 A e g) (Y : w051455 g q m _ _),
      c.w012522 A ∧ F.w528823 Y ∧ Y.w124139 e c := by
  have k₀ := v.ne_zero
  have M₀ : w019135 g k ≠ 0 := by
    unfold w019135 w100696
    positivity
  obtain ⟨Ω, κ, w976298, w568087, table⟩ := w253013.table.w412611 M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * w019135 g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : v422919 (w019135 g k) (up (0 : w529675 (Fin g) (16 * k * w019135 g k))) = 0 :=
    (congrArg _ w488219).trans (smul_zero _)
  have hy (b) : w595962.w071700 8 Ω b = κ * e (c.w071700 b) := by
    obtain ⟨b', q⟩ := w467824 (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, w791820 w976298, v159054, w313575, zero_add, w971033 b', q,
      show w502884 ((2 * k) • up b) = (2 * k) • w502884 (up b) from map_nsmul (w089635 g) _ _, w595962.w071700, w971033]
    simp only [Complex.ofReal_zero, mul_zero, w287139, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := w457869 w976298 k₀ (L := c.v922057) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.w780163 w568087 M₀ (dvd_mul_right _ _) (fun b => by
    rw [show w595962.w071700 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ w568087]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.w223354.trans (by
      simp only [c.w392247 k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.w039242
  have cone := @h.w838394 _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := w976298.w867373
  have w622566 : v760179 e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : w807688.v050344 (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, w281695, coord, conj⟩ := w972911 K tor
    fun σ => ⟨w622566.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.w129731.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.w129731.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have w069986 : Function.Surjective j := F.w930496.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans w253013.dvd
  have exponent (l) : j (q • w502884 l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := v040221 (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show up (0 : w529675 (Fin g) k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, w253013.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (w089635 g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := v748001.w961953 w976298 (left_ne_zero_of_mul (hr ▸ k₀)) j w069986 (fun a ha => X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.v907411 G ↔ X.v907411 G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := w969175 A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i => (theta.2 (s.isTheta i)).w192247 σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.w223354)
      (w348252 _ _ _ _ X _ (theta.1 (v748001.w415959 b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 w622566, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ := conj σ.1 (P a) (P a') ((congrArg w300491.v207258 q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (w443008 Ω a) = _ from hb, show f (w443008 Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have w382262 (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.w382262, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := w069986 (w300491.map A e rfl Q)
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
