import P.M32811
import P.M88368

set_option autoImplicit false

noncomputable section
namespace w581521.w243304.w269095
open Matrix w581521.w397618 w581521.w397618.w534253

abbrev w183586 (n : ℕ) (F : Type) [Field F] := Module.Basis (Fin n) F (Derivation ℤ F F)

theorem w993643 {F : Type} [Field F] {n : ℕ} (c : Fin n → F) (D : Fin n → Derivation ℤ F F) (x : F) :
    (∑ a, c a • D a) x = ∑ a, c a * D a x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := F) (M := F)) _ _) x).trans (Finset.sum_apply ..)

theorem w586585 {F F' : Type} [Field F] [Field F'] [CharZero F] [Algebra F F'] [Algebra.IsAlgebraic F F'] {n : ℕ}
    (d : w183586 n F) (t : Fin n → F) (ht : (of fun a b => d a (t b)).det ≠ 0) :
    ∃ D : w183586 n F', ∀ a x, D a (algebraMap F F' x) = algebraMap F F' (d a x) := by
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
  have ex : ∀ a, ∃ D : Derivation ℤ F' F', ∀ x, D (algebraMap F F' x) = algebraMap F F' (d a x) := fun a => by
    obtain ⟨ψ, hψ⟩ := w934757.w132905.hom (i := algebraMap F F') (δ := fun x => algebraMap F F' (d a x))
      ⟨by simp, fun x y => by simp [mul_comm]⟩
    obtain ⟨D, h1, h2⟩ := w934757.w974392 (algebraMap F F').injective ψ fun x => (hψ x).1
    exact ⟨.mk' (AddMonoidHom.mk' D h1.1).toIntLinearMap fun x y => (h1.2 x y).trans (by simp [mul_comm]),
      fun x => (h2 x).trans (hψ x).2⟩
  choose D hD using ex
  have u : (of fun a b => D a (algebraMap F F' (t b))).det ≠ 0 := by
    simp only [hD]
    exact ((algebraMap F F').map_det _).symm.trans_ne ((map_ne_zero _).2 ht)
  have kill : ∀ δ : Derivation ℤ F' F', (∀ b, δ (algebraMap F F' (t b)) = 0) → δ = 0 := fun δ z => Derivation.ext fun y =>
    w934757.w132905.v784864 (A := F) (i := RingHom.id F') (δ := δ) ⟨map_add δ, fun a b => by simp [mul_comm]⟩ Function.injective_id
      (fun x => (Module.forall_dual_apply_eq_zero_iff F _).1 fun l => by
        have e := d.sum_repr (l.compDer (δ.compAlgebraMap F))
        have := eq_zero_of_vecMul_eq_zero ht (v := d.repr (l.compDer (δ.compAlgebraMap F))) (funext fun b =>
          ((w993643 _ _ _).symm.trans (DFunLike.congr_fun e (t b))).trans ((congrArg l (z b)).trans (map_zero l)))
        exact (DFunLike.congr_fun e x).symm.trans (by simp [this])) (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨.mk (v := D) (Fintype.linearIndependent_iff.2 fun c e => congrFun (eq_zero_of_vecMul_eq_zero u (funext fun b =>
    (w993643 _ _ _).symm.trans (DFunLike.congr_fun e (algebraMap F F' (t b)))))) fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨(fun b => δ (algebraMap F F' (t b))) ᵥ* (of fun a b => D a (algebraMap F F' (t b)))⁻¹, sub_eq_zero.1 (kill _ fun b => ?_)⟩,
    fun a x => by rw [Module.Basis.mk_apply, hD]⟩
  rw [Derivation.sub_apply, w993643, sub_eq_zero]
  exact congrFun ((vecMul_vecMul _ _ _).trans (by rw [nonsing_inv_mul _ u.isUnit, vecMul_one])) b

theorem w210724 {F : Type} [Field F] {n : ℕ} (D : w183586 n F) (π : F ≃+* F) :
    ∃ c, ∀ t : Fin n → F, π (of fun a b => D a (t b)).det = c * (of fun a b => D a (π (t b))).det := by
  have ex : ∀ a, ∃ E : Derivation ℤ F F, ∀ x, E (π x) = π (D a x) := fun a =>
    ⟨.mk' (AddMonoidHom.mk' (fun x => π (D a (π.symm x))) (by simp)).toIntLinearMap fun x y => by simp,
      fun x => congrArg (fun y => π (D a y)) (π.symm_apply_apply x)⟩
  choose E hE using ex
  refine ⟨(of fun a r => D.repr (E a) r).det, fun t => (π.map_det _).trans ?_⟩
  rw [← det_mul]
  exact congrArg det (Matrix.ext fun a b => (hE a _).symm.trans ((DFunLike.congr_fun (D.sum_repr (E a)) (π (t b))).symm.trans (w993643 ..)))

theorem w515772 (T : w534253) (g : T.G) : ∃ π : T.F ≃+* T.F, ∀ a, T.φ (π a) = T.ext (T.ρ g).toRingEquiv (T.φ a) := by
  have k : ∀ a, ∃ j f f', T.v593690 j f ∧ T.v593690 j f' ∧ T.φ a = T.ι f / T.ι f' := fun a => (T.w101846 _).1 ⟨a, rfl⟩
  have ex : ∀ a, ∃ b, T.φ b = T.ext (T.ρ g).toRingEquiv (T.φ a) := fun a =>
    let ⟨j, f, f', p, q, e⟩ := k a
    (T.w101846 _).2 ⟨j, _, _, w230087 p, w230087 q, by rw [e, map_div₀, w584038, w584038]; rfl⟩
  choose π e using ex
  let π' : T.F →+* T.F := ⟨⟨⟨π, T.φ.injective (by simp [e])⟩, fun a b => T.φ.injective (by simp [e])⟩,
    T.φ.injective (by simp [e]), fun a b => T.φ.injective (by simp [e])⟩
  refine ⟨.ofBijective π' ⟨π'.injective, fun a => ?_⟩, e⟩
  obtain ⟨j, f, f', p, q, c⟩ := k a
  obtain ⟨b, t⟩ := (T.w101846 _).2 ⟨j, _, _, w230087 (g := g⁻¹) p, w230087 (g := g⁻¹) q, rfl⟩
  exact ⟨b, T.φ.injective ((e b).trans (by
    rw [t, c, map_div₀, w584038, w584038]; exact congrArg₂ (T.ι · / T.ι ·) (v074746 g f) (v074746 g f')))⟩

theorem w052926 (T : w534253) (t₀ : Fin T.n → T.F) (n : (of fun a b => T.d a (t₀ b)).det ≠ 0) (k : ∀ g t', (∀ b, T.φ (t' b) =
    T.ext (T.ρ g).toRingEquiv (T.φ (t₀ b))) → T.w907786 t' = T.ext (T.ρ g).toRingEquiv (T.w907786 t₀)) : T.w878729 := fun g => by
  refine ⟨fun a x => (congrArg (T.ev x) ((T.ρ g).commutes a)).trans ((T.ev x).commutes a), fun j f => w230087, fun t t' e => ?_⟩
  obtain ⟨π, p⟩ := w515772 T g
  obtain ⟨c, q⟩ := w210724 T.d π
  obtain rfl : t' = fun b => π (t b) := funext fun b => T.φ.injective ((e b).trans (p _).symm)
  have := k g _ fun b => p (t₀ b)
  have n' := pow_ne_zero T.k ((map_ne_zero T.φ).2 (right_ne_zero_of_mul ((q t₀).symm.trans_ne ((map_ne_zero π).2 n))))
  simp only [w907786, map_mul, map_pow, ← p, q, mul_pow, ← mul_assoc] at this ⊢
  rw [mul_right_cancel₀ n' this]

theorem w806261 {R H K : Type} [CommRing R] [CommRing H] [Algebra R H] [Field K] (δ : H →+* K) (U : ValuationSubring K)
    (k : ∀ r, δ (algebraMap R H r) ∈ U) {f : H} (i : IsIntegral R f) : δ f ∈ U := by
  let _ := (δ.comp (algebraMap R H)).toAlgebra
  exact v974137.T.w090660 (i.map_of_comp_eq (RingHom.id R) δ rfl) U k

variable {T : w534253} {m : T.w558391}

theorem w074208 (I : Fin (T.n + 1) → m.κ) : ∃ t : Fin T.n → T.F, ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) :=
  Classical.skolem.1 fun b => (T.w101846 _).2 ⟨1, _, _, m.w617143 _, m.w617143 _, rfl⟩

theorem w345001 (m : T.w558391) : ∃ t : Fin T.n → T.F, (of fun a b => T.d a (t b)).det ≠ 0 := by
  obtain ⟨x⟩ := w679305.w421220 T
  obtain ⟨I, n, -⟩ := m.w729444 x
  refine (w074208 I).imp fun t e z => n ?_
  have := m.jac I t e
  rw [w907786, z, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero, map_eq_zero_iff _ w644635] at this
  simp [this]

namespace w679305
variable (h : w679305 m)
abbrev w131897 := FractionRing h.w765278
abbrev w530770 : h.w765278 →+* h.w131897 := algebraMap _ _
abbrev w675108 (j : ℕ) (f : h.w765278) : Prop := w954675 j (h.w979494 · f)

theorem v979179 {j j' f f'} (a : h.w675108 j f) (b : h.w675108 j' f') : h.w675108 (j + j') (f * f') := fun s x => by
  simp only [map_mul, a s x, b s x]; ring

theorem w660582 (f : T.R) (x : T.X) : h.w979494 x (algebraMap T.R h.w765278 f) = T.ev x f :=
  h.w629282 f x

theorem w955664 {j f} (a : T.v593690 j f) : h.w675108 j (algebraMap T.R h.w765278 f) := fun s x => by
  simpa only [w660582] using a s x

theorem w950396 : Function.Injective (algebraMap T.R h.w765278) :=
  fun _ _ e => FaithfulSMul.algebraMap_injective T.R h.H (congrArg Subtype.val e)

def w539019 : Subfield h.w131897 where
  carrier := {a | ∃ j f g, h.w675108 j f ∧ h.w675108 j g ∧ a = h.w530770 f / h.w530770 g}
  mul_mem' := fun ⟨_, _, _, a, b, e⟩ ⟨_, _, _, a', b', e'⟩ =>
    ⟨_, _, _, h.v979179 a a', h.v979179 b b', by rw [e, e', map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨0, 1, 1, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  zero_mem' := ⟨0, 0, 0, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  neg_mem' := fun ⟨j, f, g, a, b, e⟩ => ⟨j, -f, g, fun s x => by simpa using a s x, b, by rw [e, map_neg, neg_div]⟩
  inv_mem' := fun _ ⟨j, f, g, a, b, e⟩ => ⟨j, g, f, b, a, by rw [e, inv_div]⟩
  add_mem' := fun ⟨j, f, g, a, b, e⟩ ⟨j', f', g', a', b', e'⟩ => by
    by_cases z : h.w530770 g = 0
    · exact ⟨j', f', g', a', b', by rw [e, z, div_zero, zero_add, e']⟩
    by_cases z' : h.w530770 g' = 0
    · exact ⟨j, f, g, a, b, by rw [e', z', div_zero, add_zero, e]⟩
    exact ⟨_, f * g' + g * f', _, fun s x => by simp only [map_add, h.v979179 a b' s x, h.v979179 b a' s x, mul_add],
      h.v979179 b b', by rw [e, e', div_add_div _ _ z z', map_add, map_mul, map_mul, map_mul]⟩
def v463679 : T.Ω →+* h.w131897 := IsFractionRing.lift (g := h.w530770.comp (algebraMap T.R h.w765278)) 
  ((IsFractionRing.injective h.w765278 h.w131897).comp h.w950396)

theorem w466664 (f : T.R) : h.v463679 (T.ι f) = h.w530770 (algebraMap T.R h.w765278 f) :=
  IsFractionRing.lift_algebraMap _ f

theorem w637632 (a : T.F) : h.v463679 (T.φ a) ∈ h.w539019 :=
  let ⟨j, _, _, p, q, e⟩ := (T.w101846 _).1 ⟨a, rfl⟩
  ⟨j, _, _, h.w955664 p, h.w955664 q, (congrArg h.v463679 e).trans ((map_div₀ _ _ _).trans (congrArg₂ _ (h.w466664 _) (h.w466664 _)))⟩

instance : Algebra T.F h.w539019 := ((h.v463679.comp T.φ).codRestrict h.w539019 h.w637632).toAlgebra

theorem w362915 : Algebra.IsAlgebraic T.F h.w539019 := ⟨fun ⟨_, j, f, g, a, b, rfl⟩ => by
  obtain ⟨γ, g1, g2, -⟩ := h.w868153
  obtain ⟨K, _, i, κ, hκ⟩ : ∃ (K : Type) (_ : Field K) (i : h.H →+* K) (κ : h.w131897 →+* K), ∀ f, κ (h.w530770 f) = i f.1 :=
    ⟨FractionRing h.H, _, algebraMap _ _, IsFractionRing.lift (g := (algebraMap h.H (FractionRing h.H)).comp h.w765278.val.toRingHom)
      ((IsFractionRing.injective h.H _).comp Subtype.val_injective), IsFractionRing.lift_algebraMap _⟩
  let _ : Algebra T.F K := (κ.comp (h.v463679.comp T.φ)).toAlgebra
  have n : i (algebraMap T.R h.H T.ν) ≠ 0 := (hκ (algebraMap T.R _ T.ν)).symm.trans_ne
    ((map_ne_zero κ).2 ((h.w466664 _).symm.trans_ne ((map_ne_zero _).2 ((map_ne_zero_iff _ w644635).2 T.w450665.1))))
  have k : ∀ f, h.w675108 j f → IsIntegral T.F (i f.1 * (i (algebraMap T.R h.H T.ν))⁻¹ ^ j) := fun f a => v974137.T.w566315 fun U u => by
    have := w806261 ((Polynomial.eval₂RingHom i (i (algebraMap T.R h.H T.ν))⁻¹).comp γ) U (fun r => by
      rw [RingHom.comp_apply, g2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      refine sum_mem fun l _ => ?_
      obtain ⟨c, e⟩ := (T.w101846 _).2 ⟨l, _, _, w279595 r l, one_mul l ▸ w524589 T.w450665.2 l, rfl⟩
      have : κ (h.v463679 (T.φ c)) ∈ U := u c
      rwa [e, map_div₀, map_div₀, map_pow, map_pow, map_pow, w466664, w466664, hκ, hκ, div_eq_mul_inv, ← inv_pow] at this) f.2
    rwa [RingHom.comp_apply, g1 j f.1 a, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at this
  refine (isAlgebraic_algHom_iff (⟨κ.comp h.w539019.subtype, fun _ => rfl⟩ : h.w539019 →ₐ[T.F] K) (κ.comp h.w539019.subtype).injective).1 ?_
  show IsAlgebraic T.F (κ (h.w530770 f / h.w530770 g))
  rw [map_div₀, hκ, hκ, ← mul_div_mul_right _ _ (pow_ne_zero j (inv_ne_zero n)), div_eq_mul_inv]
  exact ((k f a).mul (k g b).inv).isAlgebraic⟩

theorem v072991 : ∃ D : w183586 T.n h.w539019, ∀ a x, D a (algebraMap T.F h.w539019 x) = algebraMap T.F h.w539019 (T.d a x) :=
  have := h.w362915
  have := T.φ.charZero
  (w345001 m).elim (w586585 T.d)

attribute [local instance] Polynomial.algebra in
theorem v453658 (f : h.w765278) : ∃ (N : ℕ) (g : ℕ → h.w765278), (∀ j, h.w675108 j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j := by
  obtain ⟨γ, -, g2, w731638⟩ := h.w868153
  have i := Polynomial.isIntegral_iff_isIntegral_coeff.1 (IsIntegral.map_of_comp_eq (T.w868153 : T.R →+* Polynomial T.R) γ
    (RingHom.ext fun r => (g2 r).symm) f.2)
  exact ⟨_, fun j => ⟨_, i j⟩, (w731638 f).2.1, Subtype.ext ((w731638 f).2.2.trans (map_sum h.w765278.val (fun j => ⟨_, i j⟩) _).symm)⟩

theorem v777704 (s : Set h.w765278) (i : LinearIndepOn w340002 id s) : LinearIndepOn ℂ (fun f x => h.w979494 x f) s :=
  linearIndependent_iff'.2 fun t c e a b => (Module.forall_dual_apply_eq_zero_iff w340002 _).1 fun Λ =>
    linearIndependent_iff'.1 i t (fun a => Λ (c a)) (h.v341924 _ t c Subtype.val (h.inj _ _ fun x => by
      have := congrFun e x
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply] at this ⊢
      exact this) Λ) a b

theorem up : ∀ A ∈ h.v522024, (∀ B, A ≤ B → B ∈ h.v522024) ∧ (∀ B ∈ h.v522024, A ⊓ B ∈ h.v522024) ∧
    ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ h.v522024 := fun A ⟨B, b, E, l⟩ => by
  classical
  refine ⟨fun _ l' => ⟨B, b, E, l.trans l'⟩, fun A' ⟨B', b', E', l'⟩ => ⟨_, (T.up B b).2.1 B' b', E ∪ E', fun g a =>
    ⟨l ⟨a.1.1, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_left _ f.2⟩⟩,
      l' ⟨a.1.2, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_right _ f.2⟩⟩⟩⟩,
    fun g => ⟨_, (T.up B b).2.2 g, E.image (g • ·), ?_⟩⟩
  rintro _ ⟨⟨a, c, rfl⟩, k⟩
  refine ⟨a, l ⟨c, Subgroup.mem_iInf.2 fun f => ?_⟩, rfl⟩
  have : (g * a * g⁻¹) • g • f.1 = g • f.1 := Subgroup.mem_iInf.1 k ⟨_, Finset.mem_image_of_mem _ f.2⟩
  rwa [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff] at this

def w731930 : w534253 where
  X := T.X
  R := h.w765278
  ev := h.w979494
  w779923 := h.v453658
  ind := h.v777704
  Ω := h.w131897
  F := h.w539019
  φ := h.w539019.subtype
  w101846 a := ⟨fun ⟨b, e⟩ => e ▸ b.2, fun k => ⟨⟨a, k⟩, rfl⟩⟩
  G := T.G
  w067924 := T.w067924
  ρ := MulSemiringAction.toAlgAut T.G w340002 h.w765278
  w231077 g f x := (h.w395293 g f.1 _).trans (congrArg (h.ev · f.1) (inv_smul_smul g x))
  Op := h.v522024
  up := h.up
  w955998 f := ⟨_, ⟨m.Γ, m.op.1, {f}, le_rfl⟩, fun g a => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_singleton_self f⟩⟩
  n := T.n
  k := T.k
  kpos := T.kpos
  d := h.v072991.choose
  ν := algebraMap T.R _ T.ν
  w450665 := ⟨(map_ne_zero_iff _ h.w950396).2 T.w450665.1, h.w955664 T.w450665.2⟩
  h := Units.map (algebraMap T.F h.w539019).toMonoidHom T.h

theorem w760947 (t : Fin T.n → T.F) : (of fun a b => h.v072991.choose a (algebraMap T.F h.w539019 (t b))).det =
    algebraMap T.F h.w539019 (of fun a b => T.d a (t b)).det :=
  (congrArg det (Matrix.ext fun a b => h.v072991.choose_spec a (t b))).trans ((algebraMap T.F h.w539019).map_det _).symm

theorem w122363 (t : Fin T.n → T.F) (t' : Fin T.n → h.w539019) (e : ∀ b, (t' b).1 = h.v463679 (T.φ (t b))) : h.w731930.w907786 t' = h.v463679 (T.w907786 t) := by
  obtain rfl : t' = fun b => algebraMap T.F h.w539019 (t b) := funext fun b => Subtype.ext (e b)
  show h.w530770 (algebraMap T.R _ T.ν) * (algebraMap T.F h.w539019 T.h * (of fun a b => h.v072991.choose a (algebraMap T.F h.w539019 (t b))).det ^ T.k).1 = _
  rw [w760947, ← map_pow, ← map_mul (algebraMap T.F h.w539019), w907786, map_mul h.v463679, w466664]
  rfl

theorem v759079 (g : T.G) (f : T.R) : g • algebraMap T.R h.w765278 f = algebraMap T.R h.w765278 (T.ρ g f) :=
  Subtype.ext (h.w430495 g f)

theorem v745273 (c : T.w878729) : h.w731930.w878729 := by
  obtain ⟨t, n⟩ := w345001 m
  refine w052926 h.w731930 (fun b => algebraMap T.F h.w539019 (t b)) ((h.w760947 t).trans_ne ((map_ne_zero _).2 n)) fun g t' e => ?_
  have k : ∀ a, h.w731930.ext (h.w731930.ρ g).toRingEquiv (h.v463679 a) = h.v463679 (T.ext (T.ρ g).toRingEquiv a) :=
    RingHom.congr_fun (f := (h.w731930.ext (h.w731930.ρ g).toRingEquiv).toRingHom.comp h.v463679)
      (g := h.v463679.comp (T.ext (T.ρ g).toRingEquiv).toRingHom) (IsFractionRing.ringHom_ext (A := T.R) fun f =>
        ((congrArg _ (h.w466664 f)).trans ((w584038 (T := h.w731930) _ _).trans (congrArg h.w530770 (h.v759079 g f)))).trans
          ((congrArg h.v463679 (w584038 _ f)).trans (h.w466664 _)).symm)
  obtain ⟨π, p⟩ := w515772 T g
  exact (h.w122363 (fun b => π (t b)) t' fun b => (e b).trans ((k _).trans (congrArg h.v463679 (p _).symm))).trans
    ((congrArg h.v463679 ((c g).2.2 t _ fun b => p _)).trans ((congrArg _ (h.w122363 t _ fun _ => rfl)).trans (k _)).symm)

abbrev r : T.R →ₐ[w340002] h.w765278 := IsScalarTower.toAlgHom w340002 T.R h.w765278

theorem w729444 (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (k : ∃! τ, T.w169058 x t₀ t τ) :
    ∃! τ, h.w731930.w169058 x (h.r t₀) (fun b => h.r (t b)) τ := by
  obtain ⟨τ, ⟨a, b, c⟩, u⟩ := k
  let _ := τ.toRingHom.toAlgebra
  have : FaithfulSMul T.R h.w765278 := (faithfulSMul_iff_algebraMap_injective ..).2 h.w950396
  obtain ⟨ψ, p, q⟩ := w406202 (σ := Fin T.n) (fun f => (a f).trans (h.w660582 f x).symm) (h.v807956 x)
  refine ⟨⟨ψ.toRingHom, fun s => (ψ.commutes (algebraMap w340002 T.R s)).symm.symm.trans (τ.commutes s) ▸ congrArg ψ (h.r.commutes s).symm⟩,
    ⟨p, (ψ.commutes _).trans (b.trans (congrArg _ (h.w660582 _ x).symm)), fun l => (ψ.commutes _).trans
      ((c l).trans (congrArg (MvPowerSeries.C · + _) (h.w660582 _ x).symm))⟩, fun χ ⟨a', b', c'⟩ => AlgHom.ext fun f => ?_⟩
  exact AlgHom.congr_fun (q ⟨χ.toRingHom, AlgHom.congr_fun (u (χ.comp h.r) ⟨fun f => (a' _).trans (h.w660582 f x),
    b'.trans (congrArg _ (h.w660582 _ x)), fun l => (c' l).trans (congrArg (MvPowerSeries.C · + _) (h.w660582 _ x))⟩)⟩ a') f

theorem w184106 {A : Subgroup T.G} {f : T.R} : h.r f ∈ h.w731930.v062926 A ↔ f ∈ T.v062926 A :=
  forall₂_congr fun g _ => (Eq.congr_left (h.v759079 g f)).trans h.w950396.eq_iff

def w457948 : h.w731930.w558391 where
  κ := m.κ
  z i := h.r (m.z i)
  w617143 i := h.w955664 (m.w617143 i)
  Γ := m.Γ
  op := ⟨⟨_, m.op.1, ∅, inf_le_left⟩, fun _ => h.v498322⟩
  full f := by
    have e : Algebra.adjoin w340002 (Set.range fun i => h.r (m.z i)) = (Algebra.adjoin w340002 (Set.range m.z)).map h.r := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    exact ⟨fun k => (h.w279777 fun g => k g.1 g.2).elim fun a t => e.ge ⟨a, (m.full a).1 (h.w184106.1
      (t.symm.subst (motive := (· ∈ h.w731930.v062926 m.Γ)) k)), t⟩, fun k => (e.le k).elim fun a t =>
        t.2.subst (motive := (· ∈ h.w731930.v062926 m.Γ)) (h.w184106.2 ((m.full a).2 t.1))⟩
  free := m.free
  sep A o l x x' k := by
    obtain ⟨g, a, rfl⟩ := m.sep _ m.op.1 le_rfl x x' fun f c =>
      (h.w660582 f x').symm.trans ((k _ (h.w184106.2 fun g b => c g (l b))).trans (h.w660582 f x))
    exact ⟨g, h.v709014 o l a x k, rfl⟩
  e := m.e
  χ := m.χ
  w872670 := m.w872670
  w715738 w := (exists_congr fun x => Eq.congr_right (funext fun i => h.w660582 _ x)).trans ((m.w715738 w).trans (and_congr_right'
    (forall_congr' fun P => imp_congr_left ((map_eq_zero_iff h.r h.w950396).symm.trans
      (Eq.congr_left (MvPolynomial.comp_aeval_apply _ _ _))))))
  J I := h.r (m.J I)
  jac I t' e := by
    obtain ⟨t, k⟩ := w074208 (m := m) I
    have := congrArg h.v463679 (m.jac I t k)
    rw [map_mul, map_pow, w466664, w466664, ← h.w122363 t t' fun b => (e b).trans (by rw [k, map_div₀, w466664, w466664]; rfl)] at this
    exact this
  w353905 I := h.w184106.2 (m.w353905 I)
  w729444 x := (m.w729444 x).imp fun I k => ⟨((congrArg (h.w979494 x) (map_mul h.r _ _).symm).trans (h.w660582 _ x)).trans_ne k.1, h.w729444 x _ _ k.2⟩
def ext : Ext m h.w457948 where
  x := .refl _
  g := .refl _
  r := h.r
  κ := .refl _
  n := rfl
  act y := ⟨fun _ => rfl, fun _ => rfl, (h.w660582 · y)⟩
  w457948 := ⟨fun _ => rfl, fun _ => Iff.rfl, fun c => (congrArg (· ∈ m.χ) Finsupp.mapDomain_id).symm.to_iff, fun _ => rfl⟩

end w679305
end w581521.w243304.w269095
