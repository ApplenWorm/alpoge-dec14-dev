import P.M23159
import P.M20496

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v132643.W
open MvPolynomial Set Function Matrix w581521.w934757 w581521.w397618
variable {a : w272355} {A B : Subgroup a.G} {w w' k j : ℕ} {f g f' g' h : a.H} {κ : Type} {θ : κ → a.H} {γ : a.G}

scoped instance : IsAlgClosed w340002 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem w733208 (h : ∀ y, a.ev y f = 0) : f = 0 := a.den f fun y _ => h y
theorem w421220 (a : w272355) : Nonempty a.Y := by_contra fun n => one_ne_zero (w733208 (f := 1) fun y => (n ⟨y⟩).elim)
theorem w186267 (u : a.w387038 A w f) (v : a.w387038 A w' g) : a.w387038 A (w + w') (f * g) := fun γ m => by
  rw [pow_add, map_mul, mul_mul_mul_comm, u γ m, v γ m]
theorem w638585 (u : a.w387038 A w f) (n : ℕ) : a.w387038 A (w * n) (f ^ n) := fun γ m => by rw [pow_mul, map_pow, ← mul_pow, u γ m]
theorem w135963 (u : a.w387038 A w f) (l : B ≤ A) : a.w387038 B w f := fun γ m => u γ (l m)
theorem w912794 [Finite κ] (u : ∀ i, a.w387038 A w (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    a.w387038 A (w * j) (aeval θ P) := fun γ m => by
  rw [pow_mul, mul_comm, show a.π γ (aeval θ P) = _ from comp_aeval_apply θ (a.π γ).toAlgHom P, ← w176056 p]
  exact congrArg (aeval · P) (_root_.funext fun i => (mul_comm _ _).trans (u i γ m))
theorem w156258 (b : a.w053045 A w θ) (i : κ) : a.w387038 A w (θ i) :=
  mul_one w ▸ (b.full 1 _).2 ⟨X i, isHomogeneous_X ℂ i, (aeval_X θ i).symm⟩
def w297251 (A : Subgroup a.G) (w : ℕ) (f g : a.H) : Prop :=
  (A ∈ a.Op ∧ a.w387038 A w g ∧ g ≠ 0) ∧ a.w387038 A w f ∧ ∀ y ∈ a.cm, a.ev y f / a.ev y g ∈ w340002
theorem w297251.mul (u : w297251 A w f g) (v : w297251 B w' f' g') : w297251 (A ⊓ B) (w + w') (f * f') (g * g') :=
  ⟨⟨(a.up A u.1.1).2.1 B v.1.1, w186267 (w135963 u.1.2.1 inf_le_left) (w135963 v.1.2.1 inf_le_right), mul_ne_zero u.1.2.2 v.1.2.2⟩,
    w186267 (w135963 u.2.1 inf_le_left) (w135963 v.2.1 inf_le_right), fun y m => by
      rw [map_mul, map_mul, mul_div_mul_comm]; exact mul_mem (u.2.2 y m) (v.2.2 y m)⟩
theorem w069238 (u : A ∈ a.Op ∧ a.w387038 A w g ∧ g ≠ 0) : w297251 A w g g := ⟨u, u.2.1, fun y _ => by
  by_cases z : a.ev y g = 0 <;> simp [z]⟩
theorem w297251.add (u : w297251 A w f g) (v : w297251 A w f' g) : w297251 A w (f + f') g := ⟨u.1, fun γ m => by
  rw [map_add, mul_add, u.2.1 γ m, v.2.1 γ m], fun y m => by rw [map_add, add_div]; exact add_mem (u.2.2 y m) (v.2.2 y m)⟩
structure v568754 (a : w272355) where
  M : Type
  [w524152 : Field M]
  [aH : Algebra a.H M]
  [fr : IsFractionRing a.H M]
  [w046811 : Algebra ℂ M]
  [t1 : IsScalarTower ℂ a.H M]
  F : Type
  [w461042 : Field F]
  [w020604 : Algebra w340002 F]
  [w243174 : Algebra F M]
  [t2 : IsScalarTower w340002 F M]
  mem : ∀ x, x ∈ (algebraMap F M).range ↔ ∃ A w f g, w297251 A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f
  δ : Fin a.n → M → M
  w107538 : ∀ p, w132905 (RingHom.id M) (δ p) ∧ ∀ f, δ p (algebraMap a.H M f) = algebraMap a.H M (a.d p f)
  ρ : a.G →* (M ≃ₐ[ℂ] M)
  w677902 : ∀ γ f, ρ γ (algebraMap a.H M f) = algebraMap a.H M (a.π γ f)
attribute [instance] v568754.w524152 v568754.aH v568754.fr v568754.w046811 v568754.t1 v568754.w461042 v568754.w020604 v568754.w243174 v568754.t2
theorem w612853 (o : A ∈ a.Op) : Nonempty (v568754 a) := by
  let M := FractionRing a.H
  have n := IsFractionRing.injective a.H M
  have := charZero_of_injective_algebraMap (algebraMap ℂ M).injective
  choose ψ e using fun p => w132905.hom (i := algebraMap a.H M) (δ := fun f => algebraMap a.H M (a.d p f))
    ⟨by simp, by simp [mul_comm]⟩
  choose δ d1 d2 using fun p => w974392 n (ψ p) fun f => (e p f).1
  let F : Subalgebra w340002 M :=
    { carrier := {x | ∃ A w f g, w297251 A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f}
      mul_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, u.mul v, by rw [map_mul, map_mul, ← p, ← q]; ring⟩
      add_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, (u.mul (w069238 v.1)).add ((w069238 u.1).mul v), by simp only [map_add, map_mul, ← p, ← q]; ring⟩
      algebraMap_mem' := fun c => ⟨A, 0, algebraMap ℂ _ c.1, 1, ⟨⟨o, fun _ _ => by simp, one_ne_zero⟩, fun _ _ => by simp,
        fun _ _ => by simp⟩, by rw [map_one, mul_one]; rfl⟩ }
  refine ⟨⟨M, F.toIntermediateField fun x ⟨A, w, f, g, u, p⟩ => ?_, fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2,
    fun u => ⟨⟨x, u⟩, rfl⟩⟩,
    δ, fun p => ⟨d1 p, fun f => (d2 p f).trans (e p f).2⟩, (IsFractionRing.fieldEquivOfAlgEquivHom ℂ M).comp a.π,
    fun γ f => IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ M M _ f⟩⟩
  by_cases z : x = 0
  · rw [z, _root_.inv_zero]
    exact zero_mem F
  exact ⟨A, w, g, f, ⟨⟨u.1.1, u.2.1, (map_ne_zero_iff _ n).1 (p ▸ mul_ne_zero z ((map_ne_zero_iff _ n).2 u.1.2.2))⟩, u.1.2.1,
    fun y m => inv_div (a.ev y f) _ ▸ inv_mem (u.2.2 y m)⟩, by rw [← p, inv_mul_cancel_left₀ z]⟩

namespace v568754
variable (S : v568754 a)
abbrev ι : a.H →+* S.M := algebraMap _ _
abbrev ψ : S.F →+* S.M := algebraMap _ _
theorem inj : Injective S.ι := IsFractionRing.injective _ _
theorem v164908 (h : f ≠ 0) : S.ι f ≠ 0 := (map_ne_zero_iff _ S.inj).2 h
instance : CharZero S.F := charZero_of_injective_algebraMap (algebraMap w340002 S.F).injective
theorem den (x : κ → S.F) (s : Finset κ) : ∃ A w g, (A ∈ a.Op ∧ a.w387038 A w g ∧ g ≠ 0) ∧
    ∀ i ∈ s, ∃ f, w297251 A w f g ∧ S.ψ (x i) * S.ι g = S.ι f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact let ⟨A, w, _, g, u, _⟩ := (S.mem 1).1 (one_mem _); ⟨A, w, g, u.1, nofun⟩
  | insert i s _ ih =>
    obtain ⟨A, w, g, u, h⟩ := ih
    obtain ⟨B, w', f', g', v, e⟩ := (S.mem _).1 ⟨x i, rfl⟩
    exact ⟨_, _, _, ((w069238 u).mul v).1, (Finset.forall_mem_insert ..).2 ⟨⟨_, (w069238 u).mul v, by
      rw [map_mul, map_mul, ← e, mul_left_comm]⟩, fun l m => (h l m).elim fun f p => ⟨_, p.1.mul (w069238 v.1), by
        rw [map_mul, map_mul, ← p.2, mul_assoc]⟩⟩⟩
theorem v731433 (c : ℂ) (f : a.H) : S.ι (c • f) = algebraMap ℂ S.M c * S.ι f :=
  (map_smul (IsScalarTower.toAlgHom ℂ a.H S.M) c f).trans (Algebra.smul_def _ _)
theorem w780582 (c : w340002) (x : S.F) : S.ψ (c • x) = algebraMap ℂ S.M c.1 * S.ψ x :=
  (map_smul (IsScalarTower.toAlgHom w340002 S.F S.M) c x).trans (Algebra.smul_def _ _)
theorem v424999 (Λ : ℂ →ₗ[w340002] w340002) : ∃ L : S.M →ₗ[S.F] S.F, w071842 Λ L := proj (fun _ s c x e Λ => by
  obtain ⟨A, w, g, u, h⟩ := S.den x s
  choose! f q p using h
  have r : ∀ c : _ → ℂ, S.ι (∑ i ∈ s, c i • f i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (x i)) * S.ι g := fun c => by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [S.v731433, ← p i m, mul_assoc]
  have z := S.inj ((r c).trans ((mul_eq_zero_of_left e _).trans (map_zero _).symm))
  have := (mul_eq_zero_iff_left u.2.2).1 (a.den (g * ∑ i ∈ s, (Λ (c i)).1 • f i) fun y m => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      choose! v w573381 using fun i (b : i ∈ s) => show ∃ v : w340002, a.ev y (f i) = v * a.ev y g from
        ⟨⟨_, (q i b).2.2 y m⟩, (div_mul_cancel₀ _ n).symm⟩
      have t : ∀ c : _ → ℂ, a.ev y (∑ i ∈ s, c i • f i) = (∑ i ∈ s, v i • c i) * a.ev y g := fun c => by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i b => by rw [map_smul, w573381 i b]; exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      have := congrArg Λ ((mul_eq_zero_iff_right n).1 ((t c).symm.trans (by rw [z, map_zero])))
      simp only [map_sum, map_smul, map_zero] at this
      exact (t _).trans (mul_eq_zero_of_left (by simpa [IntermediateField.smul_def] using congrArg Subtype.val this) _))))
  refine S.ψ.injective ((mul_left_inj' (S.v164908 u.2.2)).1 ?_)
  simp only [map_sum, w780582, ← r, this, map_zero, zero_mul]) Λ
theorem w392415 (θ : κ → a.H) (P : MvPolynomial κ ℂ) : S.ι (aeval θ P) = aeval (fun i => S.ι (θ i)) P :=
  comp_aeval_apply θ (IsScalarTower.toAlgHom ℂ a.H S.M) P
theorem v616128 (c : a.w415338 k) (x : Fin (a.n + 1) → S.F) : ¬ AlgebraicIndependent w340002 x := fun i => by
  obtain ⟨A, w, g, u, h⟩ := S.den x Finset.univ
  choose f q p using fun i => h i (Finset.mem_univ i)
  obtain ⟨j, P, p0, p1, p2⟩ := (c.2 A u.1).2 w (fun o => o.elim g f) (Option.rec u.2.1 fun i => (q i).2.1)
  obtain ⟨Λ, n⟩ := w500416 (k := w340002) ((aeval_X_left_apply P).trans_ne p0)
  obtain ⟨L, l⟩ := S.v424999 Λ
  refine w308761 (w440622 Λ p1) (fun z => n (by rw [z, map_zero])) (algebraicIndependent_iff.1 i _ ?_)
  rw [comp_aeval_apply, ← l.v751435, (mul_eq_zero_iff_right (pow_ne_zero j (S.v164908 u.2.2))).1 ((w176056 p1 _ _).symm.trans
    (Eq.trans (congrArg (aeval · P) (_root_.funext (Option.rec (by simp) fun i => by simp [p])))
      ((S.w392415 _ P).symm.trans ((congrArg _ p2).trans (map_zero _))))), map_zero]
def v407895 (t : Fin a.n → S.M) : S.M := (of fun p b => S.δ p (t b)).det
theorem v724479 (c : a.w415338 k) {t : Fin a.n → S.F} (h : S.v407895 (fun b => S.ψ (t b)) ≠ 0) : ∃ D, v405338 w340002 t D := by
  have i : AlgebraicIndependent w340002 t := .of_comp (IsScalarTower.toAlgHom w340002 S.F S.M) (w524362
    (D := fun b y => ∑ p, (of fun p b => S.δ p (S.ψ (t b)))⁻¹ b p * S.δ p y) (fun b => ⟨fun _ _ => by
      simp only [(S.w107538 _).1.1, mul_add, Finset.sum_add_distrib], fun _ _ => by
      simp only [(S.w107538 _).1.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]⟩)
    (fun _ c => Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ((congrArg _ (IsScalarTower.algebraMap_apply ℂ a.H S.M
      c.1)).trans (((S.w107538 p).2 _).trans (by simp)))) fun b c => (congrFun₂ (nonsing_inv_mul _ h.isUnit) b c).trans (by
        simp only [one_apply, eq_comm]))
  choose ψ e using fun b => w132905.hom (i := (aeval (R := w340002) t).toRingHom) (δ := fun p => aeval t (pderiv b p))
    ⟨by simp, by simp [mul_comm]⟩
  choose D d1 d2 using fun b => w974392 (i := (aeval (R := w340002) t).toRingHom) i (ψ b) fun p => (e b p).1
  exact ⟨D, fun y => by_contra fun n => S.v616128 c _ (((i.option_iff_transcendental y).2 n).comp _
    (_root_.finSuccEquiv a.n).injective), d1, fun b c => by
      simpa [e, pderiv_X, Pi.single_apply, apply_ite (aeval t)] using d2 b (X c)⟩
theorem w279780 (γ : a.G) (t : Fin a.n → S.M) : S.v407895 (fun b => S.ρ γ (t b)) = S.ι (a.j γ) * S.ρ γ (S.v407895 t) := by
  obtain ⟨B, e, h⟩ := a.ch γ
  have := charZero_of_injective_algebraMap (algebraMap ℂ a.H).injective
  rw [v407895, v407895, ← e, RingHom.map_det, AlgEquiv.map_det, ← det_mul]
  exact congrArg _ (Matrix.ext fun p b => sub_eq_zero.1 (w132905.v784864 (A := a.H) (i := (S.ρ γ).toRingEquiv.toRingHom)
    (δ := fun x => S.δ p (S.ρ γ x) - ∑ q, S.ι (B p q) * S.ρ γ (S.δ q x)) ⟨fun _ _ => by
      simp only [map_add, (S.w107538 _).1.1, mul_add, Finset.sum_add_distrib]; ring, fun _ _ => by
      simp [(S.w107538 _).1.2, mul_add, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        mul_left_comm (S.ι _)]
      ring⟩ (S.ρ γ).injective (fun f => by simp [S.w677902, (S.w107538 _).2, h])
    ((IsLocalization.isAlgebraic S.M (nonZeroDivisors a.H)).1 _)))
theorem w141028 {f : Fin (a.n + 1) → a.H} (n : f 0 ≠ 0) {u : Fin (a.n + 1) → S.F} (h : ∀ i, S.ψ (u i) * S.ι (f 0) = S.ι (f i)) :
    S.ι (a.v778588 f) = S.ι (f 0) ^ (a.n + 1) * S.v407895 fun b => S.ψ (u b.succ) := by
  rw [v407895, ← w276288 S.δ (fun p => (S.w107538 p).1) (fun i => S.ψ (u i)) ((mul_eq_right₀ (S.v164908 n)).1 (h 0)), w272355.v778588, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i l => by cases l using Fin.cases <;> simp [h, (S.w107538 _).2])
theorem v343061 (b : a.w053045 A w θ) {l : κ} (n : θ l ≠ 0) (i : κ) : ∃ u, S.ψ u * S.ι (θ l) = S.ι (θ i) :=
  ((S.mem (S.ι (θ i) / S.ι (θ l))).2 ⟨A, w, _, _, ⟨⟨b.op.1, w156258 b l, n⟩, w156258 b i, fun y m => b.alg y m i l⟩,
    div_mul_cancel₀ _ (S.v164908 n)⟩).imp fun u e => by rw [e, div_mul_cancel₀ _ (S.v164908 n)]
end v568754

structure w649985 (a : w272355) (k : ℕ) extends v568754 a where
  cof : a.w415338 k
  t : Fin a.n → F
  D : Fin a.n → F → F
  co : v405338 w340002 t D
  ω : M
  w322938 : ω ≠ 0 ∧ ω = tov568754.v407895 fun b => tov568754.ψ (t b)
  w692588 : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')
  π : a.G → F →+* F
  w799196 : ∀ γ x, tov568754.ψ (π γ x) = ρ γ (tov568754.ψ x)
theorem w481847 (b : a.w053045 A w θ) : ∃ I, θ (I 0) ≠ 0 ∧ a.v778588 (θ ∘ I) ≠ 0 := (w421220 a).elim fun y => (b.wz y).imp fun _ n =>
  mul_ne_zero_iff.1 fun z => n (by rw [z, map_zero])
theorem w452934 (c : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')) (γ : a.G) (y : a.Y) : a.ev y (a.j γ) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, ← c.2 γ γ⁻¹, mul_inv_cancel, c.1, map_one])
theorem w587099 (γ : a.G) (f : a.H) (y : a.Y) : a.ev y (a.π γ f) = a.ev (γ⁻¹ • y) f := by rw [← a.w151792 γ f, smul_inv_smul]
theorem w335947 (c : a.w415338 k) : Nonempty (w649985 a k) := by
  obtain ⟨Γ, w, r, e, θ, b, -⟩ := c.1
  obtain ⟨S⟩ := w612853 b.op.1
  obtain ⟨I, n, n'⟩ := w481847 b
  choose u hu using S.v343061 b n
  have o := right_ne_zero_of_mul ((S.w141028 (f := θ ∘ I) n fun i => hu (I i)).symm.trans_ne (S.v164908 n'))
  obtain ⟨D, co⟩ := S.v724479 c o
  have q : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ') := ⟨S.inj (mul_right_cancel₀ o (by
    simpa using (S.w279780 1 _).symm)), fun γ γ' => S.inj (mul_right_cancel₀ ((map_ne_zero (S.ρ (γ * γ'))).2 o) (by
      rw [← S.w279780, map_mul S.ρ, map_mul, ← S.w677902, AlgEquiv.mul_apply, mul_assoc, ← map_mul (S.ρ γ), ← S.w279780, ← S.w279780]
      rfl))⟩
  have s : ∀ γ A w f, a.w387038 A w f → a.w387038 (A.map (MulAut.conj γ).toMonoidHom) w (a.j γ ^ w * a.π γ f) := by
    rintro γ A w f h _ ⟨β, m, rfl⟩
    rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, ← q.2, ← AlgEquiv.mul_apply, ← map_mul a.π,
      show (MulAut.conj γ).toMonoidHom β * γ = γ * β from inv_mul_cancel_right _ _, q.2, map_mul a.π, AlgEquiv.mul_apply,
      mul_pow, mul_assoc, ← map_pow, ← map_mul, h β m]
  choose π p using fun γ => v236714 S.ψ.injective ((S.ρ γ).toRingEquiv.toRingHom.comp S.ψ) fun x => by
    obtain ⟨A, w, f, g, v, e⟩ := (S.mem _).1 ⟨x, rfl⟩
    refine (S.mem _).2 ⟨_, w, _, _, ⟨⟨(a.up A v.1.1).2.2 γ, s γ A w g v.1.2.1, mul_ne_zero (pow_ne_zero _ fun z =>
      (w421220 a).elim fun y => w452934 q γ y (by rw [z, map_zero])) ((map_ne_zero_iff _ (a.π γ).injective).2 v.1.2.2)⟩,
      s γ A w f v.2.1, fun y m => ?_⟩, ?_⟩
    · rw [map_mul, map_mul, map_pow, mul_div_mul_left _ _ (pow_ne_zero _ (w452934 q γ y)), w587099, w587099]
      exact v.2.2 _ (a.w483388 _ y m)
    · rw [map_mul, map_mul, ← S.w677902, ← S.w677902, ← e, map_mul, mul_left_comm]
      rfl
  exact ⟨⟨S, c, _, D, co, _, ⟨o, rfl⟩, q, π, p⟩⟩

namespace w649985
variable (S : w649985 a k)
def v409239 (y : Fin a.n → S.F) : S.F := (of fun p b => S.D p (y b)).det
def v511422 (π : S.F →+* S.F) : S.F := S.v409239 fun b => π (S.t b)
theorem w439131 (π : S.F →+* S.F) (y : Fin a.n → S.F) : S.v409239 (fun b => π (y b)) = S.v511422 π * π (S.v409239 y) :=
  S.co.det (δ := fun p y => S.D p (π y)) (fun p => ⟨by simp [(S.co.w107538 p).1], by simp [(S.co.w107538 p).2]⟩) π.injective y
theorem w619518 {π : S.F →+* S.F} (h : ∀ b, π (S.t b) = S.t b) : S.v511422 π = 1 :=
  (congrArg det (Matrix.ext fun p b => by simp [h, S.co.dt, one_apply, eq_comm])).trans det_one
theorem w404621 (y : Fin a.n → S.F) : S.v407895 (fun b => S.ψ (y b)) = S.ω * S.ψ (S.v409239 y) := S.w322938.2 ▸
  S.co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.w107538 p).1.1], by simp [(S.w107538 p).1.2]⟩) S.ψ.injective y
def w279498 (w : ℕ) (x : S.F) (h : a.H) : Prop := S.ι h = S.ψ x * S.ω ^ w
variable {S} {x x' : S.F} {v : κ → S.F}
theorem w279498.mul (u : S.w279498 w x f) (v : S.w279498 w' x' g) : S.w279498 (w + w') (x * x') (f * g) := by
  rw [w279498, map_mul, map_mul, u, v]; ring
theorem w279498.pow (u : S.w279498 w x f) (n : ℕ) : S.w279498 (w * n) (x ^ n) (f ^ n) := by rw [w279498, map_pow, map_pow, u]; ring
theorem w279498.v121055 (u : S.w279498 w x f) (v : S.w279498 w x' g) : S.w279498 w (x - x') (f - g) := by rw [w279498, map_sub, map_sub, u, v, sub_mul]
theorem w279498.eq (u : S.w279498 w x f) (v : S.w279498 w x' g) : f = g ↔ x = x' := by
  rw [← S.inj.eq_iff, u, v, mul_left_inj' (pow_ne_zero _ S.w322938.1), S.ψ.injective.eq_iff]
theorem w279498.z (u : S.w279498 w x f) : f = 0 ↔ x = 0 := u.eq (by simp [w279498])
theorem v210418 (u : ∀ i, S.w279498 w (v i) (θ i)) (s : Finset κ) (c : κ → ℂ) :
    S.ι (∑ i ∈ s, c i • θ i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (v i)) * S.ω ^ w := by
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [S.v731433, u, mul_assoc]
theorem w493193 (u : ∀ i, S.w279498 w (v i) (θ i)) (s : Finset κ) (c : κ → w340002) :
    S.w279498 w (∑ i ∈ s, c i • v i) (∑ i ∈ s, algebraMap w340002 ℂ (c i) • θ i) := (v210418 u s _).trans (by
  simp only [map_sum, S.w780582]; rfl)
theorem w653068 [Finite κ] (u : ∀ i, S.w279498 w (v i) (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    S.ι (aeval θ P) = aeval (fun i => S.ψ (v i)) P * S.ω ^ (w * j) := by
  rw [S.w392415, pow_mul, ← w176056 p]
  exact congrArg (aeval · P) (_root_.funext u)
theorem w613217 (v : κ → S.F) (Q : MvPolynomial κ w340002) : aeval (fun i => S.ψ (v i)) (map (algebraMap w340002 ℂ) Q) = S.ψ (aeval v Q) :=
  (aeval_map_algebraMap ℂ _ Q).trans (comp_aeval_apply v (IsScalarTower.toAlgHom w340002 S.F S.M) Q).symm
theorem w279498.v276258 (u : S.w279498 w x f) (γ : a.G) : S.w279498 w (S.π γ x * S.v511422 (S.π γ) ^ w) (a.j γ ^ w * a.π γ f) := by
  have := S.w279780 γ fun b => S.ψ (S.t b)
  simp only [← S.w799196, S.w404621 fun b => S.π γ (S.t b), ← S.w322938.2] at this
  rw [w279498, map_mul, map_pow, ← S.w677902, u, map_mul, map_pow, mul_left_comm, ← mul_pow, ← this, map_mul, map_pow, S.w799196, v511422]
  ring
theorem v341924 (u : ∀ i, S.w279498 w (v i) (θ i)) {s : Finset κ} {c : κ → ℂ} (h : ∑ i ∈ s, c i • θ i = 0) (Λ : ℂ →ₗ[w340002] w340002) :
    ∑ i ∈ s, Λ (c i) • v i = 0 := by
  obtain ⟨L, l⟩ := S.v424999 Λ
  simpa only [map_sum, l _ _, map_zero] using congrArg L ((mul_eq_zero_iff_right (pow_ne_zero w S.w322938.1)).1
    ((v210418 u s c).symm.trans (by rw [h, map_zero])))
variable (S)
theorem v381367 [Finite κ] (b : a.w053045 A w θ) : ∃ v : κ → S.F, (∀ i, S.w279498 w (v i) (θ i)) ∧ ∃ E : Finset w340002, ∀ π : S.F →+* S.F,
    (∀ c ∈ E, π (algebraMap w340002 _ c) = algebraMap w340002 _ c) → (∀ i l u, θ l ≠ 0 → S.ψ u * S.ι (θ l) = S.ι (θ i) → π u = u) →
      ∀ i, π (v i) * S.v511422 π ^ w = v i := by
  obtain ⟨I, n, n'⟩ := w481847 b
  choose u hu using S.v343061 b n
  obtain ⟨Q, q, e⟩ := b.w619114 I
  have e1 : _ = S.ι (θ (I 0)) ^ _ * _ := S.w141028 (f := θ ∘ I) n fun i => hu (I i)
  have e2 := congrArg S.ι e
  rw [S.w392415, ← _root_.funext hu, w176056 (q.map _), w613217, map_pow] at e2
  have q0 := left_ne_zero_of_mul (e2.symm.trans_ne (pow_ne_zero _ (S.v164908 n')))
  rw [e1, S.w404621, mul_pow, ← pow_mul, pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ (S.v164908 n))] at e2
  refine ⟨fun i => u i / aeval u Q * S.v409239 (fun b => u (I b.succ)) ^ w, fun i => ?_, Q.coeffs, fun π c r i => ?_⟩
  · rw [w279498, map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm _ S.ω, e2, map_div₀, ← mul_assoc, div_mul_cancel₀ _ q0, hu]
  have p := fun i => r i _ _ n (hu i)
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm (π _) (S.v511422 π), ← S.w439131, map_div₀, aeval_def, eval₂_eq, map_sum,
    Finset.sum_congr rfl fun d m => by rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]]
  simp only [p, map_prod, map_pow]
theorem v885041 : 0 < k ∧ ∃ Γ ∈ a.Op, ∃ x h, x ≠ 0 ∧ S.w279498 k x h ∧ a.w387038 Γ k h := by
  obtain ⟨Γ, w, r, e, θ, b, rfl⟩ := S.cof.1
  obtain ⟨v, u, -⟩ := S.v381367 b
  obtain ⟨I, n, -⟩ := w481847 b
  exact ⟨mul_pos b.op.2 e.succ_pos, Γ, b.op.1, _, _, pow_ne_zero _ (mt (u _).z.2 n), (u _).pow _, w638585 (w156258 b _) _⟩
theorem v387518 (o : A ∈ a.Op) (m : a.w387038 A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.w279498 (k * j) (x i) (h i)) ∧ f = ∑ i, c i • h i := by
  obtain ⟨-, Γ, o', x, h, x0, r, m'⟩ := S.v885041
  obtain ⟨B, l, w, n, θ, b⟩ := (S.cof.2 _ ((a.up A o).2.1 Γ o')).1
  obtain ⟨v, u, -⟩ := S.v381367 b
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have m := w135963 m (l.trans inf_le_left)
  obtain ⟨P, p, e⟩ := (b.full (k * j) _).1 (mul_comm (k * j) _ ▸ w638585 m (w + 1))
  obtain ⟨P', p', e'⟩ := (b.full (k * j) (f * h ^ (w * j))).1 (by
    convert w186267 m (w638585 (w135963 m' (l.trans inf_le_right)) (w * j)) using 1; ring)
  have w322938 := S.w322938.1
  have := w566004 S.v424999 (G := {x | ∃ h, S.w279498 (k * j) x h}) (m := S.ι f / S.ω ^ (k * j)) (N := w + 1) (by
    have x1 := (map_ne_zero S.ψ).2 x0
    have := (congrArg S.ι e').trans (w653068 u p')
    rw [map_mul, map_pow, r] at this
    rw [show S.ι f / S.ω ^ (k * j) = aeval (fun i => S.ψ (v i)) P' * S.ψ (x ^ (w * j))⁻¹ by
      rw [map_inv₀, map_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ w322938) (pow_ne_zero _ x1)]
      refine mul_right_cancel₀ (pow_ne_zero (k * (w * j)) w322938) ?_
      linear_combination this, aeval_def, eval₂_eq, Finset.sum_mul]
    refine sum_mem fun d _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(∏ i ∈ d.support, v i ^ d i) * (x ^ (w * j))⁻¹, by simp⟩) fun Λ L q y z => by
      rw [div_pow, ← map_pow, e, w653068 u p, ← pow_mul, mul_comm (k * j), mul_div_cancel_right₀ _ (pow_ne_zero _ w322938), q.v751435] at z
      refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow w.succ_pos ?_
      rw [mul_pow, ← map_pow, z, ← pow_mul, mul_comm (k * j), ← w613217, ← w653068 u ((w440622 Λ p).map _)]
      exact isIntegral_algebraMap
  obtain ⟨l, c, y, z⟩ := Submodule.mem_span_set'.1 this
  choose x q q' using fun i => (y i).2
  choose h q using q
  refine ⟨l, c, x, h, q, S.inj ?_⟩
  rw [v210418 q, ← div_eq_iff (pow_ne_zero _ w322938), ← z]
  simp only [q', Algebra.smul_def]
theorem w195137 (o : A ∈ a.Op) (m : a.w387038 A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.w279498 (k * j) (x i) (h i) ∧ ∀ γ ∈ A, S.π γ (x i) * S.v511422 (S.π γ) ^ (k * j) = x i) ∧ f = ∑ i, c i • h i := by
  obtain ⟨l, c, x, h, q, rfl⟩ := S.v387518 o m
  obtain ⟨l', c', y, z⟩ := Submodule.mem_span_set'.1 (w264436 (k := w340002) Finset.univ c h)
  choose Λ e using fun i => (y i).2
  refine ⟨l', c', _, _, fun i => ⟨w493193 q Finset.univ fun l => Λ i (c l), fun γ u => (((w493193 q _ _).v276258 γ).eq
    (w493193 q _ _)).1 (sub_eq_zero.1 ?_)⟩, by simp only [e, z]⟩
  have r := fun l => ((q l).v276258 γ).v121055 (q l)
  simpa [smul_sub, Finset.mul_sum, -algebraMap_smul, -IntermediateField.algebraMap_apply] using (w493193 r _ _).z.2
    (v341924 r (s := Finset.univ) (c := c) (by simpa [smul_sub, Finset.mul_sum, sub_eq_zero] using m γ u) (Λ i))
theorem w312644 (x : S.F) : ∃ j b, b ≠ 0 ∧ (∃ h, S.w279498 (k * j) b h) ∧ ∃ h, S.w279498 (k * j) (x * b) h := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 S.v885041.1
  obtain ⟨l, c, y, h, q, z⟩ := S.v387518 u.1.1 (j := w) (mul_comm w _ ▸ w638585 u.1.2.1 (k + 1))
  obtain ⟨l', c', y', h', q', z'⟩ := S.v387518 u.1.1 (j := w) (f := f * g ^ k) (by
    convert w186267 u.2.1 (w638585 u.1.2.1 k) using 1; ring)
  obtain ⟨Λ, n⟩ := w901390 (k := w340002) (z.symm.trans_ne (pow_ne_zero _ u.1.2.2))
  obtain ⟨L, p⟩ := S.v424999 Λ
  refine ⟨w, _, mt (w493193 q _ _).z.2 n, ⟨_, w493193 q _ _⟩, _, (congrArg (S.w279498 _ · _) ?_).mp (w493193 q' .univ fun i => Λ (c' i))⟩
  simp only [← p _ _, ← map_sum]
  rw [← smul_eq_mul x, ← map_smul, Algebra.smul_def]
  refine congrArg L (mul_right_cancel₀ (pow_ne_zero ((k + 1) * w) S.w322938.1) ?_)
  rw [mul_assoc, ← v210418 q, ← v210418 q', ← z, ← z', map_mul, ← e, pow_succ', map_mul, mul_assoc]
end w649985

end w581521.v132643.W
