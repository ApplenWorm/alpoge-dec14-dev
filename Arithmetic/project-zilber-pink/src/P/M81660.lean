import P.M85110

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.P
open Matrix Complex MvPolynomial w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.H
open w581521.w234091 (v778588 SL w563233 w023450 w917721 w125699 w608540)
open w581521.w234091.w801962 (w047497)
open w581521.v783488 (w122178)
open w581521.v783488.w505966 (w683382 w686464)
open w810138.F (w340002 v343061)

section
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : w580425 A N) {ψ : A →ₐ[ℂ] A} {T T' P : w427199 N ℂ}
def w910061 (P : w427199 N ℂ) : w580425 A N := ⟨fun a => ∑ b, P b a • R.d b, R.ev⟩
theorem w305536 (P : w427199 N ℂ) (a : Fin N) (x : A) : (w910061 R P).d a x = ∑ b, P b a • R.d b x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := A) (M := A)) _ _) x).trans (Finset.sum_apply _ _ _)
def e721402 (f : Fin (N + 1) → A) : w427199 (N + 1) ℂ := (R.w874362 f).map R.ev
theorem w903784 (f : Fin (N + 1) → A) : R.ev (R.w874362 f).det = (e721402 R f).det := R.ev.map_det _
theorem w183874 (P : w427199 N ℂ) (f : Fin (N + 1) → A) : (w910061 R P).w874362 f = R.w874362 f * (w683382 1 0 P).map (algebraMap ℂ A) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [w580425.w874362, w683382, w305536, Algebra.smul_def, mul_comm]
theorem w062168 (P : w427199 N ℂ) (f : Fin (N + 1) → A) : ((w910061 R P).w874362 f).det = P.det • (R.w874362 f).det := by
  rw [w183874, det_mul, ← (algebraMap ℂ A).mapMatrix_apply, ← RingHom.map_det, w686464, one_mul, Algebra.smul_def, mul_comm]
theorem w914547 (P : w427199 N ℂ) (f : Fin (N + 1) → A) : e721402 (w910061 R P) f = e721402 R f * w683382 1 0 P := by
  rw [e721402, w183874, Matrix.map_mul, Matrix.map_map]
  exact congrArg _ (Matrix.ext fun _ _ => R.ev.commutes _)
theorem w820187 (z : ℂ) (f : Fin (N + 1) → A) : (R.w874362 fun i => z • f i) = z • R.w874362 f :=
  Matrix.ext fun i j => Fin.cases rfl (fun a => (R.d a).map_smul z (f i)) j
theorem w627130 (f : Fin (N + 1) → A) (g : A) : (R.w874362 f).det * g = ∑ r, (R.w874362 (Function.update f r g)).det * f r ∧
    ∀ a, (R.w874362 f).det * R.d a g = ∑ r, (R.w874362 (Function.update f r g)).det * R.d a (f r) := by
  have := fun j => congrFun (mulVec_cramer (R.w874362 f)ᵀ (Fin.cons g fun p => R.d p g)) j
  simp only [mulVec, dotProduct, cramer_transpose_apply, det_transpose, Pi.smul_apply, smul_eq_mul, transpose_apply,
    show ∀ r, (R.w874362 f).updateRow r (Fin.cons g fun p => R.d p g) = R.w874362 (Function.update f r g) from fun r =>
      (Function.comp_update (fun g => (Fin.cons g fun p => R.d p g : Fin (N + 1) → A)) f r g).symm, mul_comm (R.w874362 f _ _)] at this
  exact ⟨(this 0).symm, fun a => (this a.succ).symm⟩
theorem w496401 (z : ℂ) : ∀ w x, R.w324956 w (z • x) = z * R.w324956 w x
  | [], x => map_smul R.ev z x
  | a :: w, x => (congrArg (R.w324956 w) ((R.d a).map_smul z x)).trans (w496401 z w _)
variable {R}
theorem w818952 (h : R.Sub ψ T) (e : T * P = P * T') : (w910061 R P).Sub ψ T' := fun x => ⟨(h x).1, fun a => by
  simp only [w305536, (h x).2, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b l => (T' b a * P l b) • ψ (R.d l x))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  exact congrArg (· • _) (by simpa only [mul_apply, mul_comm] using congrFun₂ e l a)⟩
theorem w291233 (h : R.Sub ψ T) (f : Fin (N + 1) → A) : (e721402 R fun i => ψ (f i)) = e721402 R f * w683382 1 0 T := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [e721402, w580425.w874362, w683382, (h _).1, (h _).2, mul_comm]
theorem w872238 {Λ : Fin N → ℂ} (h : R.Sub ψ (diagonal Λ)) : ∀ w x, R.w324956 w (ψ x) = (w.map Λ).prod * R.w324956 w x
  | [], x => (h x).1.trans (one_mul _).symm
  | a :: w, x => by
    rw [w580425.w324956, w580425.w324956, (h x).2, Finset.sum_eq_single a (fun b _ n => by rw [diagonal_apply_ne _ n, zero_smul]) (by simp),
      w496401, w872238 h w, diagonal_apply_eq, List.map_cons, List.prod_cons, mul_assoc]
theorem w191094 {A' σ : Type} [CommRing A'] [Algebra ℂ A'] (φ : A →ₐ[ℂ] A') (f : σ → A) (p : MvPolynomial σ ℂ) :
    φ (aeval f p) = aeval (fun i => φ (f i)) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
end

theorem proj (κ : Type) {n : ℂ} (n0 : n ≠ 0) : ∃ (l : ℂ → ℂ) (Λ : MvPolynomial κ ℂ → MvPolynomial κ w340002), l n = 1 ∧
    (∀ x a, w123946 a → l (x * a) = l x * a) ∧ ∀ P, (∀ e, P.IsHomogeneous e → (map w340002.subtype (Λ P)).IsHomogeneous e) ∧
      ∀ v : κ → ℂ, (∀ i, w123946 (v i)) → eval v (map w340002.subtype (Λ P)) = l (eval v P) := by
  classical
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton w340002 ℂ n).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton w340002 n0)
  have m : ∀ x a, w123946 a → (l (x * a) : ℂ) = l x * a := fun x a h => by
    rw [mul_comm, mul_comm _ a]; exact congrArg Subtype.val (l.map_smul ⟨a, w556295.2 h⟩ x)
  refine ⟨fun x => l x, fun P => ∑ ν ∈ P.support, monomial ν (l (P.coeff ν)),
    congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l n = 1), m, fun P => ⟨fun e h => .map (.sum _ _ _ fun ν a =>
      isHomogeneous_monomial _ (h.degree_eq_sum_deg_support a).symm) _, fun v h => ?_⟩⟩
  beta_reduce
  rw [eval_eq v P, map_sum, map_sum, map_sum l, AddSubmonoidClass.coe_finset_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_monomial, eval_monomial, m _ _ (w556295.1 (prod_mem fun i _ => _root_.pow_mem (w556295.2 (h i)) _))]
  rfl

variable {D : w063846} {C : D.v410370} (c : w122178 D) {k k' M : ℕ} {α : w427199 D.n ℚ} {x y : w295602 D.n ℝ} {ζ z : ℂ}
  (a2 : w810138.F.w410957) (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) (lv : w581521.F.w249175) (w924829 : w581521.F.w311857) (w059456 : w581521.F.w406020) (w858088 : w581521.F.w600746)
  (wo : v783488.w580855) (wz : w023450) (w732350 : w563233) (sl : SL) (pc : w234091.w516496) (hk : w234091.w678707)
include w059456
include c w924829 in
theorem den {f d : w295602 D.n ℝ → ℂ} (a : f ∈ w902096 D) (b : d ∈ w902096 D) (hy : y ∈ D.X) (n : d y ≠ 0)
    (h : ∀ p, D.w296332 p → d p ≠ 0 → f p = 0) : ∀ x ∈ D.X, f x = 0 :=
  (w403806 w924829 f a d b fun _ hx => Set.EqOn.of_subset_closure (s := {x | D.w296332 x}) (g := fun _ => 0)
    (fun p q => mul_eq_zero.2 (or_iff_not_imp_right.2 (h p q))) (w054161 c (mul_mem a b).1) continuousOn_const
    (fun _ q => q.1) (fun x hx => closure_mono (fun _ => And.right)
      ((w059456 D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, L.w889875⟩)) hx).resolve_right fun q => n (q y hy)
include a2 w858088 pc hk
theorem w633310 (p : 0 < M) (d : 3 ∣ M) (h : D.w296332 x) (a : D.v463352 D α) (Ψ : w427199 D.n ℚ → w295602 D.n ℝ → ℂ) (H : ∀ σ x' u β M',
    (∀ a, w123946 a → σ a = a) → C.w180751 σ x x' u → w217210 M (u M) 1 → D.v463352 D β → 0 < M' →
    (∀ y y', C.w202300 σ u M' y y' → ∃ v, C.w180751 σ (v481252 D α y) (v481252 D β y') v) → σ (Ψ α x) = Ψ β x') : w123946 (Ψ α x) := by
  haveI : Countable (w427199 D.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℚ))
  refine w119897 ((a2 w340002 w657967).2.1 _ (((Set.countable_univ.prod (w059456 D).1).image fun q => Ψ q.1 q.2).mono ?_))
  rintro _ ⟨σ, e, rfl⟩
  obtain ⟨x', u, m, g⟩ := (C.ex M σ p d (e _ (w556295.2 (C.base M p d).2))).1 x h.1
  obtain ⟨x'', v, m', -⟩ := (w234091.w964141 C).tot M _ _ _ _ p d m _ (w640331 a h.1)
  obtain ⟨β, b, -, -, U⟩ := hk D D (w234091.w964141 C) (w234091.w964141 C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨M', p', U⟩ := U 3 three_pos
  exact ⟨(β, x'), ⟨trivial, (w858088 D C σ x x' u m h).1⟩, (H σ x' u β M' (fun a q => e a (w556295.2 q)) m g b p'
    fun y y' r => (U y y' r).imp fun _ => And.left).symm⟩
theorem w224887 (p : 0 < M) (d : 3 ∣ M) (h : D.w296332 x) (a : D.v463352 D α) (i j : Fin (C.r M)) : w123946 (v343061 (C.θ M) i x j) :=
  w633310 (C := C) a2 w059456 w858088 pc hk p d h a (fun _ x => v343061 (C.θ M) i x j) fun σ x' u _ _ e m g _ _ _ => by
    obtain ⟨-, -, s, s0, hs⟩ := (C.ex M σ p d (e _ (C.base M p d).2)).2 x x' u m g
    simp only [v343061, hs, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]

include lv w924829 wo wz w732350 in
theorem w619114 (p : 0 < M) (d : 3 ∣ M) (w : v568754.w654877 D M (C.θ M) k) : ∃ a : ℂ, a ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous ((c.N + 1) * k + 1) ∧ (∀ ν, w123946 (Q.coeff ν)) ∧
      ∀ y ∈ D.X, v778588 c (fun i x => C.θ M x (I i)) y ^ k = a * eval (C.θ M y) Q := by
  obtain ⟨ζ, z, w674330, -, z0, H⟩ := v111767 C c a2 w924829 wo wz w732350 p d w
  obtain ⟨l, Λ, l1, w079641, w166225⟩ := proj (Fin (C.r M)) (inv_ne_zero z0)
  have o := (lv D 1).2 1 (v783488.w851393.w206181 (D.w499190 1).one_mem)
  refine ⟨z⁻¹, inv_ne_zero z0, fun I => ?_⟩
  have w665339 := w233756 (w165817 c wo (F := v401834 C M ∘ I) fun _ => w854350 w _) k
  obtain ⟨R, r1, r2⟩ := (w.2 _ _).1 w665339
  obtain ⟨i, hi⟩ : ∃ i, v401834 C M i D.y₀ ≠ 0 := Function.ne_iff.1 ((C.base M p d).1.model.ne _ w350410)
  refine ⟨_, (w166225 R).1 _ r1, fun ν => by rw [coeff_map]; exact w556295.1 (Subtype.prop _), fun y hy => sub_eq_zero.1
    (den c w924829 w059456 (f := fun x => v778588 c (v401834 C M ∘ I) x ^ k - z⁻¹ * eval (C.θ M x) (map w340002.subtype (Λ R))) (d := v401834 C M i)
      (sub_mem w665339.1 ((w902096 D).smul_mem (w047497 (C.base M p d).1.w499379 _) z⁻¹)) (w854350 w i).1 w350410 hi (fun x h n => ?_) y hy)⟩
  have al := w633310 (C := C) a2 w059456 w858088 pc hk p d h o (fun _ x => z * v778588 c (v401834 C M ∘ I) x ^ k / v401834 C M i x ^ ((c.N + 1) * k + 1))
    fun σ x' u _ _ e m g _ _ _ => by
      obtain ⟨s, r, q, q'⟩ := H σ x x' (e _ (w674330.isAlgebraic.extendScalars Int.cast_injective)) ⟨u, m, g⟩
      simp only [q.2.2.1, q.2.2.2, map_div₀, map_mul, map_pow, mul_pow]
      rw [← mul_assoc, q', mul_comm (σ z) (s ^ _), mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ q.1)]
  have e : C.θ M x = C.θ M x i • v343061 (C.θ M) i x := funext fun j => (mul_div_cancel₀ _ n).symm
  have e1 : v778588 c (v401834 C M ∘ I) x ^ k = _ := r2 x h.1
  refine sub_eq_zero.2 (e1.trans ?_)
  replace n : C.θ M x i ≠ 0 := n
  beta_reduce at al
  have hs := fun Q (q : IsHomogeneous Q ((c.N + 1) * k + 1)) => show eval (C.θ M x) Q = _ from
    (congrArg (eval · Q) e).trans (w406886.w145791 q _ _)
  rw [e1, hs _ r1, mul_div_assoc, v401834, mul_div_cancel_left₀ _ (pow_ne_zero _ n)] at al
  have := w079641 z⁻¹ _ al
  rw [inv_mul_cancel_left₀ z0] at this
  rw [hs _ r1, hs _ ((w166225 R).1 _ r1), (w166225 R).2 _ (w224887 a2 w059456 w858088 pc hk p d h o i), this, l1]
  field_simp

variable (C k) in
def v674267 (α : w427199 D.n ℚ) : Fin (C.r 3) ⊕ Fin (C.r 3) → w295602 D.n ℝ → ℂ := Sum.elim (w456816 C) fun i => v728589 α k (w456816 C i)
variable (C k M) in
def w353116 (α : w427199 D.n ℚ) (p : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) (x : w295602 D.n ℝ) : ℂ := v401834 C M p.1 x * v674267 C k α p.2 x
theorem w695207 (g : w486039 C c k ζ z) (h : D.w296332 x) (a : D.v463352 D α) (i : Fin (C.r 3)) : (∀ j, w123946 (v674267 C k α j x / w456816 C i x)) ∧
    ∀ j, w123946 (z * w128421 C c k α j x / w456816 C i x ^ ((c.N + 1) * k + 1)) := by
  have az : w123946 ζ := g.1.1.isAlgebraic.extendScalars Int.cast_injective
  refine ⟨fun j => w633310 (C := C) a2 w059456 w858088 pc hk three_pos dvd_rfl h a (fun α x => v674267 C k α j x / w456816 C i x) ?_, fun j =>
    w633310 (C := C) a2 w059456 w858088 pc hk three_pos dvd_rfl h a (fun α x => z * w128421 C c k α j x / w456816 C i x ^ ((c.N + 1) * k + 1)) ?_⟩ <;>
    intro σ x' u β M' e m _ b p U <;> obtain ⟨s, s0, t, t'⟩ := g.2.2 σ u α β M' (e _ az) a b p U x x' ⟨u, m, w608540⟩
  · have : v674267 C k β j x' = s * σ (v674267 C k α j x) := Sum.rec (fun j => (t j).1) (fun j => (t j).2) j
    simp only [this, (t i).1, map_div₀, mul_div_mul_left _ _ s0]
  · simp only [t', (t i).1, map_div₀, map_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
omit w059456 a2 w858088 pc hk in
include hc ce cn in
theorem w657737 (w : v568754.w654877 D 3 (C.θ 3) k) (w' : v568754.w654877 D M (C.θ M) k') (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (hx : x ∈ D.X) :
    v778588 c (w353116 C k M α ∘ fun r => (t, .inl (I r))) x = v401834 C M t x ^ (c.N + 1) * v778588 c (v401834 C 3 ∘ I) x :=
  w367182 c hc ce cn (F := v401834 C 3 ∘ I) hx (w854350 w' t).1.1 fun _ => (w854350 w _).1.1
include hc ce cn lv wo wz w732350 sl
theorem w877683 (w : v568754.w654877 D 3 (C.θ 3) k) (p : 0 < M) (d : 3 ∣ M) (w' : v568754.w654877 D M (C.θ M) k') (g : w486039 C c k ζ z) (h : D.w296332 x)
    (a : D.v463352 D α) (t : Fin (C.r M)) (I : Fin (c.N + 1) → Fin (C.r 3)) (J : Fin (c.N + 1) → _) :
    w123946 (v778588 c (w353116 C k M α ∘ J) x / v778588 c (w353116 C k M α ∘ fun r => (t, .inl (I r))) x) := by
  refine w633310 (C := C) a2 w059456 w858088 pc hk p d h a (fun α x => v778588 c (w353116 C k M α ∘ J) x / v778588 c (w353116 C k M α ∘ fun r => (t, .inl (I r))) x)
    fun σ x' u β M' e m g' b p' U => ?_
  have e' := e _ (C.base M p d).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := w476118 c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := w476118 c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * (M * M') := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * (M * M') := (d₁.mul_right _).mul_right _
  have w451989 : M ∣ M₁ * M₂ * (M * M') := (dvd_mul_right _ _).mul_left _
  have f₀ := fun i => w995273 lv d₃ (w854350 w i)
  have E := w732350 D C c σ x x' u _ (k' + k) _ (w353116 C k M α) (w353116 C k M β) p₃ d₃ m (fun q => ⟨w186267 (w995273 lv w451989 (w854350 w' _))
    (Sum.rec (motive := fun j => D.w387038 _ k (v674267 C k α j)) f₀ (fun i => w995273 lv ((dvd_mul_right M₁ M₂).mul_right _) (f₁ i)) q.2),
    w186267 (w995273 lv w451989 (w854350 w' _)) (Sum.rec (motive := fun j => D.w387038 _ k (v674267 C k β j)) f₀
      (fun i => w995273 lv ((dvd_mul_left M₂ M₁).mul_right _) (f₂ i)) q.2)⟩) fun y y' r => by
      have w807418 := ((w234091.v674970 D (w234091.w964141 C) σ x x' u m).2.2.2 _ y y' p₃ d₃ r).1
      obtain ⟨v, m₁, g₁⟩ := w807418 M w451989
      obtain ⟨s, r, q⟩ := v081207 C c wz w732350 p d w' e' ⟨v, m₁, w917721 g₁ g'⟩
      obtain ⟨s', s0, t, -⟩ := g.2.2 σ u α β M' (e _ (g.1.1.isAlgebraic.extendScalars Int.cast_injective)) a b p' U y y'
        (w807418 M' ((dvd_mul_left _ _).mul_left _))
      refine ⟨s * s', mul_ne_zero q.1 s0, funext fun j => ?_⟩
      have : v674267 C k β j.2 y' = s' * σ (v674267 C k α j.2 y) := Sum.rec (motive := fun j => v674267 C k β j y' = s' * σ (v674267 C k α j y))
        (fun j => (t j).1) (fun j => (t j).2) j.2
      rw [Pi.smul_apply, smul_eq_mul, w353116, w353116, this, q.2.2.1, map_mul, mul_mul_mul_comm]
  obtain ⟨s, -, s0, -, q, -⟩ := v081207 C c wz w732350 p d w' e' ⟨u, m, g'⟩
  obtain ⟨-, r, -, w575353, -, q'⟩ := v081207 C c wz w732350 three_pos dvd_rfl w (e _ (C.base 3 three_pos dvd_rfl).2) ⟨u, m, (C.wf _ _ _ _ m).2.2.1⟩
  have e0 : v778588 c (w353116 C k M β ∘ fun r => (t, .inl (I r))) x' =
      s ^ (c.N + 1) * r * σ (v778588 c (w353116 C k M α ∘ fun r => (t, .inl (I r))) x) := by
    rw [w657737 c hc ce cn w w' t I h.1, w657737 c hc ce cn w w' t I (C.wf _ _ _ _ m).2.1, q, q', map_mul, map_pow]; ring
  beta_reduce
  by_cases n : v778588 c (w353116 C k M α ∘ fun r => (t, .inl (I r))) x = 0
  · rw [e0, n, map_zero, mul_zero, div_zero, div_zero, map_zero]
  · rw [w445484 E n e0 J, e0, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ s0) w575353), map_div₀]

end w581521.w624951.P
