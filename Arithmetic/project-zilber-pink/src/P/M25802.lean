import P.M33513
import P.M30945
import P.M21919
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w175273.N
open Matrix Complex Filter Topology Metric MvPolynomial w581521 w581521.N w581521.N.w019269 w581521.w234091.w544874 w892357
open w810138 (w300491 w890648 w750543)
open w581521.N.w082629 (w657071 v749107 w253539)
open w581521.N.w593959 (v674267 v579514)
open w581521.w747705 (v879687)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {ι σ : Type} [Fintype ι] [Fintype σ] {S : Set (ι ⊕ σ → ℂ)}
def w253276 (S : Set (ι ⊕ σ → ℂ)) (w : ι → ℂ) (s Δ : σ → ℂ) : Prop :=
  ∀ f ∈ w657071 (ι ⊕ σ), (∀ u ∈ S, f u = 0) → deriv (fun e : ℂ => f (Sum.elim w (s + e • Δ))) 0 = 0
theorem w178585 (ta : w810138.w491145) {a : ℕ} {w : ℂ → ι → ℂ} {s : ℂ → σ → ℂ} (h1 : w750543 w) (h2 : w750543 s) (h3 : w890648 a w)
    (hS : ∀ t ∈ ball (0 : ℂ) 1, Sum.elim (w t) (s t) ∈ S) {U : Submodule ℂ (σ → ℂ)} (h4 : ∀ Δ, w253276 S (w 0) (s 0) Δ → Δ ∈ U) :
    w890648 (a + Module.finrank ℂ U) s := by
  let e := Fintype.equivFin σ
  let φ := LinearEquiv.funCongrLeft ℂ ℂ e
  have := ta ι {P : MvPolynomial (ι ⊕ σ) ℂ // ∀ u ∈ S, eval u P = 0} _ a w (fun t => s t ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 _ (hS t ht))
    fun y hy => ⟨φ y, h4 _ fun f ⟨P, hP⟩ z => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, fun u m => (hP u).trans (z u m)⟩)
      rw [eval_rename, Sum.elim_comp_map, ← hP]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa using a.2 t ht⟩
theorem v532100 (s Δ : σ → ℂ) : HasDerivAt (fun e : ℂ => s + e • Δ) Δ 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const Δ).const_add s
variable {w : ι → ℂ} {s Δ : σ → ℂ}
theorem w314496 {β : ℂ → σ → ℂ} (h : HasDerivAt β Δ 0) (m : ∀ᶠ t in 𝓝 0, Sum.elim w (β t) ∈ S) : w253276 S w (β 0) Δ := by
  rintro f ⟨P, hP⟩ z
  have c := fun β (h : HasDerivAt β Δ 0) => (w228282.N.v113546 (x := fun t => Sum.elim w (β t)) (y := Sum.elim 0 Δ)
    (Sum.rec (fun i => hasDerivAt_const _ (w i)) (hasDerivAt_pi.1 h)) P).deriv
  simp only [hP] at c
  rw [c _ (v532100 _ _), zero_smul, add_zero, ← c β h, EventuallyEq.deriv_eq (f := fun _ => 0) (m.mono fun t u => z _ u), deriv_const]
omit [Fintype ι] [Fintype σ] in
theorem w233627 : w863079 (w657071 (ι ⊕ σ)) fun x j => x (.inr j) := fun j => w710725 (Sum.inr j)
theorem w960500 {X κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {f : X → κ → ℂ} (h : w863079 𝓡 f) (a : κ → ℂ) : w863079 𝓡 fun x => f x - a :=
  fun j => sub_mem (h j) (w863079.const a j)
omit [Fintype ι] in
theorem w602353 {κ : Type} (h : w253276 S w s Δ) (L : (σ → ℂ) →ₗ[ℂ] κ → ℂ) (z : ∀ u ∈ S, L (fun j => u (.inr j)) = 0) : L Δ = 0 :=
  funext fun k => by
    have : deriv (fun e : ℂ => L (s + e • Δ) k) 0 = 0 := h _ (w059053 w233627 L k) fun u m => congrFun (z u m) k
    simpa using this
end
theorem w768924 {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (φ : V →ₗ[ℂ] W) {T B : Submodule ℂ V} {A : Submodule ℂ W} (h : ∀ x ∈ T, φ x ∈ A ∧ (φ x = 0 → x ∈ B)) :
    Module.finrank ℂ T ≤ Module.finrank ℂ B + Module.finrank ℂ A := by
  rw [← (φ ∘ₗ T.subtype).finrank_range_add_finrank_ker, add_comm, ← Submodule.finrank_map_subtype_eq]
  exact add_le_add (Submodule.finrank_mono fun _ ⟨x, a, e⟩ => e ▸ (h _ x.2).2 a)
    (Submodule.finrank_mono fun _ ⟨x, e⟩ => e ▸ (h _ x.2).1)

section
variable {D : w063846} {y y' : w295602 D.n ℝ} {c : w427199 D.n ℂ} {ξ : w295602 D.n ℂ}
def w603763 (y : w295602 D.n ℝ) (c : w427199 D.n ℂ) (ξ w : w295602 D.n ℂ) : w295602 D.n ℂ := D.pm y *ᵥ (v674267 (D.e2 ξ) *ᵥ (c *ᵥ w))
theorem w147349 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → w427199 D.n ℂ} {ξ w : X → w295602 D.n ℂ} (h1 : w508730 𝓡 c) (h2 : w863079 𝓡 ξ)
    (h3 : w863079 𝓡 w) : w863079 𝓡 fun x => w603763 y (c x) (ξ x) (w x) := (w508730.const _).v481252 ((w032408 h2.e2).v481252 (h1.v481252 h3))
theorem w900592 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {c : X → w427199 D.n ℂ} (h : w508730 𝓡 c) (N : ℕ) : w508730 𝓡 fun x => v879687 N (c x) :=
  fun i j => sub_mem (w508730.const ((N : ℂ) • (1 : w427199 D.n ℂ)) i j) (h i j)
theorem w542446 (w109143 : N.w781405) (z : y ∈ D.X) (u : v298013 D (D.e2 ξ)) (t : w165337 D (D.e2 ξ) y y') (k : D.w746031 c y') (N : ℕ) :
    w603763 y (v879687 N c) ξ (D.e2 ξ *ᵥ v337716 y) = 0 := by
  have w353047 := (w747705.w823051 y).pm (by ring)
  have w824431 := congrArg (· *ᵥ v337716 y) ((((((w109143 D).2.2 _ z).2.2.2 _ _ u t).2.2 _).1 k).1)
  simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, w353047, sub_zero, zero_mulVec, inv_eq_right_inv (v579514 u)] at w824431
  rw [w603763, v879687, sub_mulVec, mulVec_sub, mulVec_sub, w824431, sub_zero, smul_mulVec, one_mulVec, mulVec_smul, mulVec_mulVec (v337716 _),
    mul_eq_one_comm.1 (v579514 u), one_mulVec, mulVec_smul, w353047, smul_zero]
theorem w501259 (z : y ∈ D.X) (h1 : c * D.w046811 y = D.w046811 y * c) (h2 : c *ᵥ v337716 y = 0)
    (e : ∀ i, deriv (fun e : ℂ => w603763 y c (e • ξ) (D.e2 (e • ξ) *ᵥ v337716 y) i) 0 = 0) : c *ᵥ (D.pm y *ᵥ ξ) = 0 := by
  have i0 : ∀ a b : w295602 D.n ℂ, w863079 (w356276 (0 : ℂ)) fun e => a + e • b := fun a b => w402188.2 (by fun_prop)
  have w464246 := w147349 (y := y) (w508730.const c) (i0 0 ξ) (i0 (ad D.L ℂ ξ *ᵥ v337716 y) ((2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ v337716 y)))
  have e0 : D.pm y *ᵥ (c *ᵥ (ad D.L ℂ ξ *ᵥ v337716 y)) = 0 := funext fun i => by
    have := ((hasDerivAt_id' (0 : ℂ)).fun_mul (AnalyticAt.differentiableAt (w464246 i)).hasDerivAt).deriv
    simp only [w603763, zero_smul, w939031.w109252, w593959.v154339, one_mulVec, add_zero, zero_add, one_mul, zero_mul] at this
    refine this.symm.trans (Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (e i))
    simp only [w603763, w747705.w003624, w747705.w758509, smul_mulVec, mulVec_add, mulVec_smul, h2, zero_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [w747705.v365672, mulVec_mulVec, ← show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec, mulVec_neg, mulVec_mulVec ξ, ← w063846.w046811,
    (w747705.w910285 z).2.1, smul_mulVec, neg_smul, neg_neg, mulVec_smul] at e0
  exact (smul_eq_zero.1 e0).resolve_left I_ne_zero
end

variable {g r : ℕ} {B : w892357 g}
abbrev v405338 (B : w892357 g) (r : ℕ) := w228282.v297605 (g + r) ⊕ Fin B.D.n → ℂ
def v881710 : v405338 B r →ₗ[ℂ] w300491 (g + r) := ⟨⟨fun Δ => of fun i j => Δ (.inl (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def w066881 : v405338 B r →ₗ[ℂ] w295602 B.D.n ℂ := LinearMap.funLeft ℂ ℂ .inr
def w733006 (n : w300491 g →ₗ[ℂ] w295602 B.w878712.n ℂ) : v405338 B r →ₗ[ℂ] w295602 B.E.n ℂ := w900012 ℂ B.e ∘ₗ (n ∘ₗ w835565 ∘ₗ v881710).prod w066881
def w646443 (B : w892357 g) (r : ℕ) : Set (w529675 B r ⊕ (w228282.v297605 (g + r) ⊕ Fin B.D.n) → ℂ) :=
  {u | ∃ x ∈ B.X r, ∃ d, B.E.w746031 (w951490 d) (B.v687841 x) ∧ u = Sum.elim d (v811181 x)}
def w599387 (n : w300491 g →ₗ[ℂ] w295602 B.w878712.n ℂ) (c : w427199 B.E.n ℂ) (p : B.P r) : Submodule ℂ (v405338 B r) :=
  LinearMap.eqLocus ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ v881710) v881710 ⊓ LinearMap.eqLocus ((B.D.pm B.D.y₀).mulVecLin ∘ₗ w066881) w066881 ⊓
    LinearMap.ker (c.mulVecLin ∘ₗ (B.E.pm (B.v687841 p)).mulVecLin ∘ₗ w733006 n)
theorem w202649 {n : w300491 g →ₗ[ℂ] w295602 B.w878712.n ℂ} {c : w427199 B.E.n ℂ} {p : B.P r} (Δ : v405338 B r) : Δ ∈ w599387 n c p ↔ (v881710 Δ).IsSymm ∧
    B.D.pm B.D.y₀ *ᵥ w066881 Δ = w066881 Δ ∧ c *ᵥ (B.E.pm (B.v687841 p) *ᵥ w733006 n Δ) = 0 := and_assoc
variable (a : w481439) (b : w037870) {n : w300491 g →ₗ[ℂ] w295602 B.w878712.n ℂ} (ν : w373012 B.w878712 B.π n) {p x : B.P r} (hp : p ∈ B.X r) {Δ : v405338 B r}
include b hp
section
include ν
theorem v233583 (hx : x ∈ B.X r) :
    v298013 B.E (B.E.e2 (w733006 n (v811181 x - v811181 p))) ∧ w165337 B.E (B.E.e2 (w733006 n (v811181 x - v811181 p))) (B.v687841 p) (B.v687841 x) := by
  obtain ⟨w456038, w475049, w303567⟩ := w747705.w667821 b.ch b.aut w253539 hp.2
  obtain ⟨l1, -, w166225⟩ := w747705.w667821 b.ch b.aut w253539 hx.2
  have w : w747705.w654877 B.D.y₀ (-I) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) := by rw [w747705.w654877, mulVec_sub, w456038, l1, smul_sub]
  have u := (b.aut _).1 _ ((pow_three _).trans (w747705.w881442 w253539 w w w))
  rw [show w733006 n (v811181 x - v811181 p) = w426023 B.e (n (w228282.v918804 x.1 - w228282.v918804 p.1)) (B.D.co B.D.y₀ x.2 - B.D.co B.D.y₀ p.2) from rfl, w205718 B.w938532]
  refine ⟨w911411 B.w938532 ((b.aut _).1 _ (ν.nil _)) u, w813169 B.w938532 (ν.tr _ hp.1.2 _ hx.1.2)
    (((((b.aut _).2.2 _ w253539).2.2.2 _ _ w475049 w303567).2.1 _ _ u).2 ?_)⟩
  rwa [← w747705.w633736 w253539 w w456038, sub_add_cancel]

theorem w450540 {N : ℕ} {d : w529675 B r → ℂ} (h1 : v879687 N (w951490 d) * B.E.w046811 (B.v687841 p) = B.E.w046811 (B.v687841 p) * v879687 N (w951490 d))
    (h2 : v879687 N (w951490 d) *ᵥ v337716 (B.v687841 p) = 0) (h : w253276 (w646443 B r) d (v811181 p) Δ) : Δ ∈ w599387 n (v879687 N (w951490 d)) p := by
  have e1 := w602353 h (w764599 ∘ₗ ((transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ v881710 - v881710)) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact funext fun e => show x.1 e.2 e.1 - x.1 e.1 e.2 = 0 from sub_eq_zero.2 (hx.1.1.apply _ _))
  have e2 := w602353 h ((B.D.pm B.D.y₀).mulVecLin ∘ₗ w066881 - w066881) (by
    rintro _ ⟨x, hx, d, -, rfl⟩
    exact sub_eq_zero.2 (((b.ch _).1 _ w253539).2 _ hx.2).1)
  refine (w202649 _).2 ⟨IsSymm.ext fun i j => sub_eq_zero.1 (congrFun e1 (i, j)), sub_eq_zero.1 e2, w501259 (w105584 hp) h1 h2 fun i => ?_⟩
  have q : w863079 (w657071 (w529675 B r ⊕ (w228282.v297605 (g + r) ⊕ Fin B.D.n))) fun u => w733006 n ((fun j => u (.inr j)) - v811181 p) :=
    w059053 (w960500 w233627 (v811181 p)) (w733006 n)
  have q' : w508730 (w657071 (w529675 B r ⊕ (w228282.v297605 (g + r) ⊕ Fin B.D.n))) fun u => v879687 N (w951490 fun e => u (.inl e)) :=
    w900592 (fun i j => w710725 (Sum.inl (Sum.inr (i, j)))) N
  have := h _ (w147349 (y := B.v687841 p) q' q (q.e2.v481252 (w863079.const (v337716 (B.v687841 p)))) i) (by
    rintro _ ⟨x, hx, d, k, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr, w542446 b.aut (w105584 hp) (v233583 b ν hp hx).1 (v233583 b ν hp hx).2 k N, Pi.zero_apply])
  simpa only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left, map_smul] using this

include a in
theorem w019150 (w079641 : w968803) {U : w508236 B.E.n} {N : ℕ} {v : w529675 B r → ℤ} (pj : B.E.v547096 U N (w951490 v)) (hU : B.E.w668408 U (B.v687841 p))
    {𝔭 : w810138.Lie (g + r)} (h1 : ∀ A, A ∈ 𝔭 ↔ w228282.w155687 A) (h2 : w228282.w496948 𝔭 p.1) (h3 : w228282.v460018 𝔭 p.1 = w228282.w982834 g r)
    (h : w253276 (w646443 B r) (fun e => v e) (v811181 p) Δ) : B.D.pm B.D.y₀ *ᵥ w066881 Δ = w066881 Δ ∧ Δ ∈ w892357.v833398 (v460018 (𝔭, U) p) p := by
  have w535036 := w747705.w405687 hU
  obtain ⟨-, -, -, -, -, -, s1, -, s2⟩ := b.w924829 _ U _ w535036
  have t := fun Δ => w450540 b ν hp (Δ := Δ) (N := N) (d := fun e => v e) (w747705.w206987 b.aut hU.1 ((s2 N _ pj _ hU.1).2 w535036))
    (w747705.w026602 pj w535036 hU.2.2)
  refine ⟨((w202649 Δ).1 (t Δ h)).2.1, (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).ge (t Δ h)⟩
  · rintro Δ ⟨β, rfl, m, u⟩
    exact t Δ (w314496 u (m.mono fun s m => ⟨β s, ⟨m.1.1, ((B.w938532.2.1 _ _).1 m.2.1).2⟩, fun e => v e,
      (s2 N _ pj _ m.2.1).2 ((b.w497427 _ U _ w535036).1 _ m.2).1, rfl⟩))
  refine (w768924 ((B.E.pm (B.v687841 p)).mulVecLin ∘ₗ w733006 n) (A := B.E.slice U (B.v687841 p)) (B := w892357.v833398 (v460018 (𝔭, ⊥) p) p)
    fun Δ m => ⟨⟨w747705.w987219 pj ((w202649 Δ).1 m).2.2, _, rfl⟩, fun e => ?_⟩).trans_eq ?_
  · change B.E.pm (w426023 B.e _ _) *ᵥ w426023 B.e (n (w228282.v918804 (v881710 Δ))) (w066881 Δ) = 0 at e
    rw [w742614 B.w938532, w150287, ← w910076 (e := B.e), w584070] at e
    obtain ⟨w419095, w942729, -⟩ := (w202649 Δ).1 m
    have e1 : w835565 (v881710 Δ) = 0 := ν.inj _ hp.1.2 _ (w419095.submatrix _) e.1
    have e2 : w066881 Δ = 0 := eq_zero_of_mulVec_eq_zero (((b.ch _).1 _ w253539).2 _ hp.2).2.2.1 (by
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm B.D.y₀), one_mulVec, w942729, e.2,
        sub_self, mulVec_zero, add_zero])
    have w694113 : ∀ s : ℂ, w228282.v918804 (p.1 + s • v881710 Δ) = w228282.v918804 p.1 := fun s => show w835565 _ = w835565 _ by
      rw [map_add, map_smul, e1, smul_zero, add_zero]
    refine Submodule.subset_span ⟨fun s => (p.1 + s • v881710 Δ, p.2), by simp, Eventually.of_forall fun s =>
      ⟨h3.ge ⟨hp.1.1.add (w419095.smul s), (w694113 s).symm.subst (motive := (· ∈ w810138.w499241 g)) hp.1.2⟩, ?_⟩,
      (v532100 (v811181 p) Δ).congr_of_eventuallyEq (Eventually.of_forall fun s => funext (Sum.rec (fun _ => rfl) fun i => ?_))⟩
    · simp only [v687841, w694113]
      exact ⟨hU.1, by rw [sub_self]; exact zero_mem _⟩
    · change v811181 p (.inr i) = v811181 p (.inr i) + s * w066881 Δ i
      rw [e2, Pi.zero_apply, mul_zero, add_zero]
  · refine Eq.trans ?_ (w079641 g r B (𝔭, U) p ⟨h2, w535036⟩).2.1.symm
    rw [(w079641 g r B (𝔭, ⊥) p ⟨h2, v286093.w536226 hU.1⟩).2.1, s1, w457948, w457948, bot_inf_eq, (inf_eq_left (a := U)).2, w063846.w457948.eq_1 B.E ⊥,
      show w398963 (⊥ : w508236 B.E.n) = ⊥ from Submodule.span_eq_bot.2 (Set.forall_mem_image.2 fun x (e : x = 0) => by
        rw [e]; exact funext fun _ => Rat.cast_zero), bot_inf_eq, finrank_bot]
    · rfl
    exact fun x _ => Submodule.subset_span ⟨w228282.v602622 0 _ 0 0, (h1 _).2 ((((a.l.w057649 g r).2.1 ℚ _ 0).2 ⟨_, 0, 0, (B.w979631.2.1 _).2 ⟨_, rfl⟩,
      isSymm_zero, rfl⟩).imp_right fun u => ⟨_, u⟩), ((a.l.w057649 g r).1 ℚ 0 0 0 _ 0 0 0 0 0).2.2.1⟩
end

include a in
theorem w612256 {𝔩 : w810138.Lie (g + r)} (h1 : w228282.w496948 𝔩 p.1) (h2 : v881710 Δ ∈ w228282.w481299 𝔩 p.1) (h3 : B.D.pm B.D.y₀ *ᵥ w066881 Δ = w066881 Δ) :
    Δ ∈ w892357.v833398 (v460018 (𝔩, ⊤) p) p := by
  obtain ⟨Ω, Φ, Ξ, ⟨w802905, -, w538570, w179563, w413218⟩, w464246, -, -, ta, -⟩ := a.l.w447628 g r 𝔩 _ h1
  obtain ⟨w, hw⟩ := ((ta 0 w538570).2 _).1 (w179563.symm ▸ h2)
  obtain ⟨c1, -, -, c2⟩ := ((b.ch _).1 _ w253539).2 _ hp.2
  have w855738 : ∀ y ∈ B.D.X, v749107 (B.D.e2 (B.D.co B.D.y₀ y)) B.D.y₀ = y := fun y m =>
    w082629.w971033 b.aut w253539 (w747705.w667821 b.ch b.aut w253539 m).2.1 (w747705.w667821 b.ch b.aut w253539 m).2.2
  have l1 := v532100 (B.D.co B.D.y₀ p.2) (w066881 Δ)
  have w079641 := v532100 0 w
  have e1 : ∀ᶠ s : ℂ in 𝓝 0, B.D.co B.D.y₀ p.2 + s • w066881 Δ ∈ B.D.co B.D.y₀ '' B.D.X := (tendsto_nhdsWithin_iff.2
    ⟨by simpa using l1.continuousAt.tendsto, Eventually.of_forall fun s => by
      rw [Set.mem_setOf_eq, mulVec_add, mulVec_smul, c1, h3]⟩).eventually (c2 _ self_mem_nhdsWithin)
  have e2 : ∀ᶠ s : ℂ in 𝓝 0, 0 + s • w ∈ Ω := w079641.continuousAt.eventually_mem (w802905.mem_nhds (by simpa using w538570))
  have d1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (w508730.w464246 (x := 0) (A := Φ) fun i j => w464246 i j 0 w538570).differentiableAt.hasFDerivAt
    w079641 (by simp)
  refine Submodule.subset_span ⟨fun s => (Φ (0 + s • w), v749107 (B.D.e2 (B.D.co B.D.y₀ p.2 + s • w066881 Δ)) B.D.y₀),
    by simp only [zero_smul, add_zero, w179563, w855738 _ hp.2], ?_, hasDerivAt_pi.2 (Sum.rec (fun i => ?_) (hasDerivAt_pi.1
      (l1.congr_of_eventuallyEq (e1.mono fun s ⟨y, m, e⟩ => show B.D.co _ (v749107 _ _) = _ by simp only [← e, w855738 y m]))))⟩
  · filter_upwards [e1, e2] with s ⟨y, m, e⟩ u
    have := w413218.le ⟨_, u, rfl⟩
    exact ⟨this, w105584 ⟨this.1, by rwa [← e, w855738 y m]⟩, L.w889875⟩
  · rw [show Δ (.inl i) = _ from congrFun (congrFun hw i.1) i.2]
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i.1) i.2

omit hp in
include a in
theorem w748931 (l1 : w436873) (w079641 : w968803) {l : B.L r} {Y v} (h : w704127 l Y v) (hp : w668408 l p) {x : ℂ → B.P r} {d : ℂ → w529675 B r → ℂ}
    (h1 : w676963 x) (h2 : w750543 d) (h3 : d 0 = fun e => (v e : ℂ)) (h4 : w890648 1 d) (h5 : ∀ t ∈ ball (0 : ℂ) 1, w287700 (w965329 l p) (d t) (x t)) :
    x 0 ∈ v460018 l p ∧ ∀ k, w496948 k (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 k (x 0)) → w890648 (1 + w457948 (k ⊓ l) (x 0)) fun t => v811181 (x t) := by
  have hx : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h1.1.2 t m, h1.2.2.1 t m⟩
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  have ad := (w938328 a b h hp (hx 0 z0)).1 (h3 ▸ h5 0 z0)
  have w110838 := (((l1 g r B).2 l _).1 ad).1
  refine ⟨((((l1 g r B).2 l p).1 hp).2 _).2 ad, fun k w456038 w475049 => ?_⟩
  obtain ⟨-, -, w674330, 𝒬, w087246, w105579⟩ := w079641 g r B k _ w456038
  rw [← (w079641 g r B _ _ ((((l1 g r B).2 k _).2 w456038).2.2.2 l w110838).1).2.1, w674330 l w110838]
  refine w178585 a.G.f.w316334 h2 (Sum.rec h1.1.1 h1.2.1) h4 (S := {u | ∃ t ∈ ball (0 : ℂ) 1, u = Sum.elim (d t) (v811181 (x t))})
    (fun t m => ⟨t, m, rfl⟩) fun Δ u => ⟨w105579 Δ fun P m => u _ (w601988 w233627 P) ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact w087246 P m _ (w475049 t ht)
  obtain ⟨n, ν⟩ := v885041 B.w979631
  obtain ⟨N, pj⟩ := h.pj
  obtain ⟨𝔭, p1, p2⟩ := (a.l.w556812 g r).2.1
  have w042049 := (((a.l.w556812 g r).2.2 _ ad.1.1).2.2.1 _ (p2 _ ad.1.1).1).1
  rw [h3] at u
  obtain ⟨s1, s2⟩ := w019150 a b ν (hx 0 z0) w079641 pj ad.2 p1 w042049 (p2 _ ad.1.1).2.1 fun f m z => u f m (by
    rintro _ ⟨t, ht, rfl⟩
    exact z _ ⟨_, hx t ht, _, (h5 t ht).2, rfl⟩)
  rw [show l = (l.1, ⊤) ⊓ (𝔭, l.2) from Prod.ext (inf_eq_left.2 fun A m => (p1 A).2 (ad.1.2.1 A m)).symm (top_inf_eq _).symm,
    (w079641 g r B (l.1, ⊤) _ ⟨w110838.1, ad.2.1, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩).2.2.1 (𝔭, l.2) ⟨w042049, w110838.2⟩]
  refine ⟨w612256 a b (hx 0 z0) w110838.1 (w228282.N.w238736 _ _ ?_) s1, s2⟩
  obtain ⟨L, _, R, hR⟩ := w228282.N.v319415 a.k (g + r) (w965329 l p).1 (w965329 l p).2 (w810138.w613553 (g + r) × w810138.w613553 (g + r))
  obtain ⟨w456038, -, w475049, w303567⟩ := (a.l.w098096 g r).1 _ _ ad.1
  have q : w863079 (w657071 (w529675 B r ⊕ (w228282.v297605 (g + r) ⊕ Fin B.D.n))) fun u => Sum.elim (fun e => u (.inl (.inl e))) fun e =>
      u (.inr (.inl e)) := by
    rintro (e | e)
    exacts [w710725 (Sum.inl (Sum.inl e)), w710725 (Sum.inr (Sum.inl e))]
  have := (hR (fun e => v (.inl e)) (x 0).1).2
  rw [h.sp] at this
  replace := this (le_antisymm ((((a.l.w098096 g r).1 _ _ hp.1).1 _ ad.1.1).1 ad.1).1 ((w456038 _ hp.1.1).1 hp.1).1) (v881710 Δ)
    (fun i => u _ (w601988 q (R i)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (hR (fun e => d t (.inl e)) (x t).1).1.2 (h5 t ht).1 i)) _ ad.1.2.2 w475049
  rwa [w303567, Submodule.smul_mem_iff _ (by simp)] at this
end w175273.N
