import P.M48317
import P.M18499
import P.M07932
import P.M57298
import P.M74768
set_option autoImplicit false

noncomputable section
namespace w249175.P.v973332
open CategoryTheory AlgebraicGeometry w217432 w123946 Additive
open w439130.w611278 (w864268)
open w439130.w611278.w864268 (w331436)
theorem w743629 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : w331436 P U s = v790910.ev P U s := rfl
variable {K : w186652} {A : w864268 K} {ι G : Type} (c : v209447 A.toOver ι)
theorem w795022 {R : Type} [Field R] {P : Spec (.of R) ⟶ A.toOver.left} {j : ι} (h : ⊤ ≤ P ⁻¹ᵁ c.U j) : c.w588642 P fun i => v790910.ev P (c.U j) (c.t j i) :=
  have o : v790910.ev P (c.U j) (c.t j j) = 1 := by rw [c.one, ← w743629, w963519.w912272 P h, map_one]
  ⟨j, h, (congrArg IsUnit o).mpr isUnit_one, fun i => ((congrArg (· * v790910.ev P (c.U j) (c.t j i)) o).trans (one_mul _)).symm⟩
def v602423 {m : ℕ} (σ : Fin m ≃ ι) : v106995 A m where
  U j := c.U (σ j)
  s j i := c.t (σ j) (σ i)
  cover := (σ.iSup_comp (g := c.U)).trans c.cover
  self _ := c.one _
  inf _ _ := c.inf _ _
  mul R _ _ P i j k h h' := c.mul R (toMul P).left (σ i) (σ j) (σ k) h h'
  inj R _ e P P' j h h' q := by
    have w : (fun i => v790910.ev (toMul P).left (c.U (σ j)) (c.t (σ j) i)) = fun i => v790910.ev (toMul P').left (c.U (σ j)) (c.t (σ j) i) := funext (σ.surjective.forall.2 q)
    exact v209447.w588642.ext (c := c) (e := e) (P := toMul P) (Q := toMul P') (w795022 c h) ((congrArg (c.w588642 (toMul P').left) w).mpr (w795022 c h'))
variable [AddCommGroup G] {x : G → ι → Q} (θ : w207321 A ≃+ G) (co : ∀ P : w207321 A, c.w588642 P.v207258 (x (θ P)))
include co
theorem v477196 {m : ℕ} (σ : Fin m ≃ ι) (y : w207321 A → Fin m → Q) (hy : w963519 (v602423 c σ) y) (P : w207321 A) : w478944 (y P) (x (θ P) ∘ σ) := by
  obtain ⟨j, m, e⟩ := hy P
  have ch := v209447.w588642.w667821 (c := c) (co P) (σ j)
  have u := ch.1.1 m
  exact ⟨(x (θ P) (σ j))⁻¹, inv_ne_zero u.ne_zero, e.trans (funext fun i => (eq_inv_mul_iff_mul_eq₀ u.ne_zero).2 (ch.2 u (σ i)).symm)⟩
theorem v343061 (a : G) (h : w878349 K (x a)) : ∃ P, θ (up A P) = a := by
  obtain ⟨y, w761905, r, w575353, e⟩ := h
  have h := co (θ.symm a)
  rw [θ.apply_symm_apply] at h
  have h' := (v209447.w588642.smul (c := c) (y := y) h).2 ⟨(Units.mk0 r w575353)⁻¹, eq_inv_smul_iff.2 e.symm⟩
  obtain ⟨P, -, w⟩ := v209447.w588642.v478784 (c := c) (RingHom.id K) (algebraMap K Q) (P := (θ.symm a).hom) (x := fun i => ⟨y i, w761905 i⟩) h'
  exact ⟨ofMul P, θ.eq_symm_apply.1 (v790910.w300491.ext w)⟩
theorem den [Fintype ι] (S : Set (v542217 A)) (hS : ∀ b, b ∈ v510590 x (θ '' (up A '' S))) (O : A.toOver.left.Opens) (n : Nonempty O) : ∃ P ∈ S, v251885 P O := by
  obtain ⟨z, w676561⟩ := n
  obtain ⟨j, w481483⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge trivial : z ∈ ⨆ j, c.U j)
  obtain ⟨s, le, w846178⟩ := (c.w255389 j).exists_basicOpen_le (V := O) ⟨z, w676561⟩ w481483
  obtain ⟨_, ⟨P₀, rfl⟩, sub⟩ := v896483 (algebraMap K Q) A.toOver Set.univ _ isClosed_univ (A.toOver.left.basicOpen s).2 ⟨z, trivial, w846178⟩
  obtain ⟨p, hp⟩ := c.gen j s
  obtain ⟨e, q, hq⟩ := v489398 (MvPolynomial.map (algebraMap K Q) p) j
  have key : ∀ P : w207321 A, q ⬝ᵥ v454453 e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.v207258 ⁻¹ᵁ A.toOver.left.basicOpen s := fun P => by
    have ch := v209447.w588642.w667821 (c := c) (co P) j
    have w : ⊤ ≤ P.v207258 ⁻¹ᵁ c.U j → (q ⬝ᵥ v454453 e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.v207258 ⁻¹ᵁ A.toOver.left.basicOpen s) := fun m =>
      ((hq _).2 _ (ch.1.1 m).ne_zero (ch.2 (ch.1.1 m))).trans ((Eq.congr_left ((MvPolynomial.eval_map _ _ p).trans (hp Q _ P.hom m).symm)).not.trans
        (isUnit_iff_ne_zero.symm.trans (w840403.w626910 m s).symm))
    exact ⟨fun n => (w (ch.1.2 ((hq _).1 n).isUnit)).1 n, fun n => (w (w963519.mono P.v207258 (A.toOver.left.basicOpen_le s) n)).2 n⟩
  by_contra h
  refine (key (ofMul P₀)).2 (fun y _ => (sub ⟨y, rfl⟩).2) (hS _ e q ?_)
  rintro _ ⟨_, ⟨P, m, rfl⟩, rfl⟩
  by_contra n
  exact h ⟨P, m, (w963519.w112340 P O).1 (w963519.mono (up A P).v207258 le ((key _).1 n))⟩
end w249175.P.v973332

open w249175.P.v973332 in
theorem w249175.P.v910903 : w249175.w361501 := by
  intro k _ ι G _ _ x L w144888 iL inj w884758 w403806 ex
  obtain ⟨_, w942729⟩ := v089970 (L := L) w144888.ne w144888.add (w217432.v419327 k) (fun g m p w => m _ (iL p w)) inj fun g m a => ex (.ofRingEquiv (f := g) fun z => m z z.2) a
  obtain ⟨⟨X, g, p, i⟩, c, θ, -, co, -⟩ := w123946.v973323.v960740 (k := k) (x := x) ⟨⟨0⟩, w144888.ne, fun a b r e => inj a b ⟨r, fun z => w144888.ne a (by rw [e, z, zero_smul]), e⟩, w942729,
    fun y n h => (w884758 y n h).imp fun a u => u.imp fun _ v => v.2, w403806⟩ (w727006 (L := L) w144888.ne w144888.add)
  let A : w439130.w611278.w864268 k := ⟨X, g, p, i⟩
  exact ⟨A, v602423 (A := A) c (Fintype.equivFin ι).symm, θ, (Fintype.equivFin ι).symm, v477196 (A := A) c θ co _, v343061 (A := A) c θ co, den (A := A) c θ co⟩
