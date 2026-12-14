import Mathlib
import P.M64212
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private lemma w449186 {d n : Type} [Fintype d] [Fintype n] (φ : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (f : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (u : ℂ) (ha : AnalyticAt ℂ a u)
    (hf : ∀ p q, AnalyticAt ℂ (fun w => f w p q) (a u)) :
    AnalyticAt ℂ (fun s => φ (f (a s))) u := by
  classical
  have hsum : (fun s => φ (f (a s))) =
      fun s => ∑ p, ∑ q, f (a s) p q * φ (Matrix.single p q 1) := by
    funext s
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f (a s))]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsum]
  refine Finset.analyticAt_fun_sum _ fun p _ => Finset.analyticAt_fun_sum _ fun q _ => ?_
  exact ((hf p q).comp ha).mul analyticAt_const

private lemma w103559 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n]
    (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (f : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (u : ℂ)
    (ha : ∀ i, DifferentiableAt ℂ (fun t => a t i) u)
    (hf : ∀ p q, DifferentiableAt ℂ (fun w => f w p q) (a u)) :
    HasDerivAt (fun s => φ (f (a s)))
      (φ (∑ i, deriv (fun t => a t i) u • w069117 ℂ f (a u) (Pi.single i 1))) u := by
  classical
  have hsum : ∀ M : Matrix n n ℂ, φ M = ∑ p, ∑ q, M p q * φ (Matrix.single p q 1) := by
    intro M
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hda : HasDerivAt a (∑ i, deriv (fun t => a t i) u • Pi.single i 1) u := by
    have hd : DifferentiableAt ℂ a u := differentiableAt_pi.2 ha
    convert hd.hasDerivAt using 1
    rw [deriv_pi ha]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [show (fun s => φ (f (a s))) = fun s => ∑ p, ∑ q, f (a s) p q * φ (Matrix.single p q 1) from
    funext fun s => hsum _, hsum (∑ i, _)]
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
  convert ((hf p q).hasFDerivAt.comp_hasDerivAt u hda).mul_const (φ (Matrix.single p q 1)) using 1
  congr 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_sum, map_smul, smul_eq_mul]
  rfl

private lemma w861747 {d n κ : Type} [Fintype d] [Fintype n] [Fintype κ]
    (g : (d → ℂ) → Matrix n n ℂ) (ν : κ → (d → ℂ) → ℂ) (h : κ → (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hg : g =ᶠ[𝓝 w] fun x => ∑ k, ν k x • h k x) (hν : ∀ k, DifferentiableAt ℂ (ν k) w)
    (hh : ∀ k p q, DifferentiableAt ℂ (fun x => h k x p q) w) :
    w069117 ℂ g w v = ∑ k, fderiv ℂ (ν k) w v • h k w + ∑ k, ν k w • w069117 ℂ (h k) w v := by
  ext p q
  have hpq : (fun x => g x p q) =ᶠ[𝓝 w] fun x => ∑ k, ν k x * h k x p q :=
    hg.mono fun x hx => by simp [hx, Matrix.sum_apply]
  have H : HasFDerivAt (fun x => ∑ k, ν k x * h k x p q)
      (∑ k, (ν k w • fderiv ℂ (fun x => h k x p q) w + h k w p q • fderiv ℂ (ν k) w)) w :=
    HasFDerivAt.fun_sum fun k _ => (hν k).hasFDerivAt.mul (hh k p q).hasFDerivAt
  simp only [w069117, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    hpq.fderiv_eq, H.fderiv, _root_.sum_apply, _root_.add_apply,
    _root_.smul_apply, Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma w660604 {d n : Type} [Fintype d] [DecidableEq d] [Fintype n]
    (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (u : ℂ) (K : Finset d)
    (μ : d → K → (d → ℂ) → ℂ) (ha : ∀ i, DifferentiableAt ℂ (fun t => a t i) u)
    (hω : ∀ i p q, DifferentiableAt ℂ (fun w => ω i w p q) (a u))
    (hμ : ∀ i k, DifferentiableAt ℂ (μ i k) (a u))
    (hrep : ∀ᶠ w in 𝓝 (a u), ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w)
    (hli : LinearIndependent ℂ (fun k : K => ω k.1 (a u)))
    (h0 : ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0)
    (hsym : ∀ j, ∑ i, deriv (fun t => a t i) u •
      (w069117 ℂ (ω j) (a u) (Pi.single i 1) - w069117 ℂ (ω i) (a u) (Pi.single j 1)) = 0) (k : K) :
    deriv (fun s => φ (ω k.1 (a s))) u = ∑ l : K,
      (∑ i, deriv (fun t => a t i) u * fderiv ℂ (μ i l) (a u) (Pi.single k.1 1)) * φ (ω l.1 (a u)) := by
  classical
  rw [(w103559 φ (ω k.1) a u ha (hω k.1)).deriv]
  have hswap : ∑ i, deriv (fun t => a t i) u • w069117 ℂ (ω k.1) (a u) (Pi.single i 1) =
      ∑ i, deriv (fun t => a t i) u • w069117 ℂ (ω i) (a u) (Pi.single k.1 1) := by
    have := hsym k.1
    simp only [smul_sub, Finset.sum_sub_distrib] at this
    exact sub_eq_zero.1 this
  have w579418 : ∀ l : K, ∑ i, deriv (fun t => a t i) u * μ i l (a u) = 0 := by
    have h1 : ∑ l : K, (∑ i, deriv (fun t => a t i) u * μ i l (a u)) • ω l.1 (a u) = 0 := by
      rw [← h0]
      simp_rw [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrep.self_of_nhds i, Finset.smul_sum]
    exact Fintype.linearIndependent_iff.1 hli _ h1
  have w728137 : ∀ i, w069117 ℂ (ω i) (a u) (Pi.single k.1 1) =
      ∑ l : K, fderiv ℂ (μ i l) (a u) (Pi.single k.1 1) • ω l.1 (a u) +
        ∑ l : K, μ i l (a u) • w069117 ℂ (ω l.1) (a u) (Pi.single k.1 1) := fun i =>
    w861747 (ω i) (μ i) (fun l => ω l.1) (a u) (Pi.single k.1 1)
      (hrep.mono fun _ hx => hx i) (hμ i) (fun l => hω l.1)
  rw [hswap, Finset.sum_congr rfl fun i _ => by rw [w728137 i]]
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset K))
    (f := fun i l =>
      (deriv (fun t => a t i) u * μ i l (a u)) • w069117 ℂ (ω l.1) (a u) (Pi.single k.1 1))]
  simp only [← Finset.sum_smul, w579418, zero_smul, Finset.sum_const_zero, add_zero, map_sum,
    map_smul, smul_eq_mul]

theorem w544022 : w215268 := by
  intro hB0 d n _ _ _ ω a w780697 K μ ha hω hμ hbasis w908484
  classical
  set V := Submodule.span ℂ (Set.range fun i => ω i (a w780697))
  let b := Module.finBasis ℂ (Matrix n n ℂ ⧸ V)
  have hai : ∀ i, AnalyticAt ℂ (fun t => a t i) w780697 := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _).comp ha
  have w330609 : ∀ i p q, AnalyticAt ℂ (fun w => ω i w p q) (a w780697) := fun i p q =>
    hω i p q (a w780697) rfl
  have w752278 : ∀ᶠ u in 𝓝 w780697, (∀ i, AnalyticAt ℂ (fun t => a t i) u) ∧
      (∀ i p q, AnalyticAt ℂ (fun w => ω i w p q) (a u)) ∧ (∀ i k, AnalyticAt ℂ (μ i k) (a u)) ∧
      ∀ᶠ w in 𝓝 (a u), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧
        ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w := by
    have h1 := Filter.eventually_all.2 fun i => (hai i).eventually_analyticAt
    have h2 := (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun p =>
      Filter.eventually_all.2 fun q => (w330609 i p q).eventually_analyticAt).and
      ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k =>
        (hμ i k).eventually_analyticAt).and (eventually_eventually_nhds.2 hbasis))
    filter_upwards [h1, ha.continuousAt.eventually h2] with u w794512 h2u
    exact ⟨w794512, h2u.1, h2u.2.1, h2u.2.2⟩
  set A : ℂ → K → K → ℂ := fun t k l =>
    ∑ i, deriv (fun s => a s i) t * fderiv ℂ (μ i l) (a t) (Pi.single k.1 1)
  have hA : ∀ k l, AnalyticAt ℂ (fun t => A t k l) w780697 := by
    intro k l
    refine Finset.analyticAt_fun_sum _ fun i _ => (hai i).deriv.mul ?_
    have hd : AnalyticAt ℂ (fun t => fderiv ℂ (μ i l) (a t)) w780697 := (hμ i l).fderiv.comp ha
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k.1 (1 : ℂ))).analyticAt _).comp hd
  have key : ∀ m, ∀ᶠ u in 𝓝 w780697, ∀ k : K, b.coord m (V.mkQ (ω k.1 (a u))) = 0 := by
    intro m
    set φ : Matrix n n ℂ →ₗ[ℂ] ℂ := (b.coord m).comp V.mkQ with hφ
    refine (hB0 K (fun u k => φ (ω k.1 (a u))) A w780697
      (fun k => w449186 φ _ a w780697 ha (w330609 k.1)) hA ?_ ?_).mono
      fun u hu k => congrFun hu k
    · filter_upwards [w752278, w908484] with u hu hu'
      obtain ⟨h1, h2, h3, h4⟩ := hu
      intro k
      exact w660604 φ ω a u K μ (fun i => (h1 i).differentiableAt)
        (fun i p q => (h2 i p q).differentiableAt) (fun i k => (h3 i k).differentiableAt)
        (h4.mono fun _ h => h.2) h4.self_of_nhds.1 hu'.1 hu'.2 k
    · funext k
      have hk : V.mkQ (ω k.1 (a w780697)) = 0 :=
        (Submodule.Quotient.mk_eq_zero V).2 (Submodule.subset_span ⟨k.1, rfl⟩)
      simp [hφ, hk]
  filter_upwards [Filter.eventually_all.2 key, ha.continuousAt.eventually hbasis] with u hu hb j
  rw [hb.2 j]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  have hq : V.mkQ (ω k.1 (a u)) = 0 := b.ext_elem fun m => by simpa using hu m k
  simpa using hq

end w810138.w468798
