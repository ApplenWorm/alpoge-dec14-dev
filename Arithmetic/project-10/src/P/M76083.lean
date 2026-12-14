import P.M57609
import P.M59360

noncomputable section
namespace w439130.w873140
open w357961.w560388.w779380 (w646443)
open w357961.w560388.w846893 (v174850 v973332 v129527 w935783)
open w357961.w560388.w846893.w458571 (w344183 w180756 w451943)

section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem w622212 (ω : ι → ℝ) (t s : v973332 dep → ℕ) :
    w404436 p ω (t + s) = w404436 p ω t + w404436 p ω s := by
  simp only [w404436, w614340, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem w658380 (ω : ι → ℝ) (s : v174850 dep) :
    w404436 p ω s = w935783 p ω s := by
  rw [w935783, w344183]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [w614340]
  ring

variable (p) in
private def w526631 (a : v174850 dep) (t u : v973332 dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, w404436 p ω u = w404436 p ω t + w935783 p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

private theorem w874963 {a b : v174850 dep} {t e u : v973332 dep → ℕ} (hb : w526631 p b t e)
    (ha : w526631 p a e u) : w526631 p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, w180756]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

private theorem w226411 (t : v973332 dep → ℕ) (s : v174850 dep) : w526631 p s t (t + s) := by
  refine ⟨fun ω => by rw [w622212, w658380], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

private theorem w527731 {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : v973332 dep} {s : v174850 dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ w935783 p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : w935783 p ω s = w935783 p ω (Finsupp.single β 1) := by
  have key : w935783 p ω s = ω β.1.1 * w935783 p 1 s := by
    rw [w935783, w935783, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, w451943]
  ring

namespace w404550
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : w404550 p dep)

private def w492574 (R : (v973332 dep → ℕ) → (v973332 dep → ℕ) → Prop) (f : Z.N.tov747052.w775052) : Prop :=
  ∀ t u, Z.G.π u * f * Z.G.π t ≠ 0 → R t u

private theorem w934782 : ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total

private theorem w529102 (f : Z.N.tov747052.w775052) :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u * f * Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u) * f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.w934782, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem w296386 (f g : Z.N.tov747052.w775052) (t u : v973332 dep → ℕ) :
    Z.G.π u * (f * g) * Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u * f * Z.G.π e * (Z.G.π e * g * Z.G.π t) := by
  rw [show f * g = f * (∑ e ∈ Z.G.π.support, Z.G.π e) * g by rw [Z.w934782, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]

private theorem w547595 (R : (v973332 dep → ℕ) → (v973332 dep → ℕ) → Prop) : Z.w492574 R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem w632372 {R : (v973332 dep → ℕ) → (v973332 dep → ℕ) → Prop} {f g : Z.N.tov747052.w775052}
    (hf : Z.w492574 R f) (hg : Z.w492574 R g) : Z.w492574 R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases w029106 : Z.G.π u * f * Z.G.π t = 0
  · rw [w029106, zero_add] at h
    exact hg t u h
  · exact hf t u w029106

private theorem w995191 {R : (v973332 dep → ℕ) → (v973332 dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → Z.N.tov747052.w775052) (h : ∀ k ∈ s, Z.w492574 R (f k)) : Z.w492574 R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.w492574 R) (fun _ _ => Z.w632372) (Z.w547595 R) h

private theorem w928814 {R : (v973332 dep → ℕ) → (v973332 dep → ℕ) → Prop} {f : Z.N.tov747052.w775052}
    (c : w646443 p) (hf : Z.w492574 R f) : Z.w492574 R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem w520627 {R R' R'' : (v973332 dep → ℕ) → (v973332 dep → ℕ) → Prop}
    {f g : Z.N.tov747052.w775052} (hf : Z.w492574 R f) (hg : Z.w492574 R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.w492574 R'' (f * g) := fun t u w713276 => by
  rw [Z.w296386] at w713276
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero w713276
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem w688591 {R : (v973332 dep → ℕ) → (v973332 dep → ℕ) → Prop}
    {f : Z.N.tov747052.w775052} (s : v973332 dep → ℕ) (hf : ∀ t, f * Z.G.π t = Z.G.π (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.w492574 R f := fun t u w713276 => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.w775305 u _ hu, zero_mul] at w713276
    exact (w713276 rfl).elim

private theorem w723604 {R R' : (v973332 dep → ℕ) → (v973332 dep → ℕ) → Prop} {f : Z.N.tov747052.w775052}
    (hf : Z.w492574 R f) (h : ∀ t u, R t u → R' t u) : Z.w492574 R' f :=
  fun t u w713276 => h t u (hf t u w713276)

section w206259
variable [Fintype ι]

private theorem w188206 : Z.w492574 (w526631 p 0) 1 :=
  Z.w688591 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using w226411 (p := p) t 0

private theorem w784258 (β : v973332 dep) :
    Z.w492574 (w526631 p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.w632372 (Z.w688591 (Pi.single β 1) (Z.w727026 β) fun t => ?_)
    (Z.w995191 _ _ fun s hs => Z.w688591 s (Z.w410106 β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact w226411 t _
  · have hl := Z.w734052 β s hs
    have w713276 : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [w935783, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 w713276
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(w226411 (p := p) t s).1, w527731 hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem w837281 (β : v973332 dep) (k : ℕ) :
    Z.w492574 (w526631 p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.w188206
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.w520627 ih (Z.w784258 β) fun _ _ _ hb ha => w874963 hb ha

private theorem w599557 (a : v174850 dep) :
    Z.w492574 (w526631 p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.w188206
  | add a b ha hb =>
    rw [← mul_one (1 : w646443 p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.w520627 ha hb fun _ _ _ hb' ha' => w874963 hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.w837281 β k

end w206259

private theorem w804607 [Finite ι] (ψ : v129527 (w646443 p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have w680730 : Z.w492574 (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.w995191 _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.w928814 _ (Z.w723604 (Z.w599557 a) fun t u h => by have := h.2; omega)
  have w462571 : ∀ m : ℕ, Z.w492574 (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.ϱ ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.w688591 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.w520627 ih w680730 fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.w529102 (Z.ϱ ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra w713276
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := w462571 (top + 1) t u w713276
  omega

end w404550

theorem w227058 : w556306 := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.w599557 a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.w804607 (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end w439130.w873140
