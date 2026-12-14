module
public import P.M11274
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace w387988.w875162
open MvPowerSeries _root_.w387988.w875162.v885640

namespace w914200

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem w894179 (x : Fin 2 → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (w324956 x f) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (w693501 0)^[μ 0] ((w693501 1)^[μ 1] f) x := rfl

theorem w388288 (x : Fin 2 → ℂ) : constantCoeff (w324956 x f) = f x := by
  simp [← coeff_zero_eq_constantCoeff_apply, w894179]

theorem w035912 (hf : f ∈ w112260) (hg : g ∈ w112260) (x : Fin 2 → ℂ) : w324956 x (f + g) = w324956 x f + w324956 x g := by
  ext μ
  rw [map_add, w894179, w894179, w894179, v520641 hf hg, v520641 (w655789 hf 1 _) (w655789 hg 1 _)]
  simp [mul_add]

theorem w496401 (hf : f ∈ w112260) (c : ℂ) (x : Fin 2 → ℂ) : w324956 x (c • f) = c • w324956 x f := by
  ext μ
  rw [map_smul, w894179, w894179, w265063 hf, w265063 (w655789 hf 1 _)]
  simp [smul_eq_mul]
  ring

theorem w907668 (hf : f ∈ w112260) (x : Fin 2 → ℂ) (i : Fin 2) :
    w324956 x (w693501 i f) = pderiv i (w324956 x f) := by
  ext μ
  rw [coeff_pderiv, w894179, w894179]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      add_zero, w566743 hf]
    rw [Nat.factorial_succ, Function.iterate_succ_apply]
    push_cast
    field_simp
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      add_zero, ← Function.iterate_succ_apply (w693501 1)]
    rw [Nat.factorial_succ]
    push_cast
    field_simp

theorem w914486 {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + Finsupp.single i 1))
    (μ : Fin 2 →₀ ℕ) : P μ := by
  refine Finsupp.induction μ h₀ fun a b ν _ hb hν => ?_
  clear hb
  induction b with
  | zero => simpa using hν
  | succ b ih => rw [Finsupp.single_add, add_right_comm]; exact h _ _ ih

theorem w577644 (F : w599573 ℂ) (ν : Fin 2 →₀ ℕ) (i : Fin 2) :
    coeff (ν + Finsupp.single i 1) F = ((ν i : ℂ) + 1)⁻¹ * coeff ν (pderiv i F) := by
  rw [coeff_pderiv, mul_comm, mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero _)]

theorem w793724 (i : Fin 2) : w693501 i 0 = 0 := w545242 0 i

theorem w854533 (x : Fin 2 → ℂ) : w324956 x 0 = 0 := by
  ext μ
  rw [w894179, Function.iterate_fixed (w793724 1), Function.iterate_fixed (w793724 0)]
  simp

theorem w199389 (x : Fin 2 → ℂ) : w324956 x 1 = 1 := by
  refine pderiv.ext (fun i => ?_) ?_
  · rw [← w907668 (one_mem w112260), show (1 : (Fin 2 → ℂ) → ℂ) = fun _ => 1 from rfl, w545242,
      w854533, pderiv_one]
  · rw [w388288, map_one]
    rfl

theorem w871760 (hf : f ∈ w112260) (hg : g ∈ w112260) (x : Fin 2 → ℂ) : w324956 x (f * g) = w324956 x f * w324956 x g := by
  suffices h : ∀ μ f g, f ∈ w112260 → g ∈ w112260 → coeff μ (w324956 x (f * g)) = coeff μ (w324956 x f * w324956 x g) from
    MvPowerSeries.ext fun μ => h μ f g hf hg
  refine w914486 (fun f g _ _ => ?_) fun ν i ih f g hf hg => ?_
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, w388288,
      w388288, w388288]
    rfl
  · rw [w577644, w577644, ← w907668 (mul_mem hf hg), w286850 hf hg,
      w035912 (mul_mem (w868415 hf i) hg) (mul_mem hf (w868415 hg i)), map_add,
      ih _ _ (w868415 hf i) hg, ih _ _ hf (w868415 hg i), Derivation.leibniz, ← w907668 hf,
      ← w907668 hg, smul_eq_mul, smul_eq_mul, map_add, add_comm (coeff ν (w324956 x f * _)), mul_comm (w324956 x g)]

def w637658 (x : Fin 2 → ℂ) : w112260 →ₐ[ℂ] w599573 ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun f => w324956 x f
      map_add' := fun f g => w035912 f.2 g.2 x
      map_smul' := fun c f => w496401 f.2 c x }
    (w199389 x) fun f g => w871760 f.2 g.2 x

theorem w487646 (f : (Fin 2 → ℂ) → ℂ) (x y : Fin 2 → ℂ) : w324956 x (fun z => f (z + y)) = w324956 (x + y) f := by
  ext μ
  rw [w894179, w894179, w005889, w005889]

theorem w595442 (hf : f ∈ w112260) (x v : Fin 2 → ℂ) :
    deriv (fun t : ℂ => f (x + t • v)) = fun t => fderiv ℂ f (x + t • v) v := by
  funext t
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact ((v357307 hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem w189290 (v : Fin 2 → ℂ) :
    (fun z => fderiv ℂ f z v) = v 0 • w693501 0 f + v 1 • w693501 1 f := funext fun z => by
  have w573381 : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [w573381]
  simp [w693501]

theorem w705998 (hf : f ∈ w112260) (x v : Fin 2 → ℂ) :
    w324956 x (fun z => fderiv ℂ f z v) = w578634 v (w324956 x f) := by
  rw [w189290, w035912 (w112260.smul_mem (w868415 hf 0) _) (w112260.smul_mem (w868415 hf 1) _),
    w496401 (w868415 hf 0), w496401 (w868415 hf 1), w907668 hf, w907668 hf, w578634,
    Fin.sum_univ_two]

theorem w455344 (hf : f ∈ w112260) (v : Fin 2 → ℂ) (k : ℕ) :
    (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f ∈ w112260 := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (w856735 hf v)

theorem w928824 (hf : f ∈ w112260) (x v : Fin 2 → ℂ) (k : ℕ) :
    (w578634 v)^[k] (w324956 x f) = w324956 x ((fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ← w705998 hf, ih (w856735 hf v),
      Function.iterate_succ_apply]

theorem w672697 (hf : f ∈ w112260) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) =
      fun t => (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f (x + t • v) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ', w595442 hf, ih (w856735 hf v), Function.iterate_succ_apply]

theorem w638423 (hf : f ∈ w112260) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((w578634 v)^[k] (w324956 x f)) := by
  rw [w672697 hf, w928824 hf, w388288]
  simp only [zero_smul, add_zero]

theorem w266312 (hf : f ∈ w112260) (x : Fin 2 → ℂ) (h : w324956 x f = 0) : f = 0 := funext fun z => by
  have hk : ∀ k, iteratedDeriv k (fun t : ℂ => f (x + t • (z - x))) 0 = 0 := fun k => by
    rw [w638423 hf, h, Function.iterate_fixed (by simp [w578634]), map_zero]
  have hd : Differentiable ℂ fun t : ℂ => f (x + t • (z - x)) := fun t =>
    (v357307 hf _).comp t ((differentiableAt_id.smul_const _).const_add x)
  have e := Complex.taylorSeries_eq_of_entire hd 0 1
  simp only [hk, smul_zero, tsum_zero, one_smul, add_sub_cancel] at e
  exact e.symm

end w914200

open w914200 in
theorem w496375 : w914200 := fun x =>
  ⟨⟨w637658 x, (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (w266312 f.2 x hf), fun _ => rfl⟩,
    fun _ hf => ⟨fun i => ⟨w868415 hf i, w907668 hf x i⟩, w487646 _ x,
      w638423 hf x⟩⟩

end w387988.w875162
