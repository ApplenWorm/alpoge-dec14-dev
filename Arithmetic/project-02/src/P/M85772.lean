module
public import P.M43982
public import P.M48956

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w434807

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def w401529 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : w548559.w560912 (v129527 K dep) where
  F γ := (w271546 p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := w539713 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0) (zero_mem (w271546 p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := w294710 (p := p) ha hb
    show a * b ∈ w271546 p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def w970900 (u : v973332 dep) : w548559.w560912 (v129527 K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end w434807

theorem w001938 : w434807 := by
  intro p _ K _ _ ι dep m y
  refine ⟨w439130.w966260.w279396.w588920 (m + 1) y, ?_, ?_, ?_⟩
  · rw [w439130.w966260.w279396.w751048]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : w548559.w265716 (w434807.w401529 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ w271546 p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := w439130.w966260.w279396.w714471 (m + 1) hI j hj
    change _ ∈ w271546 p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact w439130.w966260.w279396.w714471 (Φ := w434807.w970900 K dep u) (m + 1) (D := y) (fun i hi => hu i hi) j hj

end w439130.w000119.w851393
