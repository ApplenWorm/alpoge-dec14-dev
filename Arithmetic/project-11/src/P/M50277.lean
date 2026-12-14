import P.M31974

section

noncomputable section
namespace w403962.w820376.w057328
open MvPolynomial w357961.w560388.w846893

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def w433003 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) :
    w759676.w330045 K (m + 1) ι :=
  (w759676.w092630 p K (w317477 p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def w573376 (x : w300491 p ι Ω) (v : v973332 fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def w881610 (T : Finset ι) (x : w300491 p ι Ω) :
    w759676.w330045 K (m + 1) ι →ₐ[K] MvPolynomial (v973332 fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (w573376 (m := m) x v) else X v
end Defs

def w618064 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : w300491 p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (w433003 (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def w331910 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : w300491 p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (w759676.w330045 K (m + 1) ι)) (f : w759676.w330045 K (m + 1) ι) (s :
      MvPolynomial (v973332 fun _ : ι => m + 1) Ω),
    eval (w573376 x) s ≠ 0 →
    s * w881610 T x f ∈ Ideal.span (w881610 T x '' G) →
    ∃ s' : w759676.w330045 K (m + 1) ι, ev K
        (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def w011524 : Prop := w618064 → w331910 → w503573

end w403962.w820376.w057328
