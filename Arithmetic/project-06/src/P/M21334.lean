module
public import P.M84298
public import P.M90144

@[expose] public section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

def w501476 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : v129527 K (w158898 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    w300491.map (φ : v129527 K (w158898 3 (m + 1)) →+* S) (w699512 p K m θ e) =
      w548559.v089970 (w694062 θ)
        ![w300491.map (φ : v129527 K (w158898 3 (m + 1)) →+* S) (w317477 p (w158898 3 (m + 1)) K) 1 ^ e *
            w300491.map (φ : v129527 K (w158898 3 (m + 1)) →+* S) (w317477 p (w158898 3 (m + 1)) K) 2,
          w300491.map (φ : v129527 K (w158898 3 (m + 1)) →+* S) (w317477 p (w158898 3 (m + 1)) K) 0]

def w246978 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : v129527 K (w158898 2 (m + 1))),
    w548559.v052606 (fun v => w694062 (θ v)) m μ₁ μ₂ T (rename (fun v : v973332 (w158898 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : v174850 (w158898 2 (m + 1))) (a : v174850 (w158898 3 (m + 1))),
      a ∈ (ev K _ (w699512 p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * w295993.wt p I ≤ a (v514491 m)

def w611856 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : v174850 (w158898 2 (m + 1))),
    v957260 p 1 a = (Finsupp.weight (w548559.w765952 p) (a.mapDomain fun v : v973332 (w158898 2 (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m

def w144068 : Prop := ∀ q c m l : ℕ, w343242 2 q c m l → w647950 q (c + 2) m l

end w439130.w000119.v692232
