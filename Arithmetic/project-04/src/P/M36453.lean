module
public import Mathlib
public import Q.M97701

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

def v973332 {ι : Type} (dep : ι → ℕ) : Type := {v : ι × ℕ // v.2 < dep v.1}

instance {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : DecidableEq (v973332 dep) := Subtype.instDecidableEq

theorem w048810 {ι : Type} [Finite ι] (dep : ι → ℕ) : Finite (v973332 dep) :=
  Finite.of_injective (fun v : v973332 dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩ : Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, w573381⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : j = j' := by simpa using h
    subst this; rfl

instance {ι : Type} [Finite ι] (dep : ι → ℕ) : Fintype (v973332 dep) := @Fintype.ofFinite _ (w048810 dep)

abbrev v129527 (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) : Type := MvPolynomial (v973332 dep) K

abbrev v174850 {ι : Type} (dep : ι → ℕ) : Type := v973332 dep →₀ ℕ

abbrev w300491 (p : ℕ) (ι : Type) (S : Type) : Type := ι → WittVector p S

variable (p : ℕ) {ι : Type} {dep : ι → ℕ}

def w269440 (v : v973332 dep) : ℝ := (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1

def v957260 (ω : ι → ℝ) (a : v174850 dep) : ℝ := Finsupp.weight (fun v => ω v.1.1 * w269440 p v) a

def w731930 [DecidableEq ι] (a : v174850 dep) (l : ι) : ℕ := Finsupp.weight (fun v : v973332 dep => if v.1.1 = l then p ^ v.1.2 else 0) a

section w674746
variable (K : Type) [CommRing K] (dep)

def w271546 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | v957260 p ω a ≤ γ}
def w240864 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | v957260 p ω a < γ}
def w360719 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | γ ≤ v957260 p ω a}
def w518310 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | γ < v957260 p ω a}
def w548977 (ω : ι → ℝ) (γ : ℝ) : Submodule K (v129527 K dep) := restrictSupport K {a | v957260 p ω a = γ}

abbrev w722469 (T : ℝ) : Submodule K (v129527 K dep) := w240864 p dep K 1 T

abbrev w461399 (T : ℝ) : Type := Module.Dual K (w722469 p dep K T)

def w181772 (T : ℝ) (N : Submodule K (v129527 K dep)) : Submodule K (w461399 p dep K T) :=
  (N.comap (w722469 p dep K T).subtype).dualAnnihilator
end w674746

variable [Fact p.Prime]

section maps
variable {p} (K : Type) [CommRing K]

def ev (dep : ι → ℕ) {S : Type} [CommRing S] [Algebra K S] (z : w300491 p ι S) : v129527 K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2

def w300491.map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : w300491 p ι S) : w300491 p ι S' :=
  fun l => WittVector.map f (z l)

variable (p dep) in
def w317477 : w300491 p ι (v129527 K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X (⟨(l, j), h⟩ : v973332 dep) else 0

variable (p dep) in
def w073250 : v129527 K dep →ₐ[K] v129527 (v129527 K dep) dep :=
  ev K dep (w300491.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K) + w317477 p dep (v129527 K dep))

variable (p) in
def D (I : v174850 dep) : Module.End K (v129527 K dep) :=
  ((lcoeff (v129527 K dep) I).restrictScalars K).comp (w073250 p dep K).toLinearMap

variable (dep) in
def v159054 (y : w300491 p ι K) : v129527 K dep →ₐ[K] v129527 K dep :=
  ev K dep (w300491.map (C : K →+* v129527 K dep) y + w317477 p dep K)

variable (dep) in
def w084218 (y : w300491 p ι K) (ω : ι → ℝ) (θ : ℝ) : Submodule K (v129527 K dep) :=
  (w518310 p dep K ω θ).comap (v159054 dep K y).toLinearMap

variable (p) in
def w664217 (y : ι → ℤ) : w300491 p ι K := fun l => (y l : WittVector p K)

def w300491.v254319 {S : Type} [CommRing S] (i : ι → ℕ) (z : w300491 p ι S) : w300491 p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps

def w502878 [DecidableEq ι] (T : Finset ι) : ι → ℝ := fun l => if l ∈ T then 1 else 0

def w949607 (n : ℕ) : Fin 7 → ℕ := fun l => if l = 6 then 1 else n

def w543558 {n : ℕ} (v : Fin 6 × Fin n) : v973332 (w949607 n) :=
  ⟨(v.1.castSucc, v.2), by
    have : v.1.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last v.1).ne
    simp [w949607, this]⟩

def w370381 (n : ℕ) : v973332 (w949607 n) := ⟨(6, 0), by simp [w949607]⟩

end w357961.w560388.w846893
