module
public import P.M21121

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

def v827334.w899665 {k : Type} [Field k] {𝒮 : w192698 k} {R : Type} [CommRing R]
    [Algebra k R] (M : v827334 𝒮 R) (p : ℕ) (P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord R) :
    Prop :=
  ∃ (δ : M.w270233 → R) (w287526 : 𝒮.Frame → Fin 𝒮.dim → M.w335355.w382262)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.w335355.w382262), w221475 p M.w335355.base 1 δ ∧
    (∀ f, M.w335355.w909234 p (M.w802952 f) δ (w287526 f) (ϖ f)) ∧
    ∀ l f, P l f = M.w823243.polynomial l.1 l.2 (w287526 f) (ϖ f)

def v420879.w116216 {k : Type} [Field k] {𝒮 : w192698 k} (𝒜 : v420879 𝒮) (p : ℕ)
    (P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop :=
  𝒜.gen.w899665 p (fun l f => map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) (P l f)) ∧
    ∀ a, (𝒜.loc a).w899665 p fun l f => map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (P l f)

def w732178 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : w194980 g n n' ι B S R K) (ε : R)
    (δ : B → R), w221475 p 𝒟.base ε δ → ∃ ϖ, 𝒟.w026080 p ε δ ϖ

theorem w173760 (h : w101962) (h' : w775346) : w732178 := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  obtain ⟨δ', w472162⟩ := h p g n n' ι B S R K 𝒟 ε δ hδ
  exact h' p g n n' ι B S R K 𝒟 ε δ δ' w472162

def w735260 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : w192698 k) (R : Type)
    [CommRing R] [Nontrivial R] [Algebra k R] (M : v827334 𝒮 R), ∃ P, M.w899665 p P

def w102075 : Prop := w925734 → w155399 → w732178 → w735260

def w633308 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : w192698 k)
    (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (M : v827334 𝒮 R)
    (P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord R) (l : 𝒮.v493898) (f : 𝒮.Frame)
    (Q : MvPolynomial 𝒮.Coord R) (κ : R), M.w899665 p P →
    IsUnit (M.coord (𝒮.red (𝒮.jacobian f))) →
    (∀ δ ϖ, w221475 p M.w335355.base 1 δ → M.w335355.w026080 p 1 δ ϖ →
      eval (fun i => δ (algebraMap _ _ (𝒮.frame f i))) Q =
        κ * M.coord (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * M.w823243.w774583 (RingHom.id R)
          l.1 l.2 fun a => M.w823243.v157218 (RingHom.id R) (ϖ a)) → Q = C κ * P l f

def w823187 : Prop :=
  w155399 → w732178 → v719383 → w261628 → w633308

def v633830 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : w192698 k)
    (𝒜 : v420879 𝒮), ∃ P, 𝒜.w116216 p P

def w631774 : Prop := w735260 → w633308 → v719383 → v633830

def w433109 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : w192698 k)
    (𝒜 : v420879 𝒮) (P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.w116216 p P →
    ∀ (t : kˣ) (z : k) l f,
      eval₂ (C.comp ((𝒜.w049599 t).w621966 : 𝒮.Red →+* 𝒮.Red))
        (fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) =
          (t : k) ^ 𝒮.v668546 p • P l f

def w291636 : Prop := w944289 → v719383 → w633308 → w433109

def w944954 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : w192698 k)
    (𝒜 : v420879 𝒮) (P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.w116216 p P →
    ∀ l f, (P l f).totalDegree ≤ 𝒮.dim ∧
      (∀ I : 𝒮.Coord →₀ ℕ, (P l f).coeff I = 0 ∨
        ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.v668546 p ∧ (P l f).coeff I ∈ 𝒮.grade d) ∧
      ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
        eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) = eval₂ x t (P l f)

def w124981 : Prop :=
  w545823 → w940438 → w978262 → w433109 → w944954

def w384203 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : w192698 k)
    (𝒜 : v420879 𝒮) (P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.w116216 p P →
    ∀ l (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.v665085 x →
      w221475 p (x.comp 𝒮.red) 1 δ → ∀ f f',
        x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.v080867 x δ f (P l f) =
          x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.v080867 x δ f' (P l f')

def w717116 : Prop := w925734 → w142632 → w384203

def w002061 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : w192698 k)
    (𝒜 : v420879 𝒮) (P : 𝒮.v493898 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.w116216 p P →
    ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.v703907 x →
      x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def w512608 : Prop := w445305 → w002061

def w567691 : Prop := w086711 → w150282 → w699625

theorem w462286 (h₁ : v633830) (h₂ : w944954) (h₃ : w384203)
    (h₄ : w002061) : w150282 := by
  intro p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := h₁ p k 𝒮 𝒜
  exact ⟨P, fun l => ⟨fun f => (h₂ p k 𝒮 𝒜 P hP l f).1, fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.1,
    fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.2, h₃ p k 𝒮 𝒜 P hP l⟩, h₄ p k 𝒮 𝒜 P hP⟩

end w439130.w611278.v160468
