import P.M30886

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

namespace w932107

variable {p : ℕ} {K : Type} [Field K]

theorem w201548 [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : w300491 p ι S) (Q : v129527 K dep) :
    ev K dep (w300491.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [w300491.map, WittVector.map_coeff]

theorem w480998 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : w300491 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem w114621 [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : w300491 p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (w092630 p K z P) = WittVector.truncate n (w092630 p K z' P) := by
  unfold w092630
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem w656950 [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : w300491 p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (w092630 p K z P) = w092630 p K (w300491.map f.toRingHom z) P := by
  unfold w092630
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem w695311 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : w300491 p ι S) (v : v973332 dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem w920867 [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : w300491 p ι S) (l : ι) :
    WittVector.truncate n
        (w300491.map (ev K (fun _ : ι => n) z).toRingHom (w317477 p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, w300491.map, WittVector.map_coeff, w317477, WittVector.coeff_mk, j.2,
    dite_true]
  exact w695311 _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def w636893 : w007973 K n α := (w092630 p K (w317477 p (fun _ : α => n) K) den).coeff 0

abbrev w277551 : Type := Localization.Away (w636893 p K n den)

def w937253 : w300491 p α (w277551 p K n den) :=
  w300491.map (IsScalarTower.toAlgHom K (w007973 K n α) (w277551 p K n den)).toRingHom
    (w317477 p (fun _ : α => n) K)

theorem w651936 :
    (w092630 p K (w937253 p K n den) den).coeff 0 =
      algebraMap _ (w277551 p K n den) (w636893 p K n den) := by
  rw [w937253, ← w656950, WittVector.map_coeff]
  rfl

def w077511 [CharP (w277551 p K n den) p] : (WittVector p (w277551 p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (w636893 p K n den)).unit)
    (A := w092630 p K (w937253 p K n den) den) (by
      rw [w651936, IsUnit.unit_spec])

def w819356 [CharP (w277551 p K n den) p] : w300491 p (α ⊕ β) (w277551 p K n den) :=
  Sum.elim (w937253 p K n den) fun l =>
    ↑(w077511 p K n den)⁻¹ * w092630 p K (w937253 p K n den) (num l)

theorem w948931 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : w300491 p α S) :
    ev K (fun _ : α => n) x (w636893 p K n den) = (w092630 p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (w114621 n _ x (w920867 (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← w656950, WittVector.map_coeff]
  rfl

def w102570 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : w300491 p α S)
    (h : IsUnit ((w092630 p K x den).coeff 0)) : w277551 p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (w636893 p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, w948931 p K n den hn]
    exact h.pow k)

theorem w636467 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : w300491 p α S)
    (h : IsUnit ((w092630 p K x den).coeff 0)) (r : w007973 K n α) :
    w102570 p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [w102570, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem w549802 [CharP (w277551 p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : w300491 p (α ⊕ β) S) (h : IsUnit ((w092630 p K (x ∘ .inl) den).coeff 0))
    (w317217 : ∀ l, w092630 p K (x ∘ .inl) den * x (.inr l) = w092630 p K (x ∘ .inl) (num l))
    (A : w007973 K n (α ⊕ β)) :
    ev K _ x A = w102570 p K n den hn (x ∘ .inl) h (ev K _ (w819356 p K n den num) A) := by
  set ψ := w102570 p K n den hn (x ∘ .inl) h
  have w559697 : ∀ a, WittVector.truncate n (w300491.map ψ.toRingHom (w937253 p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : w300491.map ψ.toRingHom (w937253 p K n den) a =
        w300491.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (w317477 p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [w300491.map, w937253, WittVector.map_coeff]
      exact w636467 p K n den hn _ h _
    rw [e, w920867]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (w092630 p K (w937253 p K n den) P)) =
      WittVector.truncate n (w092630 p K (x ∘ .inl) P) := fun P => by
    rw [w656950]
    exact w114621 n _ _ w559697 P
  have key : ∀ l, WittVector.truncate n (w300491.map ψ.toRingHom (w819356 p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact w559697 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(w077511 p K n den)⁻¹) *
          WittVector.truncate n (w092630 p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(w077511 p K n den) : WittVector p (w277551 p K n den)) =
            w092630 p K (w937253 p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : w300491.map ψ.toRingHom (w819356 p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(w077511 p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (w092630 p K (w937253 p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← w317217 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← w201548, w480998 n x (w300491.map ψ.toRingHom (w819356 p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem w860281 : w570292 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 w317217 hA
  have hu : IsUnit ((w092630 p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (w277551 p K n den) :=
    (w102570 p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (w277551 p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have w579418 : ev K _ (w819356 p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (w636893 p K n den))
      (ev K _ (w819356 p K n den num) A)
    have h1 := congrArg (w102570 p K n den hn _ hu) hrm
    rw [map_mul, ← w549802 p K n den num hn x hu w317217 A, hA, zero_mul, w636467] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' w918091 w619238
  rw [w549802 p K n den num hn x' (isUnit_iff_ne_zero.mpr w918091) w619238 A, w579418, map_zero]

end w932107

open w932107 in
theorem w993071 : w932107 := fun _ => w860281

end w439130.w078010
