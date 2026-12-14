module
public import P.M93393

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162
open w357961 MvPolynomial w439130.w966260.Core

variable {γ Φ B : Type} {s A : ℕ}

def w036170 (γ B : Type) (s A : ℕ) :
    MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ :=
  (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ).toRingHom

def w072187 (g : w241067 B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ :=
  X (.inr (.inr (g, false)))

def w107080 (g : w241067 B s A) : MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ :=
  X (.inr (.inr (g, true)))

open Classical in
def w202073 [Fintype B] (E : ℕ) (f : w241067 B s A) :
    MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ :=
  ∏ g ∈ Finset.univ.erase f, (w072187 g * w107080 g) ^ E

open Classical in
theorem w953913 [Fintype B] (E : ℕ) (f : w241067 B s A) :
    (w072187 f * w107080 f : MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ) ^ E * w202073 E f =
      ∏ g, (w072187 g * w107080 g) ^ E := by
  unfold w202073
  exact Finset.mul_prod_erase _ (fun g => (w072187 g * w107080 g) ^ E) (Finset.mem_univ f)

def w232937 [Fintype B] (𝓜 : v827334 γ s Φ B) (A l E : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ :=
  w036170 γ B s A 𝓜.dl ^ (l + 1) * ∏ g, (w072187 g * w107080 g) ^ E

def w430335 [Fintype B] (𝓜 : v827334 γ s Φ B) (A l E : ℕ) (f : w241067 B s A) (j a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ :=
  w036170 γ B s A 𝓜.dl ^ (l + 1 - j) * w202073 E f * w072187 f ^ (E - a) * w107080 f ^ (E - b)

theorem w570866 [Fintype B] (𝓜 : v827334 γ s Φ B) (A l E : ℕ) (f : w241067 B s A) {j a b : ℕ}
    (hj : j ≤ l + 1) (ha : a ≤ E) (hb : b ≤ E) :
    w036170 γ B s A 𝓜.dl ^ j * w072187 f ^ a * w107080 f ^ b * w430335 𝓜 A l E f j a b =
      w232937 𝓜 A l E := by
  rw [w232937, ← w953913 E f, w430335, mul_pow,
    ← pow_mul_pow_sub (w036170 γ B s A 𝓜.dl) hj,
    ← pow_mul_pow_sub (w072187 f : MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ) ha,
    ← pow_mul_pow_sub (w107080 f : MvPolynomial (γ ⊕ (Fin s ⊕ w241067 B s A × Bool)) ℤ) hb]
  ring

theorem w690462 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ w241067 B s A × Bool → S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    w294026 κ x (w036170 γ B s A P) = w294026 κ (fun i => x (.inl i)) P := by
  show eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) x) (rename (Sum.map id Sum.inl) P) =
    eval₂ (Int.castRingHom S) (Sum.elim (fun g => (κ g : S)) fun i => x (.inl i)) P
  rw [eval₂_rename]
  congr 1
  funext v
  cases v <;> rfl

theorem w141111 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ w241067 B s A × Bool → S)
    (g : w241067 B s A) : w294026 κ x (w072187 g) = x (.inr (g, false)) :=
  eval₂_X _ _ _

theorem w193859 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ w241067 B s A × Bool → S)
    (g : w241067 B s A) : w294026 κ x (w107080 g) = x (.inr (g, true)) :=
  eval₂_X _ _ _

section
variable {γ ι S : Type} [CommRing S] (κ : γ → ℤ) (x : ι → S) (Θ : S)

theorem w183078 (a b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w634623 κ x Θ (a * b) = w634623 κ x Θ a * w634623 κ x Θ b :=
  Polynomial.eval₂_mul _ _

theorem w956650 (r : MvPolynomial (γ ⊕ ι) ℤ) : w634623 κ x Θ (Polynomial.C r) = w294026 κ x r :=
  Polynomial.eval₂_C _ _

theorem w954877 : w634623 κ x Θ (Polynomial.X : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) = Θ :=
  Polynomial.eval₂_X _ _

theorem w700724 (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (n : ℕ) :
    w634623 κ x Θ (a ^ n) = w634623 κ x Θ a ^ n :=
  Polynomial.eval₂_pow _ _ _
end

theorem w956242 (κ : γ → ℤ) {S : Type} [CommRing S] (x : Fin s ⊕ w241067 B s A × Bool → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w634623 κ x Θ (a.map (w036170 γ B s A)) = w634623 κ (fun i => x (.inl i)) Θ a := by
  unfold w634623
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun P => w690462 κ x P

theorem w241067.w286961 (f : w241067 B s A) (i : Fin s) : -(A : ℤ) ≤ f.w891010 i ∧ f.w891010 i ≤ A :=
  (f.2.2 i).2

theorem w241067.w389600 (l c W : ℕ) (f : w241067 B s A) : f.w168884 l c W ≤ W := by
  unfold w241067.w168884
  split_ifs <;> omega

def w325435 [Fintype B] (𝓜 : v827334 γ s Φ B) (A l c W D₀ : ℕ) (w379032 : w241067 B s A) :
    w891346 γ Φ B s A where
  D := w232937 𝓜 A l (A + W + D₀ + 1)
  W := 𝓜.W.map (w036170 γ B s A)
  y f := Sum.elim
    (fun a => Polynomial.C (w430335 𝓜 A l (A + W + D₀ + 1) f 1 0 0 * w107080 f) *
      (𝓜.el a).map (w036170 γ B s A))
    (Sum.elim (fun _ => Polynomial.C (w232937 𝓜 A l (A + W + D₀ + 1) * w107080 f)) fun i =>
      Polynomial.C (w430335 𝓜 A l (A + W + D₀ + 1) f 1 (-(f.w891010 i + f.v874003)).toNat 0 *
        w072187 f ^ (f.w891010 i + f.v874003).toNat) * (𝓜.el (𝓜.inv (𝓜.fr f.1 i))).map (w036170 γ B s A))
  be f := Polynomial.C (w430335 𝓜 A l (A + W + D₀ + 1) f l (f.w168884 l c W) D₀) *
    (𝓜.el (𝓜.w353116 f.1)).map (w036170 γ B s A) ^ l
  w456816 f o := o.elim 0 fun i => (𝓜.el (𝓜.fr f.1 i)).map (w036170 γ B s A)
  w646542 f o := o.elim Polynomial.X fun i => (𝓜.mp (𝓜.fr f.1 i)).map (w036170 γ B s A)
  w476996 f o := o.elim (Polynomial.C (w232937 𝓜 A l (A + W + D₀ + 1) * w072187 f)) fun i =>
    Polynomial.C (w430335 𝓜 A l (A + W + D₀ + 1) f 1 (f.w891010 i).toNat 0 * w072187 f ^ (-f.w891010 i).toNat) *
      Polynomial.X
  w598983 f := !decide (f.2.1 = 0)
  inf := w379032
  monic := ⟨𝓜.monic.1.map _, fun f o => by
    cases o with
    | none => exact Polynomial.monic_X
    | some i => exact (𝓜.monic.2 _).map _⟩

theorem w972695 : w217488 := by
  intro γ Φ B _ s A l c W D₀ 𝓜 w379032
  refine ⟨w325435 𝓜 A l c W D₀ w379032, rfl, ?_⟩
  unfold w950545
  dsimp only
  refine ⟨fun f => by simp [w325435], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [w325435, w232937, map_mul, map_pow, map_prod, w690462, w141111, w193859,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (w294026 κ x) (w570866 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, w690462, w141111, w193859] at h
    simp only [w325435, Sum.elim_inl, w183078, w956650, w956242, map_mul, w193859]
    linear_combination (x (.inr (f, true)) * w634623 κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [w325435, Sum.elim_inr, Sum.elim_inl, w183078, w956650, map_mul, w193859]
  · have he := f.w286961 i
    have h := congrArg (w294026 κ x) (w570866 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.w891010 i + f.v874003)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, w690462, w141111, w193859] at h
    simp only [w325435, Sum.elim_inr, w183078, w956650, w700724, w956242, map_mul, map_pow, w141111]
    linear_combination (x (.inr (f, false)) ^ (f.w891010 i + f.v874003).toNat *
      w634623 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.w389600 l c W
    have h := congrArg (w294026 κ x) (w570866 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.w168884 l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, w690462, w141111, w193859] at h
    simp only [w325435, w183078, w956650, w700724, w956242]
    linear_combination (w634623 κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.w353116 f.1)) ^ l) * h
  · simp only [w325435, Option.elim, w183078, w956650, map_mul, w141111]
  · have he := f.w286961 i
    have h := congrArg (w294026 κ x) (w570866 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.w891010 i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, w690462, w141111, w193859] at h
    simp only [w325435, Option.elim, w183078, w956650, w954877, w700724, map_mul, map_pow, w141111]
    linear_combination (x (.inr (f, false)) ^ (-f.w891010 i).toNat * Ξ) * h

end w439130.w966260.w738162
