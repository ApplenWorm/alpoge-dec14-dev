import P.M83610
noncomputable section
namespace w439130.w618655.w054604
open w439130.w618655 MvPolynomial
open scoped Classical

def w056139 {α : Type} (h : Finite α) : Finset α := @Finset.univ _ (@Fintype.ofFinite _ h)

variable (w384032 : V.w618655.w450958) (D : w081967) {Γ : w289150}
include w384032 D

theorem w394576 {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : w733139 fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : w431947 Γ K φ) : w537421 Γ fun π x => ∑ k ∈ s π, φ π x k :=
  (w053247 w384032 D (fun π => ∑ k ∈ s π, X k) (w719496 (g := fun π => 1 + (s π).card) ((w733139.const 1).add hs)
    fun π => w289649 w384032 _ _ fun k _ => w034423 w384032 k) h).congr fun _ _ => by simp

theorem w231695 {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : w733139 fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : w431947 Γ K φ) : w537421 Γ fun π x => ∏ k ∈ s π, φ π x k :=
  (w053247 w384032 D (fun π => ∏ k ∈ s π, X k) (w719496 (g := fun π => (s π).card * 1) (hs.mul (.const 1))
    fun π => w550599 w384032 _ _ fun k _ => w034423 w384032 k) h).congr fun _ _ => by simp

theorem w574809 {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : w733139 fun π => (s π).card)
    (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      w537421 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : w537421 Γ fun π x => ∑ j ∈ s π, φ π x j :=
  (w394576 w384032 D (K := fun π => s π) (fun _ => Finset.univ) (hs.v558824 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (w431947.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.sum_coe_sort (s π) (φ π x)).symm

theorem w772285 {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : w733139 fun π => (s π).card)
    (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      w537421 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : w537421 Γ fun π x => ∏ j ∈ s π, φ π x j :=
  (w231695 w384032 D (K := fun π => s π) (fun _ => Finset.univ) (hs.v558824 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (w431947.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.prod_coe_sort (s π) (φ π x)).symm

theorem w744211 {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} (hn : w733139 n)
    (h : w431947 Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) : w537421 Γ fun π x => (M π x).det :=
  (w053247 w384032 D (fun π => (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ)).det)
    (w719496 (g := fun π => n π * (1 + n π)) (hn.mul ((w733139.const 1).add hn)) fun π => by
      simpa using w737948 w384032 (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ))
        fun i j => by simpa using w034423 w384032 (i, j)) h).congr fun π x => by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp

theorem w075440 {K : Γ.P → Type} (hK : w133511 K) {φ : ∀ π, Γ.X π → K π → ℂ} (h : w431947 Γ K φ) :
    w537421 Γ fun π x => ∑ k ∈ w056139 (hK.1 π), φ π x k :=
  w394576 w384032 D _ (hK.2.v558824 fun π => by
    letI := hK.1 π
    letI : Fintype (K π) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact le_of_eq Finset.card_univ) h

theorem w833324 {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} (hI : w133511 I) (w513829 : w133511 J)
    (ha : w431947 Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) :
    v282432 Γ fun π x => LinearIndependent ℂ (a π x) := by
  refine (D.w416830 (W := I)
    (R := fun π x g => (∀ j, ∑ i ∈ w056139 (hI.1 π), g i * a π x i j = 0) → ∀ i, g i = 0)
    fun Γ' ρ c hc => D.imp (D.w342952 (w513829.comp ρ.w050328) fun Γ'' ρ' j =>
      w465096 D (w075440 w384032 D (hI.comp (ρ'.trans ρ).w050328) (w431947.intro fun w583609 w103635 i =>
        w342590 w384032 D (hc.v601682 (w103635.trans ρ') i) (ha.v601682 ((w103635.trans ρ').trans ρ) fun π => (i π, j (w103635.par π)))))
        (w231796 w384032 D))
      (D.w342952 (hI.comp ρ.w050328) fun Γ'' ρ' i => w465096 D (hc.v601682 ρ' i) (w231796 w384032 D))).congr fun π x => ?_
  letI := hI.1 π
  letI : Fintype (I π) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun g => imp_congr ?_ Iff.rfl
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rfl

end w439130.w618655.w054604
