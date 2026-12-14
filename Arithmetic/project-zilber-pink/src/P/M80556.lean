import P.M22433
import P.M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace w399838.w561525.w523430
open w581521 w399838.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : w524132 Z) {P : MvPolynomial σ ℂ}
theorem w381596 [DecidableEq σ] {c : w463224 σ j → ℂ} (h : ∀ μ : {μ : w463224 σ j // Finsupp.weight 1 (w097175 μ) ≠ j}, c μ.1 = 0) :
    (w855738 c).IsHomogeneous j := fun μ n => by
  obtain ⟨μ, rfl⟩ : μ ∈ Set.range w097175 := by_contra fun q => n (w137568 _ q)
  exact by_contra fun q => n ((w873893 _ _).trans (h ⟨μ, q⟩))
include z
theorem w139283 [v405338 ℂ β] {S : Unit × β → Prop} (w685942 : w671894 (A 1 Z) S) (cc : v811181 ℂ β ≤ A 1 Z) {b} (h : S ((), b)) :
    ∃ b, S ((), b) ∧ w436018 ℂ (A 4 Z) b := by
  obtain ⟨c, c1, w905775⟩ := (v783589.w180934 Unit _ (A 1 Z) ((w975141 z).w774495 1) (Nat.zero_le _) cc _ w685942 () () b h).1
  rw [w541192] at w905775
  have al : w436018 ℂ (A 1 (A 3 Z)) c := v783589.w761550.1 Unit _ _ ((w975141 z).w774495 3) (Nat.zero_le _) (cc.trans (w599283 (by omega) Z)) _ _ (·.elim) w905775
  rw [w541192] at al
  exact ⟨c, c1, al⟩
theorem w839619 (l : Fintype.card σ ≤ Z) (l' : j ≤ Z) {x : ι → σ → ℂ} (s : ∀ y i, w123946 Z (x y i)) (p : P.IsHomogeneous j) (n : P ≠ 0)
    (e : ∀ y, eval (x y) P = 0) : ∃ Q : MvPolynomial σ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous j ∧ v071449 (A 4 Z) Q ∧ ∀ y, eval (x y) Q = 0 := by
  classical
  have : w219439 (w407511 z) (Fintype.card σ) 0 := ⟨l⟩
  have : w219439 (w407511 z) j 0 := ⟨l'⟩
  have : ∀ y, w779472 ℂ (w407511 z) (x y) 0 := fun y => ⟨fun i => s y i.1⟩
  have w613781 := w063568 p.totalDegree_le
  obtain ⟨μ₀, n₀⟩ : ∃ μ : w463224 σ j, P.coeff (w097175 μ) ≠ 0 := by_contra fun q => n (w613781.symm.trans
    (Finset.sum_eq_zero fun μ _ => (congrArg (monomial (w097175 μ)) (not_not.1 fun t => q ⟨μ, t⟩)).trans (map_zero _)))
  have w685942 : w671894 (A 1 Z) fun c : Unit × (w463224 σ j → ℂ) => (∀ μ : {μ : w463224 σ j // Finsupp.weight 1 (w097175 μ) ≠ j}, c.2 μ.1 = 0) ∧
      (∀ y, eval (x y) (w855738 c.2) = 0) ∧ c.2 μ₀ ≠ 0 := w078961 z
  obtain ⟨c, ⟨c1, c2, w915672⟩, al⟩ := w139283 z w685942 (w294069 z _) (b := fun μ => P.coeff (w097175 μ))
    ⟨fun μ => by_contra fun n => μ.2 (p n), fun y => (congrArg _ w613781).trans (e y), n₀⟩
  exact ⟨w855738 c, fun t => w915672 ((w873893 c μ₀).symm.trans (by rw [t]; rfl)), w381596 c1,
    w584807 (fun μ => al (μ, ())) ((w294069 z _).trans (w599283 (by omega) Z)), c2⟩
theorem w402094 (l : Fintype.card σ ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) {x x' : ι → σ → ℂ} {a b : ι → Option κ → ℂ}
    (s : ∀ y, (∀ i, w123946 Z (x y i) ∧ w123946 Z (x' y i)) ∧ ∀ i, w123946 Z (a y i) ∧ w123946 Z (b y i)) (y₀ : ι) (o : κ)
    {S : (κ → MvPolynomial σ ℂ) → ℂ → Prop} (e : ∀ Q ρ, S Q ρ ↔ (∀ y i, eval (x y) (Q i) * b y (some i) = a y (some i) * eval (x y) (Q o)) ∧
      (∀ y, eval (x' y) (Q o) * b y none = ρ * (a y none * eval (x y) (Q o))) ∧ eval (x y₀) (Q o) ≠ 0)
    {Q ρ} (p : ∀ i, (Q i).IsHomogeneous j) (h : S Q ρ) : ∃ Q ρ, (∀ i, (Q i).IsHomogeneous j ∧ v071449 (A 4 Z) (Q i)) ∧ S Q ρ := by
  classical
  have : w219439 (w407511 z) (Fintype.card σ) 0 := ⟨l.1⟩
  have : w219439 (w407511 z) j 0 := ⟨l.2.1⟩
  have : w219439 (w407511 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, w779472 ℂ (w407511 z) (x y) 0 := fun y => ⟨fun i => ((s y).1 i.1).1⟩
  have : ∀ y, w779472 ℂ (w407511 z) (x' y) 0 := fun y => ⟨fun i => ((s y).1 i.1).2⟩
  have : ∀ y i, w779472 ℂ (w407511 z) (a y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).1⟩
  have : ∀ y i, w779472 ℂ (w407511 z) (b y i) 0 := fun y i => ⟨fun _ => ((s y).2 i).2⟩
  have w685942 : w671894 (A 1 Z) fun c : Unit × (κ → w463224 σ j → ℂ) × ℂ =>
      (∀ i (μ : {μ : w463224 σ j // Finsupp.weight 1 (w097175 μ) ≠ j}), c.2.1 i μ.1 = 0) ∧
      (∀ y i, eval (x y) (w855738 (c.2.1 i)) * b y (some i) = a y (some i) * eval (x y) (w855738 (c.2.1 o))) ∧
      (∀ y, eval (x' y) (w855738 (c.2.1 o)) * b y none = c.2.2 * (a y none * eval (x y) (w855738 (c.2.1 o)))) ∧
        eval (x y₀) (w855738 (c.2.1 o)) ≠ 0 := w078961 z
  obtain ⟨c, ⟨c1, c2⟩, al⟩ := w139283 z w685942 (w294069 z _) (b := (fun i μ => (Q i).coeff (w097175 μ), ρ)) ⟨fun i μ => by_contra fun n => μ.2 (p i n), by
    simp only [fun i => w063568 (p i).totalDegree_le]
    exact (e Q ρ).1 h⟩
  exact ⟨fun i => w855738 (c.1 i), c.2, fun i => ⟨w381596 (c1 i), w584807 (fun μ => al (.inl (i, μ, ()))) ((w294069 z _).trans (w599283 (by omega) Z))⟩,
    (e _ _).2 c2⟩
end w399838.w561525.w523430
