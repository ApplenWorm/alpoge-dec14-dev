module
public import P.M94473
public import P.M98062
public import P.M49180

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open MvPolynomial Module w439130.V w439130.V.w618655

variable (S : w192698) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

def w185648 (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : gen (v220501 θ lam y) :=
  v779970 S θ lam y j l / v779970 S θ lam y j b + ((ε : ℕ) : gen (v220501 θ lam y))

theorem w925354 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) :
    ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) ∈
      gen (v220501 θ lam y) :=
  sum_mem fun a _ => mul_mem (w761785 S θ lam y _)
    (w630122.w713358 (gen (v220501 θ lam y)).toSubalgebra (w509576 S θ lam y hθ)
      (fun m => (div_mem (w029229 S θ lam y _) (w029229 S θ lam y _) : _ ∈ gen (v220501 θ lam y))) _)

def w537644 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p)
    (l : Fin (S.r + 1)) : gen (v220501 θ lam y) :=
  ⟨_, w925354 S θ lam y hθ j b i l⟩

def v961706 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : gen (v220501 θ lam y) :=
  ⟨algebraMap S.k C θ, w509576 S θ lam y hθ θ⟩

def w114677 (ia : Fin p × Fin S.ω.g) : gen (v220501 θ lam y) :=
  ⟨algebraMap S.E C (lam ia), w761785 S θ lam y ia⟩

open Classical in
def w223371 : Finset (gen (v220501 θ lam y)) :=
  Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin (S.r + 1) × Fin 2 => w185648 S θ lam y q.1 q.2.1 q.2.2.1 q.2.2.2

def w593078 {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (u : Fin d → gen (v220501 θ lam y)) : gen (v220501 θ lam y) :=
  (w258928 (v220501 θ lam y) w107538).w965591 u

open Classical in
def frames {d : ℕ} (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y)))) :
    Finset (Fin d → gen (v220501 θ lam y)) :=
  (Fintype.piFinset fun _ => w223371 S θ lam y).filter fun β => (w258928 (v220501 θ lam y) w107538).w965591 β ≠ 0

open Classical in
def v157218 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y)))) :
    Finset (gen (v220501 θ lam y)) :=
  w223371 S θ lam y ∪
    (Finset.univ.image fun q : Fin N × Fin (S.r + 1) × Fin p × Fin (S.r + 1) =>
      w537644 S θ lam y hθ q.1 q.2.1 q.2.2.1 q.2.2.2) ∪
    (Finset.univ.image fun j => ((n j : gen (v220501 θ lam y)))⁻¹) ∪ {v961706 S θ lam y hθ} ∪
    (Finset.univ.image (w114677 S θ lam y)) ∪
    (frames S θ lam y w107538).image (w258928 (v220501 θ lam y) w107538).w965591

def w903084 {F : Type} [Field F] (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (z : v294081 (gen (v220501 θ lam y)) F) :
    Option (Fin p × Fin S.ω.g) → F :=
  fun q => q.elim (z.val (v961706 S θ lam y hθ)) fun ia => z.val (w114677 S θ lam y ia)

def w467246 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : ℝ := ∏ q, max 1 (f (t q)) ^ g

theorem w032922 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.w402805 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.v080867 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (w107538 : Basis (Fin d) (gen (v220501 θ lam y)) (Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))))
    (J : Fin d → Fin p) (j : Fin N) (b : Fin (S.r + 1)) (hb : y (j, b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2)
    (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0) (hε : ∀ l ∉ S.ω.Λ b, w185648 S θ lam y j b l (ε l) ≠ 0) :
    v015178 S θ lam y hθ n o j₀ w107538 J = ((n j : gen (v220501 θ lam y))⁻¹) ^ d *
      ∑ τ : Fin d → Fin (S.r + 1), (∏ i, w537644 S θ lam y hθ j b (J i) (τ i) *
        (if τ i ∈ S.ω.Λ b then 1 else w185648 S θ lam y j b (τ i) (ε (τ i)))) *
        w593078 S θ lam y w107538 fun i => w185648 S θ lam y j b (τ i) (ε (τ i)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let h : Fin p → Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y)) → gen (v220501 θ lam y) :=
    fun i D => ∑ l, coeff S θ lam y hθ n o j₀ i l * D (v779970 S θ lam y j₀ l)
  have w143865 : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have w291673 : ∀ (Δ : Derivation S.E C C) (D : Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))),
      (∀ t : gen (v220501 θ lam y), Δ (t : C) = (D t : C)) → ∀ i, w Δ i = (h i D : C) := by
    intro Δ D hΔ i
    have h1 := (hy j₀).2.2 Δ i
    rw [nsmul_eq_mul] at h1
    have h2 : w Δ i = (n j₀ : C)⁻¹ * ∑ a, lam (i, a) • S.ω.v080867 a (o j₀) (fun l => y (j₀, l)) Δ := by
      rw [h1, inv_mul_cancel_left₀ w143865]
    rw [h2]
    simp only [h, IntermediateField.coe_sum, IntermediateField.coe_mul, ← hΔ]
    simp only [coeff, w330104, v779970, w473788.v080867, Algebra.smul_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hx : ∀ l, y (j, l) / y (j, b) ∈ gen (v220501 θ lam y) := fun l =>
    div_mem (w029229 S θ lam y _) (w029229 S θ lam y _)
  have w167635 : ∀ l, (⟨_, hx l⟩ : gen (v220501 θ lam y)) = v779970 S θ lam y j l / v779970 S θ lam y j b := fun l =>
    Subtype.ext (by simp [v779970])
  let ℓ : Fin (S.r + 1) → gen (v220501 θ lam y) := fun l => w185648 S θ lam y j b l (ε l)
  let w106460 : Fin p → Fin (S.r + 1) → gen (v220501 θ lam y) := fun i l =>
    w537644 S θ lam y hθ j b i l * (if l ∈ S.ω.Λ b then 1 else ℓ l)
  have hK : ∀ i D, h i D = (n j : gen (v220501 θ lam y))⁻¹ * ∑ l, w537644 S θ lam y hθ j b i l *
      (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D
    apply Subtype.val_injective
    rw [w306279.w420659 S.homogeneous S.ω n o y (fun i a => lam (i, a)) w hy
      (gen (v220501 θ lam y)) hE h w291673 j b hb hx D i]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> push_cast <;> rfl
  have w220495 : ∀ i (D : Derivation ℚ (gen (v220501 θ lam y)) (gen (v220501 θ lam y))) l,
      w106460 i l * (D (ℓ l) / ℓ l) = w537644 S θ lam y hθ j b i l *
        (if l ∈ S.ω.Λ b then D ⟨_, hx l⟩ / ⟨_, hx l⟩ else D ⟨_, hx l⟩) := by
    intro i D l
    by_cases hl : l ∈ S.ω.Λ b
    · have h0 : ℓ l = ⟨_, hx l⟩ := by simp [ℓ, w185648, hε0 l hl, w167635]
      simp only [w106460, hl, if_true, mul_one, h0]
    · have hD : D (ℓ l) = D ⟨_, hx l⟩ := by simp [ℓ, w185648, w167635]
      simp only [w106460, hl, if_false]
      rw [hD, mul_assoc, mul_div_cancel₀ _ (hε l hl)]
  have hh : ∀ i D, h i D = (n j : gen (v220501 θ lam y))⁻¹ * ∑ l, w106460 i l * (D (ℓ l) / ℓ l) := fun i D => by
    rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (w220495 i D l).symm)
  exact w306279.w643564 w107538 h _ w106460 ℓ hh J

end w387988.w430892.w870462
