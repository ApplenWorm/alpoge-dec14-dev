import P.M95354

noncomputable section
namespace w439130.w197636
open NumberField Module TopologicalSpace w439130.V.w618655 w439130.v875870 w667230

section
variable {k : Type} [Field k] [NumberField k] {V : w667230 k}

structure v999155 (K D A : V.v211053) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.v420879 q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.v074912 g
  form : K.w943873 (φ • v633096 atlas.τ) ∧ w854558 g atlas.τ φ
  equations : ∀ i, atlas.w148481 g K i (κ i) ∧ atlas.w148481 g D i (h i) ∧ atlas.w148481 g A i (a i)
  sections : A.w206788 m σ ∧ m ≤ g ∧ ∀ l, w854558 g atlas.τ (σ l)

variable {K D A : V.v211053} {g : ℕ}

def v999155.w504989 (Δ : v999155 K D A g) (e : ℕ) : Set V.X :=
  K.v843634 ∪ D.v843634 ∪ A.v843634 ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ w784698 x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ v992012 e H ∧ ¬ w784698 x (MvPolynomial.aeval Δ.atlas.τ H)})

def v999155.w556194 (Δ : v999155 K D A g) (e : ℕ) (ε : ℝ) (w988597 w627752 w053395 : V.w793149) (N : ℕ+) : Prop :=
  w438402 Δ.atlas K Δ.κ w988597 (v038148 e) N ∧ w438402 Δ.atlas D Δ.h w627752 (v038148 e) N ∧
    w438402 Δ.atlas A Δ.a w053395 (v038148 e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ Δ.w504989 e →
      -Real.log (N : ℕ) ≤ w053395.v319926 P / finrank ℚ k)

def w714041 (w988597 w627752 w053395 : V.w793149) (S : Finset (w877358 k)) (ε : ℝ) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.v294081 F) (err : ℝ) : Prop :=
  w988597.v319926 P / finrank ℚ k + w627752.v319926 P / finrank ℚ k ≤
    w627752.w371612 P S / finrank ℚ k + ε * (w053395.v319926 P / finrank ℚ k) + err

def w225197 (S : Finset (w877358 k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.w370835)
end

def w766765 (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def w404103 (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K D A : V.v211053),
    K.w487496 → D.w417471 → A.w898903 → (∃ g, Nonempty (v999155 K D A g)) ∧ ∀ (g : ℕ) (Δ : v999155 K D A g),
  (∀ e, IsClosed (Δ.w504989 e) ∧ Δ.w504989 e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ w988597 w627752 w053395 : V.w793149,
    (K.w722998 w988597 → D.w722998 w627752 → A.w722998 w053395 → ∃ N, Δ.w556194 (G g) ε w988597 w627752 w053395 N) ∧
  ∀ N, Δ.w556194 (G g) ε w988597 w627752 w053395 N →
    ∀ (S : Finset (w877358 k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (B : ℕ),
      P.pt ∉ Δ.w504989 (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        w714041 w988597 w627752 w053395 S ε P (w766765 F + (B + w225197 S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → w714041 w988597 w627752 w053395 S ε P
        (2 ^ B * (B + w225197 S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + w766765 F)))

def w970003 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K D A : V.v211053),
    K.w487496 → D.w417471 → A.w898903 → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.v843634 ∪ D.v843634 ∪ A.v843634 ⊆ Z ∧
    ∀ (S : Finset (w877358 k)) (w988597 w627752 w053395 : V.w793149),
      K.w722998 w988597 → D.w722998 w627752 → A.w722998 w053395 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.v294081 F, P.pt ∉ Z →
      w714041 w988597 w627752 w053395 S ε P (w766765 F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.v843634 ∪ D.v843634 ∪ A.v843634 ⊆ Z ∧
    ∀ (S : Finset (w877358 k)) (w988597 w627752 w053395 : V.w793149),
      K.w722998 w988597 → D.w722998 w627752 → A.w722998 w053395 → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ Z →
      w714041 w988597 w627752 w053395 S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + w766765 F))

end w439130.w197636
