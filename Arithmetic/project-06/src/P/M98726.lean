module
public import P.M21140
public import P.M26075

@[expose] public section

noncomputable section
namespace w439130.w335420
open w351061 AlgebraicGeometry NumberField Module TopologicalSpace w439130.V.w618655 w439130.v875870 w439130.v875870.w604267 w667230

def w323711 (a j : ℕ) : ℕ := w719260 3 ((j + 2) ^ w719260 2 (10 ^ 11 * (a + 1) ^ 2))

def w995611 (g : ℕ) : ℕ := w719260 6 (10 ^ 12 * (g + 1) ^ 2)

def w662566 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g n : ℕ) (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s) (K A : V.v211053)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.v074912 g →
    K.w943873 (φ • v633096 𝒜.τ) → w854558 g 𝒜.τ φ → (∀ i, 𝒜.w148481 g K i (κ i)) →
    A.w206788 m σ → m ≤ g → (∀ l, w854558 g 𝒜.τ (σ l)) → (∀ i, 𝒜.w148481 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    w536890 (e g n (finrank ℚ F)) (P.v080867 ∘ 𝒜.τ) ∨
    ∀ (b : w877358 F → Fin (q + 1)) (T : Finset (w877358 F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.w912014 P w (b w)) → (∀ w, w959603 (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ w085055 (Y w) (𝒜.U (b w)) (h w) ∧ w085055 (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, w854558 g 𝒜.τ (h w i) ∧ w854558 g 𝒜.τ (j w i)) →
      (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.v080867 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.v080867 (j w i))) - w.1.w370835) ≤
        1 / (n + 1) * (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (a (b w))))) +
          err g n (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def w182471 : Prop := w662566 (fun g n d => w323711 (g + d) n) fun g n d L => L + w323711 (g + d) n

def w432065 : Prop := w662566 (fun g n _ => w323711 g n) fun g n d L =>
  w323711 g n * (d * (1 + Real.log d) ^ w323711 g n + L)

def w405105 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K A : V.v211053) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.w487496 → A.w898903 → (∀ i, w959603 (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (w988597 w053395 : V.w793149) (w369714 w271016 : Fin p → V.w793149),
    K.w722998 w988597 → A.w722998 w053395 → (∀ i, w722998 (Y i) (w369714 i)) →
    (∀ i, w722998 (W i) (w271016 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ Z →
    ∀ (T : Finset (w877358 F)) (j : T → Fin p),
      w988597.v319926 P + (∑ w : T, ((c (j w) : ℝ) * w369714 (j w) F P w - w271016 (j w) F P w - w.1.w370835)) / finrank k F ≤
        ε * w053395.v319926 P + C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

end w439130.w335420
