module
public import P.M70335
public import P.M12552

@[expose] public section

noncomputable section
namespace w439130.w197636
open w351061 NumberField MvPolynomial Module w439130.V.w618655 w439130.V.w121505 w439130.v875870 w439130.w777336

def w616480 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (n N : ℕ) (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ),
    let Ψ : MvPolynomial (Fin (n + 2)) k := aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ
    IntermediateField.adjoin ℚ {θ} = ⊤ → θ ≠ 0 → (w536890 g fun _ : Unit => θ) → v992012 g Φ → 0 < n → n + 2 < N →
      Ψ.IsHomogeneous N → (∀ x : Fin (n + 2) → AlgebraicClosure k, (∀ i, aeval x (pderiv i Ψ) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (n + 2) → F), aeval x Ψ = 0 → x 0 ≠ 0 →
        (w536890 (e g (finrank ℚ F)) fun l : Fin n => x l.succ.castSucc / x 0) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def w907008 : Prop :=
  w616480 (fun g _ => w502590 ((g + 2) ^ 6)) fun g d L => w386415 (w502590 ((g + 2) ^ 6)) d L

def w316230 : Prop := w616480 (fun g => w300917 w502590 ((g + 2) ^ 6)) fun g d L =>
  w502590 ((g + 2) ^ 6) * (L / d) + w502590 ((g + 2) ^ 6 + d)

def w592649 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s) (K D A : V.v211053)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.v074912 g →
    K.w943873 (φ • w667230.v633096 𝒜.τ) → w854558 g 𝒜.τ φ → (∀ i, 𝒜.w148481 g K i (κ i)) →
    D.w417471 → (∀ i, 𝒜.w148481 g D i (h i)) →
    A.w206788 m σ → m ≤ g → (∀ l, w854558 g 𝒜.τ (σ l)) → (∀ i, 𝒜.w148481 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    w536890 (e g j (finrank ℚ F)) (P.v080867 ∘ 𝒜.τ) ∨
    ∀ (c : w877358 F → Fin (q + 1)) (S : Finset (w877358 F)), (∀ w, 𝒜.w912014 P w (c w)) →
      (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (κ (c w))))) +
          (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (h (c w))))) ≤
        (∑ᶠ (w : w877358 F) (_ : w ∉ S), min (-Real.log (w.norm (P.v080867 (h (c w))))) w.w370835) + ∑ w ∈ S, w.w370835 +
          1 / (j + 1) * (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (a (c w))))) +
            err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def w690470 : Prop :=
  w592649 (fun g j d => w544595 (g + d) j) fun g j d L => L + w544595 (g + d) j

def w953876 : Prop := w662566 (fun g j _ => w544595 g j) fun g j d L =>
  w544595 g j * (d * (1 + Real.log d) ^ w544595 g j + L)

def w508842 : Prop := w592649 (fun g j _ => w544595 g j) fun g j d L =>
  w544595 g j * (d * (1 + Real.log d) ^ w544595 g j + L)

end w439130.w197636
