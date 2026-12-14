module
public import P.M99757

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

def w232899 {g : ℕ} (T : w574215 g → ℤ) : Prop :=
  ∀ x : Fin g → ℝ, 0 ≤ ∑ p : w574215 g, (T p : ℝ) * x p.1.1 * x p.1.2

def w051544 {g : ℕ} (T : w574215 g → ℤ) : ℤ :=
  ∑ j : Fin g, T ⟨(j, j), le_refl j⟩

def w879112 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (w935068 g M), w699993 M T → w699993 M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∃ h : ℂ, h ^ 2 = (w072645 γ τ).det ∧
          ∀ c, w667951 M (w078386 γ τ) c = h * ζ c * w667951 M τ (σ c)

def w720074 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (w935068 g M), w699993 M T → w699993 M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
        ∃ h : ℂ, h ^ 2 = (w072645 γ τ).det ∧
          (∀ c, w667951 M (w078386 γ τ) c = h * ζ c * w667951 M τ (σ c)) ∧
          ∀ f : Frame g M, w593078 M (w078386 γ τ) f =
            h ^ w277345 g * (∏ s, ζ (f s)) * w593078 M τ (fun s => σ (f s))

def w496895 : Prop :=
  w879112 → w091291 → w889558 → w826121 →
    w047314 → w720074

def w998009 : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ((w078386 γ τ).map Complex.im).det =
        (τ.map Complex.im).det / ‖(w072645 γ τ).det‖ ^ 2

def w112939 : Prop :=
  ∀ g : ℕ, ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X → ∃ s : Finset (w574215 g → ℤ),
    (∀ T, w232899 T → (w051544 T : ℝ) ≤ X → T ∈ s) ∧
      (s.card : ℝ) ≤ (C * X + 1) ^ (g * (g + 1) / 2)

def w377906 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (w935068 g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (w574215 g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → w232899 T ∧ ρ * k ≤ w051544 T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
          HasSum (fun T : w574215 g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : w574215 g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (eval (fun c => ζ c * w667951 M τ (σ c)) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → eval (w667951 M τ) G = 0

def w446463 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (w098135 g M) k →
    (∀ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (w574215 g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → w232899 T ∧ ρ * k ≤ w051544 T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
          HasSum (fun T : w574215 g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : w574215 g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (aeval (Sum.elim (fun c => ζ c * w667951 M τ (σ c))
              (fun f => (∏ s, ζ (f s)) * w593078 M τ (fun s => σ (f s)))) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → aeval (w167748 M τ) G = 0

def w846204 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (w935068 g M) ℂ),
    (∀ G ∈ s, G.IsHomogeneous k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // w137641 τ} =>
      eval (w667951 M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def w634115 : Prop :=
  w790342 → w301118 → w697323 → w623742 →
    w198501 → w826121 → w879112

def w001683 : Prop :=
  w720074 → w826121 → w998009 → w614485 →
    w293708 → w676422 → w189456 → w414686 → w889558 →
      w446463

def w525036 : Prop := w446463 → w377906

def w137296 : Prop :=
  w533910 → w112939 → w446463 → w638157

def w840828 : Prop :=
  w533910 → w112939 → w377906 → w846204

def w027968 : Prop := w846204 → w597083

theorem w728780 (hF : w533910) (hC : w112939)
    (hV : w446463) (hN : w525036) (hB : w840828)
    (h : w027968) : w597083 :=
  h (hB hF hC (hN hV))

theorem w494335 (hF : w533910) (hC : w112939)
    (hV : w446463) (h : w137296) : w638157 :=
  h hF hC hV

def w923273 {g M : ℕ} (σ : w935068 g M ≃ w935068 g M)
    (ζ : w935068 g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    w935068 g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => ζ c * w667951 M τ (σ c))
    (fun f => (∏ s, ζ (f s)) * w593078 M τ (fun s => σ (f s)))

def w751571 (g L : ℕ) (t : ℝ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∃ a : (w574215 g → ℤ) → ℂ, (∀ T, a T ≠ 0 → w232899 T ∧ t ≤ w051544 T) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      HasSum (fun T : w574215 g → ℤ => a T *
          exp (2 * Real.pi * I * (∑ p : w574215 g, (T p : ℂ) * τ p.1.1 p.1.2) / L)) (F τ)

def w596034 {g : ℕ} (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ‖F τ‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)

def w805679 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      ∃ (σ' : w935068 g M ≃ w935068 g M) (ζ' : w935068 g M → ℂ),
        (∀ c, ζ' c ^ (8 * M ^ 2) = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
          ∃ h : ℂ, h ^ 2 = (w072645 γ τ).det ∧
            ∀ (k : ℕ) (G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ),
              G.IsWeightedHomogeneous (w098135 g M) k →
              aeval (w923273 σ ζ (w078386 γ τ)) G =
                h ^ k * aeval (w923273 σ' ζ' τ) G

def w701302 : Prop :=
  ∀ (g M : ℕ) (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ)
    (G : MvPolynomial (w935068 g M ⊕ Frame g M) ℂ),
    ContinuousOn (fun τ => aeval (w923273 σ ζ τ) G) {τ | w137641 τ}

def w259800 : Prop :=
  ∀ (g : ℕ) (c a : ℝ) (ι : Type) [Finite ι] [Nonempty ι]
    (F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ), 0 < c → 0 ≤ a →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, w700251 c (w078386 γ τ)) →
    (∀ i, ContinuousOn (F i) {τ | w137641 τ}) →
    (∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ i, ∃ j, ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ‖F i (w078386 γ τ)‖ * ((w078386 γ τ).map Complex.im).det ^ a =
        ‖F j τ‖ * (τ.map Complex.im).det ^ a) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
      w700251 c τ → R ≤ ∑ j, (τ j j).im → ‖F i τ‖ * (τ.map Complex.im).det ^ a ≤ ε) →
    ∃ i, ∃ τ₀ : Matrix (Fin g) (Fin g) ℂ, w137641 τ₀ ∧ w700251 c τ₀ ∧
      ∀ j (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
        ‖F j τ‖ * (τ.map Complex.im).det ^ a ≤ ‖F i τ₀‖ * (τ₀.map Complex.im).det ^ a

def w134155 : Prop :=
  ∀ (g L : ℕ) (c : ℝ), 0 < L → 0 < c → ∃ ρ₀ : ℝ, ∀ (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ₀ : Matrix (Fin g) (Fin g) ℂ), 1 ≤ k → w751571 g L (ρ₀ * k) F → w137641 τ₀ →
    w700251 c τ₀ →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → w596034 k F τ ≤ w596034 k F τ₀) →
    F τ₀ = 0

def w478860 (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (w935068 g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : w935068 g M ≃ w935068 g M) (ζ : w935068 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      w751571 g L (ρ * k) (fun τ => eval (fun c => ζ c * w667951 M τ (σ c)) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → eval (w667951 M τ) G = 0

def w252147 : Prop :=
  ∀ g M L : ℕ, 2 ∣ M → 0 < M → 0 < L → ∀ ρ' : ℝ, w478860 g M L ρ' →
    ∃ ρ : ℝ, ∀ c : ℝ, 0 < c → ∀ (k : ℕ) (G : MvPolynomial (w935068 (g + 1) M ⊕
      Frame (g + 1) M) ℂ), 1 ≤ k → G.IsWeightedHomogeneous (w098135 (g + 1) M) k →
      (∀ (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M)
        (ζ : w935068 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        w751571 (g + 1) L (ρ * k) (fun τ => aeval (w923273 σ ζ τ) G)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (σ : w935068 (g + 1) M ≃ w935068 (g + 1) M)
        (ζ : w935068 (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, w137641 τ → w700251 c τ →
          R ≤ ∑ j, (τ j j).im → w596034 k (fun τ => aeval (w923273 σ ζ τ) G) τ ≤ ε

def w269237 : Prop :=
  w805679 → w701302 → w826121 → w998009 → w676422 →
    w259800 → w134155 → w252147 → w446463

def w888393 : Prop := w720074 → w805679

def w388140 : Prop := w895087 → w994056 → w701302

def w703923 : Prop :=
  w414686 → w889558 → w189456 → w252147

theorem w614072 (w513829 : w720074) (hG : w895087)
    (hP : w994056) (hA : w826121) (hI : w998009)
    (hR : w676422)
    (hM : w259800) (hL : w134155) (hS : w414686)
    (hD : w889558) (w113497 : w189456) (w171548 : w888393)
    (w807069 : w388140) (hC : w703923) (h : w269237) :
    w446463 :=
  h (w171548 w513829) (w807069 hG hP) hA hI hR hM hL (hC hS hD w113497)

end w439130.w611278
