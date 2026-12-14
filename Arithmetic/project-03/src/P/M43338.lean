import P.M67629

noncomputable section
namespace w439130.D
open NumberField Polynomial w357961 w357961.w560388.w846893
open w357961.w080701 (w702044)

def w593161 {F : Type} [Field F] [NumberField F] (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : ℝ :=
  1 + v152075 G + w351061.ht α + w351061.ht β + v088786 lam + Real.log |(discr F : ℝ)|

abbrev w569867 {F : Type} [Field F] [NumberField F] (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (w387038 F)[X] :=
  w452882.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev w200149 {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p))
    (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (w387038 (w702044 p))[X] :=
  (w452882.map (MvPolynomial.map σ)).map (MvPolynomial.map w933866)

def w502946 (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ w593161 G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ w593161 G α β lam ∧
    (w351061.ht t ≤ c1 a N d * w593161 G α β lam ∨
     ∃ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      w977590 a N w452882 ∧ v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * w593161 G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * w593161 G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * w593161 G α β lam ∧
      (∀ m, Real.log (max 1 (house ((w359168.coeff m : 𝓞 F) : F))) ≤ c1 a N d * w593161 G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * w593161 G α β lam ∧
      (∀ i, (w687699 w452882 m0 i).totalDegree ≤ w040448 a N d ∧
        (∀ m, Real.log (max 1 (house (((w687699 w452882 m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * w593161 G α β lam) ∧
        MvPolynomial.eval z (w687699 w452882 m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (w351061.ht t + c1 a N d * w593161 G α β lam)) ∧
      (d : ℝ) * (w351061.ht t - c1 a N d * w593161 G α β lam) ≤ v023688 (Algebra.norm ℤ (z 0)) ∧
      v023688 (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (w351061.ht t + c1 a N d * w593161 G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0)

def w026141 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ v023688 E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def w882393 (w915672 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    w977590 a N w452882 → v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((w359168.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ v023688 E ≤ w915672 a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ E → w040448 a N d < p →
        w290340 a N (w200149 σ w452882) (w933866 (σ α₁)) (w933866 (σ β₁)) (w359168.map (w933866.comp σ))

def w784077 (w383179 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    w977590 a N w452882 → (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (w687699 w452882 m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ v023688 E ≤ v023688 E₃ + w383179 a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ E →
        w977590 a N (w452882.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (v163401 (w200149 σ w452882) (derivative (w200149 σ w452882))) ≠ 0 ∧
        MvPolynomial.eval ![w933866 (σ (z 0)), w933866 (σ (z 2))] (v163401 (w200149 σ w452882) (derivative (w200149 σ w452882))) ≠ 0 ∧
        w933866 (σ (z 0)) ≠ 0 ∧ w933866 (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (w687699 (w452882.map (MvPolynomial.map σ)) (σ m0) q) = 0


def w818123 {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

def w469290 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]), G.Monic →
    MvPolynomial.map φ (w818123 G H) = w818123 (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ))

def w452964 (cr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L → w977590 a N G → H.natDegree ≤ N →
    (∀ i, (H.coeff i).totalDegree ≤ a * N) →
    (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    ∀ m, Real.log (max 1 (house (((w818123 G H).coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + L)

def w277076 {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def w443779 {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * w277076 u - w277076 G * derivative u

def w932530 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * w443779 G u - u * w443779 G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

def w011742 (ci : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    w977590 a N w452882 → v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ v023688 E ≤ ci a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ E → w040448 a N d < p →
        Irreducible (w200149 σ w452882)

def w827923 (cg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    w977590 a N w452882 → v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((w359168.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ v023688 E ≤ cg a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (w702044 p)), ¬ (p : ℤ) ∣ E → w040448 a N d < p →
        ∀ h : w387038 (w702044 p), h ∣ v163401 (w200149 σ w452882) (derivative (w200149 σ w452882)) →
          h ∣ v163401 (w200149 σ w452882) (w900527 (w200149 σ w452882) (w933866 (σ α₁)) (w933866 (σ β₁)) (w359168.map (w933866.comp σ))) →
          h.totalDegree + 2 * N < a * N * (N - 1)

def w310283 (cm : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (w387038 F)[X]) (α β : F) (lam : w387038 F), v999155 a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    w351061.ht t ≤ cm a N d * w593161 G α β lam ∨
    ∃ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (w359168 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      w977590 a N w452882 ∧ v999155 a N (w569867 w452882) (α₁ : F) (β₁ : F) (w359168.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ cm a N d * w593161 G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ cm a N d * w593161 G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ cm a N d * w593161 G α β lam ∧
      (∀ m, Real.log (max 1 (house ((w359168.coeff m : 𝓞 F) : F))) ≤ cm a N d * w593161 G α β lam) ∧
      MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 ∧
      MvPolynomial.eval ![1, t'] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 ∧
      (w569867 w452882).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
      w351061.ht t ≤ w351061.ht t' + cm a N d * w593161 G α β lam ∧
      w351061.ht t' ≤ w351061.ht t + cm a N d * w593161 G α β lam ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def w411758 (w729349 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N → w977590 a N w452882 →
    (∀ i m, Real.log (max 1 (house (((w452882.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
    MvPolynomial.eval ![1, t'] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0 →
    (w569867 w452882).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 → (∀ w : InfinitePlace F, w t' ≤ 2) →
    ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
      (∀ i, (w687699 w452882 m0 i).totalDegree ≤ w040448 a N d ∧
        (∀ m, Real.log (max 1 (house (((w687699 w452882 m0 i).coeff m : 𝓞 F) : F))) ≤
          w729349 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        MvPolynomial.eval z (w687699 w452882 m0 i) = 0) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ w729349 a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
        wt a l * (w351061.ht t' + w729349 a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * (w351061.ht t' - w729349 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤ v023688 (Algebra.norm ℤ (z 0)) ∧
      v023688 (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (w351061.ht t' + w729349 a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0

def w316249 (c1 w915672 w383179 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := (c1 a N d + 1) * (w915672 a N d + w383179 a N d + 1) * (4 * v989661 a N + 4)

def w807776 (c1 w915672 w383179 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
    ((w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
    (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
    lE ≤ (w915672 a N d : ℝ) * (1 + c1 a N d * X) + w383179 a N d * (1 + c1 a N d * X) +
      2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
    0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
    (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
    0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
    lx ≤ (10 * max a d : ℕ) * h / 5 ∧
    (d * v989661 a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) + 1 / w040448 a N d ≤
      (v989661 a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
    lE ≤ w040448 a N d * ((10 * max a d : ℕ) * h)


theorem w646922 {cm w729349 cr cg ci c1 w915672 w383179 : ℕ → ℕ → ℕ → ℕ} (hm : w310283 cm) (hq : w411758 w729349) (hr : w469290)
    (hs : w452964 cr)
    (w860464 : w310283 cm → w411758 w729349 → w502946 c1) (h2 : w026141) (hk : w932530)
    (hg : w026141 → w469290 → w452964 cr → w827923 cg) (hw : w958597)
    (hi : w026141 → w469290 → w452964 cr → w932530 → w958597 → w011742 ci)
    (w977972 : w827923 cg → w011742 ci → w882393 w915672) (h4 : w807776 c1 w915672 w383179)
    (w095809 : w469290 → w452964 cr → w784077 w383179) :
    w448908 (w316249 c1 w915672 w383179) := by
  have h1 := w860464 hm hq
  have h3 := w977972 (hg h2 hr hs) (hi h2 hr hs hk hw)
  have h5 := w095809 hr hs
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst w619423
  obtain ⟨w110546, hX1, hXD, w387345⟩ := h1 a N d F hd G α β lam hD s t hst
  have w529567 : ((w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * w593161 G α β lam < w351061.ht t := w619423
  have w133564 : c1 a N d ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) := by
    unfold w316249
    calc c1 a N d ≤ c1 a N d + 1 := Nat.le_succ _
      _ ≤ (c1 a N d + 1) * ((w915672 a N d + w383179 a N d + 1) * (4 * v989661 a N + 4) * (J₀ + Q + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hcR : (c1 a N d : ℝ) * w593161 G α β lam ≤ ((w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * w593161 G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w133564) (by linarith)
  rcases w387345 with w740289 | ⟨w452882, α₁, β₁, w359168, m0, z, w736285, w166841, w344235, w811571, w690522, w005232, w672386, w712491, hz, hlo, w974735, hm0, w333658,
    w254759, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * w593161 G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ w351061.ht t + c1 a N d * w593161 G α β lam := by linarith
  obtain ⟨E₃, w303042, w380326, w516736⟩ := h3 a N d F hd w452882 α₁ β₁ w359168 _ hΛ w736285 w166841 w254759 w344235 w811571 w690522 w005232
  have w353545 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ w351061.ht t + c1 a N d * w593161 G α β lam := by
    simpa [wt] using hz 0
  have w382720 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ w351061.ht t + c1 a N d * w593161 G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, w076856, w205827, w065503, w655835⟩ := h5 a N d F hd w452882 m0 z E₃ _ _ hΛ hL w303042 w736285 w344235 w672386 w353545 w382720 hm0 w333658 w254759 hxz
    (fun q => (w712491 q).2.2)
  obtain ⟨w281186, w632629, w216735, w894379, w551961, w845335, w258043, w035608, w246520, w592248, w328836⟩ :=
    h4 a N d J₀ Q hD.a1 hD.N2 w110546 (w593161 G α β lam) (w351061.ht t) (v023688 (Algebra.norm ℤ (z 0))) (v023688 E) hX1 w529567 hlo w974735
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * w351061.ht t = J at *
  generalize (w351061.ht t + c1 a N d * w593161 G α β lam) / J = τ at *
  refine ⟨J, w452882, m0, z, τ, E, w632629, ?_, w551961, ?_, ?_, w246520, w592248, w076856, w328836, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) w216735
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (w351061.ht t + c1 a N d * w593161 G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * w845335
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(w712491 i).1, fun m => ?_, (w712491 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((w712491 i).2.1 m) (Nat.cast_nonneg Q)) w894379
  · intro p _ σ w729626 hkp
    obtain ⟨w404911, w791923, w252570, hx', hm', w881007⟩ := w655835 p σ w729626
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => w729626 (dvd_trans h w205827)
    exact ⟨_, _, _, w404911, w516736 p σ hp3 hkp, w791923, w252570, hx', hm', w881007⟩

end w439130.D
