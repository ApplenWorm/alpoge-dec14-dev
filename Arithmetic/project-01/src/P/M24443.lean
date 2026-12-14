import P.M90764

noncomputable section

open MvPolynomial NumberField IsDedekindDomain IsLocalRing w341306

namespace w675311

section Defs
variable {s N n a : ℕ} {A L : Type} [CommRing A] [Field L]

def Flat (I : Ideal (v288669 N A)) : Prop := ∀ (u : A) f, u ≠ 0 → C u * f ∈ I → f ∈ I

def w474107 [IsLocalRing A] (I : Ideal (v288669 N A)) : Prop := ∀ l : Fin N → A, (∃ i, IsUnit (l i)) →
  ∃ Q P : Ideal (v288669 N A), Q.IsPrime ∧ P.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ (∀ u, C u ∈ Q → u = 0) ∧
    (maximalIdeal A).map C ≤ P ∧ ∑ i, C (l i) * X i ∉ P ∧ ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal A).map C

def w371575 (e e' : ℕ) (I I' : Ideal (v288669 N A)) (γ γ' : w915440 N n a A) (ι : A →+* L) (g : Matrix (Fin N) (Fin N) L)
    (c₀ : L) : Prop := ∀ (k : Type) [Field k] (φ : L →+* k) (x) (w : Fin (n + 1) → Fin N → k), w662836 I (φ.comp ι) x →
  w012146 I (φ.comp ι) x w → w662836 I' (φ.comp ι) ((g.map φ).mulVec x) ∧
    w012146 I' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) ∧ ∀ c, Val e γ (φ.comp ι) x w c →
      Val e' γ' (φ.comp ι) ((g.map φ).mulVec x) (fun i => (g.map φ).mulVec (w i)) (φ c₀ * c)

def v785893 (O : ValuationSubring L) (F : w572068 s N L) : Prop := (∀ α, F.coeff α ∈ O) ∧ ∃ α, O.valuation (F.coeff α) = 1

def w279385 (n d a b : ℕ) (O : ValuationSubring L) (F : w572068 s N L) : Prop :=
  v785893 O F ∧ w887255 n d a b ((w001567 d F).comap (map O.subtype))

def w805518 (n d a b : ℕ) (O : ValuationSubring L) (F : w572068 s N L) : Prop := v785893 O F ∧ ∃ I : Ideal (v288669 N O),
  v609327 (I.map (map O.subtype)) = w001567 d F ∧ w474107 I ∧ ∃ e γ, w487496 n a b e I γ

def v970510 (F : w572068 s N L) : Prop := ∀ (K : Type) [Field K] [Algebra L K] (O : ValuationSubring K)
  [PerfectField (ResidueField O)] (g : GL (Fin N) K), Over L O →
    w547636 g.val (map (algebraMap L K) F) = map (algebraMap L K) F → ∀ i j, g.val i j ∈ O

end Defs

def w968928 : Prop := ∀ (N n a e : ℕ) (A k : Type) [CommRing A] [Field k] (γ : w915440 N n a A) (φ : A →+* k) (x : Fin N → k)
  (w : Fin (n + 1) → Fin N → k), (∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) c,
    Val e γ φ x (fun i => ∑ j, M i j • w j) c ↔ Val e γ φ x w (c * M.det ^ a)) ∧
  (x ≠ 0 → LinearIndependent k w → ∀ c c', Val e γ φ x w c → Val e γ φ x w c' → c = c') ∧
  ∀ b I, w487496 n a b e I γ → (∀ c t, Val e γ φ x w c → Val e γ φ (t • x) (fun i => t • w i) (t ^ b * c)) ∧
    (w662836 I φ x → w012146 I φ x w → ∃ c, c ≠ 0 ∧ Val e γ φ x w c)

def w365129 : Prop := ∀ (N n d a b : ℕ) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] (I : Ideal (v288669 N A)),
  w887255 n d a b I → Flat I → w474107 I

def w933728 : Prop := ∀ (N c : ℕ) (A J : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Fintype J]
  (G : J → v288669 N A), w802996 c G → w678714 (gen G) → w474107 (gen G)

def w723644 : Prop := ∀ (N : ℕ) (k E : Type) [Field k] [Field E] [Algebra k E] (x w : Fin N → E),
  IntermediateField.adjoin k (Set.range x) = ⊤ → (∀ f : v288669 N k, aeval x f = 0 → ∑ i, aeval x (pderiv i f) * w i = 0) →
    ∃ D : Derivation k E E, ∀ i, D (x i) = w i

def v899157 : Prop := ∀ (N n : ℕ) (k E : Type) [Field k] [PerfectField k] [Field E] [Algebra k E] (P : Ideal (v288669 N k))
  (x : Fin N → E) (D : Fin (n + 1) → Derivation k E E), P.IsPrime → (∀ (K : Type) [Field K] (φ : k →+* K) y,
    w662836 P φ y → ∃ w : Fin (n + 1) → Fin N → K, w012146 P φ y w) → (∀ f ∈ P, aeval x f = 0) →
  LinearIndependent E (fun i j => D i (x j)) → ∀ f, aeval x f = 0 → f ∈ P

def w728196 : Prop := ∀ (N n d a b : ℕ) (L ι : Type) [Field L] [Fintype ι] (I : Ideal (v288669 N L)) (u v : ι → v288669 N L)
  (r : ℕ), w887255 n d a b I → (∀ i, (u i).IsHomogeneous r ∧ (v i).IsHomogeneous r) →
  (∀ i j, u i * v j - u j * v i ∈ I) →
  (∀ (k : Type) [Field k] (φ : L →+* k) x, w662836 I φ x → ∃ i, eval₂ φ x (v i) ≠ 0) → ∃ c : L, ∀ i, u i - C c * v i ∈ I

def w346737 : Prop := ∀ (N n d a b e e' : ℕ) (A L : Type) [CommRing A] [Field L] (ι : A →+* L) (I I' : Ideal (v288669 N A))
  (γ γ' : w915440 N n a A) (g : GL (Fin N) L), w487496 n a b e I γ → w487496 n a b e' I' γ' →
  w887255 n d a b (v609327 (I.map (map ι))) → v609327 (I.map (map ι)) = move g (v609327 (I'.map (map ι))) →
    ∃ c₀, w371575 e e' I I' γ γ' ι g.val c₀

def w257517 : Prop := ∀ (N n a b e : ℕ) (A F : Type) [CommRing A] [Field F] (O : ValuationSubring F) (f : A →+* O)
  (I : Ideal (v288669 N A)) (γ : w915440 N n a A) (x : Fin N → O), w487496 n a b e I γ → (∃ i, IsUnit (x i)) →
  (∀ g ∈ I, eval₂ f x g = 0) → ∃ (w : Fin (n + 1) → Fin N → O) (c : Oˣ), Val e γ f x w c.val ∧
    w012146 I (O.subtype.comp f) (fun i => x i) (fun i j => w i j) ∧
    w012146 I ((residue O).comp f) (fun i => residue O (x i)) (fun i j => residue O (w i j)) ∧
    ∀ v : Fin N → O, (fun i => (v i : F)) ∈ v466447 I (O.subtype.comp f) (fun i => x i) →
      ∃ m : Fin (n + 1) → O, v = ∑ i, m i • w i

def w119564 : Prop := ∀ (N n d a b e e' : ℕ) (L : Type) [Field L] (O : ValuationSubring L)
  [PerfectField (ResidueField O)] (I I' : Ideal (v288669 N O)) (γ γ' : w915440 N n a O) (g : Matrix (Fin N) (Fin N) O) (c₀ : L),
  w487496 n a b e I γ → w487496 n a b e' I' γ' → w474107 I → (∃ i j, IsUnit (g i j)) →
  w371575 e e' I I' γ γ' O.subtype (g.map O.subtype) c₀ →
    1 ≤ O.valuation c₀ ∧ (0 < a → O.valuation c₀ = 1 → w887255 n d a b I' → IsUnit g.det)

def v405171 : Prop := ∀ (N n d a b e : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (I I' : Ideal (v288669 N O)) (γ : w915440 N n a O) (g : GL (Fin N) L), 0 < a → w487496 n a b e I γ → w474107 I →
  w887255 n d a b I' → Flat I' → v609327 (I.map (map O.subtype)) = move g (v609327 (I'.map (map O.subtype))) →
    ∃ t : Lˣ, ∀ i j, (t : L) * g.val i j ∈ O ∧ (t : L)⁻¹ * (g⁻¹).val i j ∈ O

def v251379 : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (O : ValuationSubring K)
  (O' : ValuationSubring L) (f : O →+* O') (I : Ideal (v288669 N K)), (∀ x : O, (f x : L) = algebraMap K L x) →
    (I.comap (map O.subtype)).map (map O.subtype) = I ∧
    (I.map (map (algebraMap K L))).comap (map O'.subtype) = (I.comap (map O.subtype)).map (map f)

def w183922 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] (O : ValuationSubring K) (F : w572068 s N K), w294144 d F →
  (F ≠ 0 → (∃ u : Kˣ, v785893 O (C (u : K) * F)) ∧ (w887255 n d a b (w001567 d F) → w279385 n d a b ⊤ F)) ∧
  (∀ (u : Kˣ) (g : GL (Fin N) K), w001567 d (C (u : K) * w547636 g.val F) = move g (w001567 d F)) ∧
  (w279385 n d a b O F → w805518 n d a b O F ∧ (∀ (u : K) (g : GL (Fin N) K), O.valuation u = 1 →
      (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → w279385 n d a b O (C u * w547636 g.val F)) ∧
    ∀ (L : Type) [Field L] [Algebra K L] (O' : ValuationSubring L), O'.comap (algebraMap K L) = O →
      w279385 n d a b O' (map (algebraMap K L) F))

def w251941 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) [PerfectField (ResidueField O)]
  (F : w572068 s N L) (u : Lˣ) (g : GL (Fin N) L), 0 < a → 0 < d → w294144 d F → w279385 n d a b O F →
  w805518 n d a b O (C (u : L) * w547636 g.val F) → w279385 n d a b O (C (u : L) * w547636 g.val F) ∧
    (u = 1 → ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O)

def w741649 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : w572068 s N k)
  (Y : Matrix (Fin N) (Fin N) k), (q : k) ≠ 0 → w294144 d F → v970510 F → IsNilpotent Y → w393319 Y F = 0 → Y = 0

def w552837 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (F : w572068 s N k) (y : Fin N → k),
  (q : k) ≠ 0 → w294144 d F → v970510 F → w393319 (Matrix.diagonal y) F = 0 → y = 0

def v876945 : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] [IsAlgClosed k] (F : w572068 s N k) (Y : Matrix (Fin N) (Fin N) k),
  w294144 d F → w393319 Y F = 0 → ∃ (g : GL (Fin N) k) (y : Fin N → k) (Z : Matrix (Fin N) (Fin N) k), IsNilpotent Z ∧
    Y = g.val * (Matrix.diagonal y + Z) * (g⁻¹).val ∧ w393319 (Matrix.diagonal y) (w547636 g.val F) = 0 ∧
      w393319 Z (w547636 g.val F) = 0

def Stab : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (k : Type) [Field k] (F : w572068 s N k), (q : k) ≠ 0 → 0 < a →
  0 < d → w294144 d F → F ≠ 0 → w887255 n d a b (w001567 d F) → ∃ I, (w141780 I F).det ≠ 0

def w236131 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (O : ValuationSubring L) (F : w572068 s N O),
  w371974 n d a b (map O.subtype F) → v785893 O (map O.subtype F) → ∀ f : v288669 N O,
    f ∈ Submodule.span O (Set.range (w553143 d F)) ↔ map O.subtype f ∈ w001567 d (map O.subtype F) ∧ f.IsHomogeneous d

def w735176 : Prop := ∀ s N d : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ (n a b : ℕ) (L : Type) [Field L] [CharZero L]
  (O : ValuationSubring L) (F : w572068 s N L), 0 < a → O.valuation (q : L) = 1 → w371974 n d a b F → w279385 n d a b O F →
    w966096 (N - (n + 1)) d O F

def w715468 : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (v288669 N K)), 0 < a →
  w887255 n d a b I → w958147 I →
    I = ⊥ ∨ ∃ s < (w276638 N d).card, ∃ F : w572068 s N K, w371974 n d a b F ∧ w001567 d F = I

def w907793 : Prop := ∀ s N d r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : w572068 s N L) (g : GL (Fin N) L)
  (H : ℝ), Module.finrank ℚ L ≤ r → 1 ≤ H → w294144 d F → (∃ I, (w141780 I F).det ≠ 0) →
  (∀ α, v074912 H (F.coeff α) ∧ v074912 H ((w547636 g.val F).coeff α)) → ∀ i j, v074912 (c * H ^ c) (g.val i j)

def w733139 : Prop := ∀ s N n d a b r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : w572068 s N L) (H : ℝ),
  Module.finrank ℚ L ≤ r → 1 ≤ H → w371974 n d a b F → (∀ α, v489348 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
    (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → w805518 n d a b O F

def w064238 : Prop := (∀ (L : Type) [Field L] [NumberField L] (O : ValuationSubring L), PerfectField (ResidueField O)) ∧
  ∀ s N d : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : w572068 s N L) (H : ℝ), w294144 d F → 1 ≤ H →
    (∀ (g : Matrix (Fin N) (Fin N) L), (∀ α, v489348 H (F.coeff α)) → (∀ i j, v489348 H (g i j)) →
      ∀ α, v489348 (c * H ^ c) ((w547636 g F).coeff α)) ∧
    (0 < d → (∀ α, v074912 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, v489348 (c * H ^ c) ((C ((t : L) ^ ((s + 1) * d)) * F).coeff α))

def w844539 (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : w572068 s N K), 0 < M → w371974 n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → w966096 (N - (n + 1)) d O F) → w987038 c M F

def w249689 (a b : ℕ) : Prop := ∀ s N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (M : ℕ) (F : w572068 s N K), 0 < M → w371974 n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → w279385 n d a b O F) →
      ∃ g : GL (Fin N) K, ∀ α, v489348 (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((w547636 g.val F).coeff α)

def w854257 : Prop := ∀ s N n d a b r : ℕ, 0 < a → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (F : w572068 s N K), w371974 n d a b F →
    w887255 n d a b (w001567 d F) → (∀ v ∉ S, w060234 n d a b (v.valuation K).valuationSubring (w001567 d F)) →
      ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ ∀ O : ValuationSubring K,
        O.valuation ((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K) = 1 → w279385 n d a b O (C (u : K) * w547636 g.val F)

end w675311
