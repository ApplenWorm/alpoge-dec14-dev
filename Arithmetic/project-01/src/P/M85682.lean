import P.M94713
import P.M97223
import P.M82975
import P.M42699

noncomputable section

open MvPolynomial NumberField Topology w341306
open Filter hiding map

namespace w675311

abbrev v973332 (s N : ℕ) : Type := Fin (s + 1) × Fin N

abbrev w572068 (s N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (v973332 s N) A

abbrev v167553 (s N d : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin s × Fin N)) (s * d))

def w141595 (s N d : ℕ) : Finset (v973332 s N →₀ ℕ) :=
  (Finset.finsuppAntidiag Finset.univ ((s + 1) * d)).filter fun α => ∀ l, ∑ i, α (l, i) = d

section Defs
variable {s N p : ℕ} {A : Type} [CommRing A]

def w547636 (g : Matrix (Fin N) (Fin N) A) (F : w572068 s N A) : w572068 s N A := aeval (fun q => ∑ j, C (g q.2 j) * X (q.1, j)) F

def w393319 (Y : Matrix (Fin N) (Fin N) A) (F : w572068 s N A) : w572068 s N A :=
  ∑ l, ∑ i, ∑ j, C (Y i j) * (X (l, j) * pderiv (l, i) F)

def w814801 {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : w572068 s N A) : w572068 s N A :=
  ∑ α ∈ F.support, monomial α (D (F.coeff α))

def w080660 (F : w572068 s N A) : MvPolynomial (v973332 s N →₀ ℕ) ℤ →+* A := eval₂Hom (Int.castRingHom A) fun α => F.coeff α

def w141780 (I : Fin N × Fin N → v973332 s N →₀ ℕ) (F : w572068 s N A) : Matrix (Fin N × Fin N) (Fin N × Fin N) A :=
  Matrix.of fun q r => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)

def w294144 (d : ℕ) (F : w572068 s N A) : Prop := F.support ⊆ w141595 s N d

def w553143 (d : ℕ) (F : w572068 s N A) : v167553 s N d → v288669 N A := fun β =>
  (eval₂ (C.comp C) (fun q : v973332 s N => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1) F :
    MvPolynomial (Fin s × Fin N) (v288669 N A)).coeff β.1

def w258717 (G : Fin (s + 1) → v288669 N A) : w572068 s N A := (Matrix.of fun j l => rename (fun i => (l, i)) (G j)).det

def w001567 (d : ℕ) (F : w572068 s N A) : Ideal (v288669 N A) := v609327 (gen (w553143 d F))

def w770926 {d : ℕ} (x : w141595 s N d → A) : w572068 s N A := ∑ α : w141595 s N d, monomial α.1 (x α)

variable {K L : Type} [Field K] [Field L]

structure w371974 (n d a b : ℕ) (F : w572068 s N L) : Prop where
  pos : 0 < d
  ne : F ≠ 0
  w248965 : w294144 d F
  alt : ∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) F = Equiv.Perm.sign π • F
  rank : Module.finrank L (Submodule.span L (Set.range (w553143 d F))) ≤ s + 1
  nice : w022393 n d a b (w553143 d F)
  trans : ∃ I, (w141780 I F).det ≠ 0

def w966096 (c d : ℕ) (O : ValuationSubring L) (F : w572068 s N L) : Prop :=
  ∃ F₀ : w572068 s N O, map O.subtype F₀ = F ∧ v589840 c (w553143 d F₀) ∧ ∃ I, IsUnit (w141780 I F₀).det

def v379426 (c d : ℕ) (O : ValuationSubring K) (F : w572068 s N K) : Prop :=
  ∃ (F' : w572068 s N K) (g : GL (Fin N) (AlgebraicClosure K)), w966096 c d O F' ∧
    map (algebraMap K (AlgebraicClosure K)) F' = w547636 g.val (map (algebraMap K (AlgebraicClosure K)) F)

def v107955 (k : Type) [Field k] [Algebra k L] (O : ValuationSubring L) (F : w572068 s N L) (g : GL (Fin N) L)
    (I : Fin N × Fin N → v973332 s N →₀ ℕ) : Prop := (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) ∧
  (∀ q, (w547636 g.val F).coeff (I q) ∈ (algebraMap k L).range) ∧ O.valuation (w141780 I (w547636 g.val F)).det = 1

def w109492 {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) :
    Prop := (∀ φ, 0 < W φ) ∧ ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ)
  (V : (Fin p → ℂ) → Matrix (Fin p) (Fin p) ℂ), IsOpen U → (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) →
  (∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (Pi.single j 1) = ∑ i, V y j i * Φ y (δ i a)) →
    ContinuousOn (fun y => W (Φ y)) U ∧ ∀ y ∈ U, ∃ c > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ v,
      v788731 (fun t => W (Φ (y' + t • v))) 0 (c * ‖v‖ ^ 2)

def w526106 {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : v821188 N (v167553 s N d)) (F : w572068 s N A)
    (φ : A →ₐ[k] ℂ) (D : Derivation k A A) : w807669 :=
  θ (w910061 (φ : A →+* ℂ) (w553143 d F)) (w910061 (φ : A →+* ℂ) (w553143 d (w814801 D F)))

def v034202 {k : Type} [Field k] [Algebra k ℂ] [Algebra k A] (d : ℕ) (θ : v821188 N (v167553 s N d))
    (δ : Fin p → Derivation k A A) (F : w572068 s N A) (φ : A →ₐ[k] ℂ) : ℝ := w923969 fun i => w526106 d θ F φ (δ i)

def w987038 (c M : ℕ) [NumberField K] (F : w572068 s N K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
    ∀ α, v074912 (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c) ((w547636 g.val (map (algebraMap K L) F)).coeff α)

end Defs

structure w711835 (s N c d : ℕ) where
  t : ℕ
  φ : Fin t → MvPolynomial (v973332 s N →₀ ℕ) ℤ
  good : ∀ (L : Type) [Field L] (O : ValuationSubring L) (F : w572068 s N L), w294144 d F →
    (w966096 c d O F ↔ (∀ α, F.coeff α ∈ O) ∧ ∃ l, O.valuation (w080660 F (φ l)) = 1)
  arch : ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ (l) (F : w572068 s N ℂ) (R : ℝ), w294144 d F → 1 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) →
    ∀ x ∈ v439092 (w553143 d F), ‖x‖ = 1 → ∃ (ι : Fin c → v167553 s N d) (κ : Fin c → Fin N),
      ‖w080660 F (φ l)‖ ≤ B * R ^ e * ‖eval x (v015178 (w553143 d F) ι κ)‖

def w629461 : Prop := ∀ s N c d, Nonempty (w711835 s N c d)

def w800738 : Prop := ∀ (s N : ℕ) (A : Type) [CommRing A] (F : w572068 s N A), w547636 1 F = F ∧
  (∀ g h, w547636 h (w547636 g F) = w547636 (g * h) F) ∧ (∀ (a : A) g, w547636 g (C a * F) = C a * w547636 g F) ∧
  (∀ d, w294144 d F → (∀ g, w294144 d (w547636 g F)) ∧ (∀ (a : A) g, w547636 (a • g) F = C (a ^ ((s + 1) * d)) * w547636 g F) ∧
    w393319 1 F = C (((s + 1) * d : ℕ) : A) * F ∧ w770926 (fun α : w141595 s N d => F.coeff α.1) = F) ∧
  (∀ d (x : w141595 s N d → A), w294144 d (w770926 x) ∧ ∀ α, (w770926 x).coeff α.1 = x α) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), (∀ g, map f (w547636 g F) = w547636 (g.map f) (map f F)) ∧
    (∀ Y, map f (w393319 Y F) = w393319 (Y.map f) (map f F)) ∧ (∀ I, w141780 I (map f F) = (w141780 I F).map f) ∧
    (∀ φ, w080660 (map f F) φ = f (w080660 F φ)) ∧ ∀ d, w294144 d F → w294144 d (map f F)) ∧
  (∀ Y I q, (w393319 Y F).coeff (I q) = ∑ r, w141780 I F q r * Y r.1 r.2) ∧
  (∀ (g : GL (Fin N) A) Y, w393319 Y (w547636 g.val F) = w547636 g.val (w393319 (g.val * Y * (g⁻¹).val) F)) ∧
  (∀ (S : Subring A) (g : Matrix (Fin N) (Fin N) A), (∀ α, F.coeff α ∈ S) → (∀ i j, g i j ∈ S) →
    ∀ α, (w547636 g F).coeff α ∈ S) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A), (∀ α, (w814801 D F).coeff α = D (F.coeff α)) ∧
    (∀ d, w294144 d F → w294144 d (w814801 D F)) ∧ (∀ g : Matrix (Fin N) (Fin N) A, w814801 D (w547636 g F) =
      w547636 g (w814801 D F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * w547636 g (pderiv (l, i) F))) ∧
    ∀ g : GL (Fin N) A, w814801 D (w547636 g.val F) = w547636 g.val (w814801 D F) + w393319 ((g⁻¹).val * g.val.map D) (w547636 g.val F)

def w416430 : Prop := ∀ (s N d : ℕ), (∃ e : v167553 s N d → (Fin N →₀ ℕ) → v973332 s N →₀ ℕ,
    (∀ γ ∈ w141595 s N d, ∃ β α, e β α = γ) ∧
    ∀ (A : Type) [CommRing A] (F : w572068 s N A) β α, (w553143 d F β).coeff α = F.coeff (e β α)) ∧
  ∀ (A : Type) [CommRing A] (F : w572068 s N A), w294144 d F → (∀ β, (w553143 d F β).IsHomogeneous d) ∧
    (∀ g : GL (Fin N) A, Submodule.span A (Set.range (w553143 d (w547636 g.val F))) =
      Submodule.span A (Set.range fun β => subst g.val (w553143 d F β))) ∧
    ∀ Y β, w553143 d (w393319 Y F) β - v089970 Y (w553143 d F β) ∈ Submodule.span A (Set.range (w553143 d F))

def w729692 : Prop := ∀ (s N d : ℕ) (A : Type) [CommRing A] (G : Fin (s + 1) → v288669 N A), (∀ j, (G j).IsHomogeneous d) →
  w294144 d (w258717 G) ∧ (∀ π : Equiv.Perm (Fin (s + 1)), rename (Prod.map π id) (w258717 G) = Equiv.Perm.sign π • w258717 G) ∧
  (∀ β, w553143 d (w258717 G) β ∈ Submodule.span A (Set.range G)) ∧
  (∀ α j, (w258717 G).coeff α • G j ∈ Submodule.span A (Set.range (w553143 d (w258717 G)))) ∧
  (∀ α : Fin (s + 1) → Fin N →₀ ℕ, ∃ γ, (w258717 G).coeff γ = (Matrix.of fun j l => (G j).coeff (α l)).det) ∧
  (∀ M : Matrix (Fin (s + 1)) (Fin (s + 1)) A, w258717 (fun j => ∑ i, M j i • G i) = C M.det * w258717 G) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B), map f (w258717 G) = w258717 (w910061 f G)) ∧
  (∀ Y, w393319 Y (w258717 G) = ∑ j, w258717 (Function.update G j (v089970 Y (G j)))) ∧
  ∀ (k : Type) [CommRing k] [Algebra k A] (D : Derivation k A A),
    w814801 D (w258717 G) = ∑ j, w258717 (Function.update G j (w106649 D (G j)))

def w145366 : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] [CharZero L] (F : w572068 s N L), w371974 n d a b F →
  ∃ G : Fin (s + 1) → v288669 N L, F = w258717 G ∧ ∀ f, f ∈ Submodule.span L (Set.range G) ↔ f ∈ w001567 d F ∧ f.IsHomogeneous d

def w198649 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : w572068 s N K),
  (w371974 n d a b F → (∀ g : GL (Fin N) K, w371974 n d a b (w547636 g.val F) ∧ w001567 d (w547636 g.val F) = move g (w001567 d F)) ∧
    (∀ u : Kˣ, w371974 n d a b (C (u : K) * F) ∧ w001567 d (C (u : K) * F) = w001567 d F) ∧ w966096 (N - (n + 1)) d ⊤ F) ∧
  ∀ (L : Type) [Field L] (φ : K →+* L), w371974 n d a b (map φ F) ↔ w371974 n d a b F

def w202802 : Prop := ∀ (s N n d a b : ℕ) (A E : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] (F : w572068 s N A), w294144 d F →
    w961044 A fun _ _ φ => w371974 n d a b (map φ F) → w371974 n d a b (map (algebraMap A E) F)

def w296071 : Prop := ∀ (s N c d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : w572068 s N L) (g : GL (Fin N) L),
  w294144 d F → (∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) → w966096 c d O F → w966096 c d O (w547636 g.val F)

def v732650 : Prop := ∀ (s N n d a b : ℕ) (k E : Type) [Field k] [Field E] [CharZero E] [Algebra k E] (F : w572068 s N E)
  (D : Derivation k E E), w371974 n d a b F → v113175 (w553143 d F) (w553143 d (w814801 D F)) → ∃ Y, w814801 D F = w393319 Y F

def w238359 : Prop := ∀ (s N c d : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (F : w572068 s N L), Over k O → w966096 c d O F → ∃ g I, v107955 k O F g I

def w962545 : Prop := ∀ (s N : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (F : w572068 s N L) (g : GL (Fin N) L) (I : Fin N × Fin N → v973332 s N →₀ ℕ), v107955 k O F g I →
  (∀ α, F.coeff α ∈ O) → (∀ α, ∃ c : (v973332 s N →₀ ℕ) → L, (∀ β, c β ∈ O) ∧ ∀ D : Derivation k L L,
      D ((w547636 g.val F).coeff α) = ∑ β ∈ F.support, c β * D (F.coeff β)) ∧
    (∀ D : Derivation k L L, w814801 D F = 0 → ∀ i j, D (g.val i j) = 0) ∧
    ∀ (D : Derivation k L L) Y, w814801 D (w547636 g.val F) = w393319 Y (w547636 g.val F) → w814801 D (w547636 g.val F) = 0

def Base : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : w572068 s N K),
  w966096 c d ⊤ (map (algebraMap K (AlgebraicClosure K)) F) →
  ∃ (p : ℕ) (τ : Fin p → K) (g : GL (Fin N) (AlgebraicClosure K)) (I : Fin N × Fin N → v973332 s N →₀ ℕ),
    AlgebraicIndependent k τ ∧ v107955 k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) g I ∧
      ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K), (∀ a, D (algebraMap K _ (τ a)) = 0) ↔
        w814801 D (w547636 g.val (map (algebraMap K (AlgebraicClosure K)) F)) = 0

def w283895 : Prop := ∀ (s N c d : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (F : w572068 s N K)
  (𝒯 : Set (Set K)), w294144 d F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → v379426 c d O F) →
    ∃ (q : ℕ) (g : Fin q → GL (Fin N) (AlgebraicClosure K)),
      (∀ j, ∃ I, v107955 k ⊤ (map (algebraMap K (AlgebraicClosure K)) F) (g j) I) ∧
      ∀ O : ValuationSubring (AlgebraicClosure K), Over k O → (∃ T ∈ 𝒯, T ⊆ O.comap (algebraMap K _)) → ∃ j,
        w966096 c d O (w547636 (g j).val (map (algebraMap K (AlgebraicClosure K)) F)) ∧
        ∃ (q' : ℕ) (z : Fin q' → K), (∀ i, (O.comap (algebraMap K _)).valuation (z i) = 1) ∧
          ∀ α, ∃ c : Fin q' → AlgebraicClosure K, (∀ i, c i ∈ O) ∧
            ∀ D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K),
              D ((w547636 (g j).val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α) =
                ∑ i, c i * (D (algebraMap K _ (z i)) / algebraMap K _ (z i))

end w675311
