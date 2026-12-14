module
public import P.M93409
public import P.M82343
public import P.M54094

@[expose] public section

noncomputable section

namespace w387988

open NumberField Height Real Module MvPolynomial w351061 w439130.V.w618655 w113691 w110877

def w769813 {N m : ℕ} (g : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N) : Prop :=
  (∀ p : MvPolynomial (Fin m) ℚ, rename I p ∈ P → p = 0) ∧
    ∀ a, ∃ H : MvPolynomial (Option (Fin m)) ℤ, H ≠ 0 ∧ v992012 g H ∧
      aeval (fun o : Option (Fin m) => o.elim (X a) fun j => X (I j)) H ∈ P

def w109380 (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    w339699 P → w769813 g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), w922406 P e →
      w757361 e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        w536890 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, w063121 (w684805 (S i) e (x i)) ≤ w694641 S e x +
            (1 / (g + 1) : ℝ) * w063121 (w652857 e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def w475515 (B : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    w339699 P → w769813 g P I →
    ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), w922406 P e →
      w757361 e → (∀ i a, x i ≠ e a) →
        w536890 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, w063121 (w393548 e (x i)) ≤ v882743 e x +
            (1 / (g + 1) : ℝ) * w063121 (w652857 e x) +
              C g (finrank ℚ L) * (1 + log |(discr L : ℝ)|)

def w225338 (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    w339699 P → w769813 g P I → ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      w922406 P e → w757361 e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
        w536890 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, w063121 (w684805 (S i) e (x i)) ≤ w694641 S e x +
            (1 / (g + 1) : ℝ) * w063121 (w652857 e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def w001205 (B C : ℕ → ℕ) : Prop :=
  ∀ (g N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (I : Fin m → Fin N), N + k ≤ g →
    w339699 P → w769813 g P I →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ g → ∀ (e : Fin N → L) (x : Fin k → L),
      w922406 P e → w757361 e → (∀ i a, x i ≠ e a) →
        w536890 (B g) (Fin.append (e ∘ I) x) ∨
          ∑ i, w063121 (w393548 e (x i)) ≤ v882743 e x +
            (1 / (g + 1) : ℝ) * w063121 (w652857 e x) +
              log |(discr L : ℝ)| / finrank ℚ L + C g

def w318864 (g : ℕ) : ℕ := (g + 3) ^ (g + 3)

def w768361 (B : ℕ → ℕ) (g : ℕ) : ℕ := B (w318864 g)

def w238544 (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := C (w318864 g) d

def w205070 (C : ℕ → ℕ) (g : ℕ) : ℕ := C (w318864 g)

def w481165 : Prop := ∀ B C, w368785 B C →
  w109380 (w768361 B) (w238544 C)

def w369284 : Prop := ∀ B C, w109380 B C → w475515 B C

def w225202 : Prop := ∀ B C, w439130.V.w214750.w622430 B C →
  w225338 (w768361 B) (w205070 C)

def w324452 : Prop :=
  ∀ B C, w225338 B C → w001205 B C

def w235328 : Prop :=
  Computable w318864 ∧ (∀ B : ℕ → ℕ, Computable B → Computable (w768361 B)) ∧
    ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (w238544 C)

end w387988
