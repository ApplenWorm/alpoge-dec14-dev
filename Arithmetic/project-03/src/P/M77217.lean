module
public import P.M35311
public import P.M10391

@[expose] public section

namespace w439130.v447140

def w298934 (n d t : ℕ) : ℕ := 2 * n * (d + 1) * (t + 1)

def w117626 (n d t : ℕ) : ℕ :=
  (w298934 n d t ^ 2 + 1) * (w581183 n d t + (d + 2 * w772693 d t + 2) ^ 8 + 1) + 2 * w298934 n d t ^ 2 + 7

def w617737 (B : ℕ → ℕ) (n d t : ℕ) : ℕ := w836684 (w283155 (B (w117626 n d t)) (B (w117626 n d t)) (w117626 n d t)) d

def w591566 (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 6) * (C (w591814 (d + 2) t) (d + 2) (w149115 t) + 8 * (d + 4) * (t + 1)) + 6 * (t + 1) * w591814 (d + 2) t

def w830069 (C : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ := 2 * C 2 3 (40 * t + 39) + 8 * t + 10

end w439130.v447140

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

abbrev w502142 (R : ℕ) : Type := Fin 5 ⊕ (Fin R × Fin 2)

abbrev w689035 (R : ℕ) : Type := Fin 2 ⊕ Fin R

abbrev w688348 (R : ℕ) : Type := Fin 2 ⊕ Fin R

def w173391 (R : ℕ) (i : Fin 2) : w502142 R := Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))

def w549034 (F : MvPolynomial (Fin 2) ℤ) (R : ℕ) : w689035 R → MvPolynomial (w502142 R) ℤ :=
  Sum.elim ![X (Sum.inl 2) - rename (w173391 R) F, X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)]
    fun e => X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))

def w326793 (R : ℕ) : ℕ → w688348 R → MvPolynomial (w502142 R) ℤ
  | 0 => Sum.elim ![X (Sum.inl 3), 1] fun e => X (Sum.inr (e, 0))
  | _ + 1 => Sum.elim ![X (Sum.inl 0), X (Sum.inl 1)] fun _ => 1

def w068731 (R μ K g t₀ : ℕ) : ℕ → w688348 R → ℕ
  | 0 => Sum.elim ![K, 0] fun e => ((e : ℕ) - μ) * (t₀ - 2)
  | _ + 1 => Sum.elim ![g, g] fun _ => 0

def w274711 (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ y.natAbs.primeFactors.filter
      (fun l => l ∣ m.natAbs ∧ y.natAbs.factorization l ≤ a₀.natAbs.factorization l),
    l ^ y.natAbs.factorization l

def w348110 (a₀ y m : ℤ) : ℕ := y.natAbs / w274711 a₀ y m

def w375659 (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ w348110 a₀ y m), l ^ m.natAbs.factorization l

def w870789 (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r

def w166787 (r v : ℕ) : ℕ := v / w870789 r v

def w351046 (r e : ℕ) (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ (w375659 a₀ y m).primeFactors.filter (fun l => w166787 r (m.natAbs.factorization l) = e),
    l ^ w870789 r (m.natAbs.factorization l)

def w551180 (r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : w502142 (r ^ 2 + 1) → ℤ :=
  Sum.elim ![x, y, w206100 F x y, w348110 (w206100 F 1 0) y (w206100 F x y), w274711 (w206100 F 1 0) y (w206100 F x y)]
    fun q => if q.2 = 0 then (w351046 r q.1 (w206100 F 1 0) y (w206100 F x y) : ℤ)
      else w206100 F x y / (w351046 r q.1 (w206100 F 1 0) y (w206100 F x y) : ℤ) ^ (q.1 : ℕ)

def w921077 (p : ℕ) [Fact p.Prime] (n k R K h t₀ : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : w502142 R → ℤ)
    (τ : w502142 R → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (w080701.w702044 p) n k
      (fun j => aeval (w317477 p (fun _ : w502142 R => n) (w080701.w702044 p)) (w549034 F R j)) τ (w209927 γ₀ γ₁)
      (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w326793 R j f)) ^
        w068731 R (n - 1) K (3 * h) t₀ j f) 2,
    ev (w080701.w702044 p) (fun _ : w502142 R => n) (w664217 p (w080701.w702044 p) z) P ≠ 0

def w099654 (n d k r K h e t₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w206100 F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ v023688 D ≤ k * (1 + Real.log (w859874 F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → w206100 F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * w206100 F x y * D →
  ∀ (lam s M : ℝ) (τ : w502142 (r ^ 2 + 1) → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ M → M ≤ d * (1 + s) →
    (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    w921077 p n k (r ^ 2 + 1) K h t₀ F (w551180 r F x y) τ
      (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) (lam * (4 * h * (1 + s)))

def w526686 (n d k r K h e t₀ : ℕ) (κ β : ℝ) : Prop :=
  1 ≤ h ∧ 3 ≤ t₀ ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    2 * r ^ 2 + 7 ≤ k ∧ (r ^ 2 + 1) * (K + e) ≤ k ∧ d * (t₀ - 1) ≤ K + e ∧ 2 ≤ r ∧ 0 < β ∧
    2 * n * (d + 1) ≤ β * r ∧ 0 ≤ κ ∧ (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2)

def w828922 (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ, w526686 n d (w117626 n d t) (w298934 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      w099654 n d (w117626 n d t) (w298934 n d t) K h e t₀

def w351741 : Prop := w828922 w680457

def w596537 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → w206100 F x y ≠ 0 →
    C * (1 + Real.log (w859874 F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ - 2 * β) * Real.log (min x y : ℝ) < w372658 (n - 1) (w206100 F x y)

def w297435 : Prop :=
  ∀ (n d k r K h e t₀ J₀ Q : ℕ) (κ β : ℝ), 3 ≤ d → w526686 n d k r K h e t₀ (κ + β) β →
    w099654 n d k r K h e t₀ →
    v285448 (w502142 (r ^ 2 + 1)) (w689035 (r ^ 2 + 1)) (w688348 (r ^ 2 + 1)) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w206100 F 1 0 ≠ 0 → w596537 n d κ β (w283155 J₀ Q k) F

def w584951 : Prop :=
  ∀ (n d C : ℕ) (κ β : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w206100 F 1 0 ≠ 0 → w596537 n d κ β C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w285561 n d κ β (w836684 C d) F

def w966372 : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), w999191 adm C → w001968 adm C

def w791917 : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), w001968 adm C → w209558 adm C

def w732108 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, w001968 w975574 C → w066673 (w591566 C)

def w488267 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, w999191 w975574 C → w781762 (w830069 C)

def w527992 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, w999191 w975574 C → w001968 w975574 C →
  w989933 w591814 (fun d t => C (w591814 d t) d (w149115 t)) ∧ w189940 w591814 (fun d t => C (w591814 d t) d (w149115 t))

def w780902 : Prop := ∀ (n d : ℕ) (κ : ℝ), w975574 n d κ → w680457 n d κ

end w439130.v447140
