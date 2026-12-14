import P.M10391
import P.M74725

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

abbrev w635352 (n : ℕ) : Fin 2 → ℕ := fun _ => n

def w545600 (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (w080701.w702044 p)) :
    WittVector p (v129527 (w080701.w702044 p) (w635352 n)) :=
  WittVector.map (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n))) α * w317477 p (w635352 n)
      (w080701.w702044 p) 0 +
    WittVector.map (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n))) β * w317477 p (w635352 n)
        (w080701.w702044 p) 1

def w419294 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p
    (v129527 (w080701.w702044 p) (w635352 n)) :=
  aeval (w317477 p (w635352 n) (w080701.w702044 p)) F

def w295227 {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (v129527 K dep)) (t : ℝ) : Ideal (v129527 K dep) :=
  Ideal.span
      ((w360719 p (fun _ : Unit => n) K 1 t).map
      (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (v129527 K dep))

def w124469 (p : ℕ) [Fact p.Prime] (n : ℕ) : v129527 (w080701.w702044 p)
    (w635352 n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : v973332 (fun _ : Fin 3 => n))

def w597723 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    w300491 p Unit (v129527 (w080701.w702044 p) fun _ : Fin 3 => n) :=
  fun j => aeval (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p)) (w192940 F j)

def w370235 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → w000119 d F → w206100 F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ w439130.v023688 D ≤ (2 * d) ^ 3 * (1 + Real.log (w859874 F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬
        (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ w206100 F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) F)

def w376483 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ w206100 F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) F) →
    ∃ α β : Fin d → WittVector p (w080701.w702044 p),
        (∀ j < n, (w419294 p n F).coeff j = (∏ i, w545600 p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j →
          (α i * β j - α j * β i).coeff 0 ≠ 0

def w154830 (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (w080701.w702044 p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : v129527 (w080701.w702044 p) (w635352 n), Q ≠ 0 ∧ Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 e ∧
      ∀ i, Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n (α i) (β i)) ν

def w798538 : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * w027890 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 →
        w154830 n d e ν

def w964252 : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) →
        w154830 n d e ν

def w466948 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (w080701.w702044 p))
    (Q : v129527 (w080701.w702044 p) (w635352 n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
        (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 E →
    (∀ i, Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n (α i) (β i)) t) →
    w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      w295227 p (w080701.w702044 p) (w635352 n) n (∏ i, w545600 p n (α i) (β i)) t

def w159281 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (w080701.w702044 p))
      (Q : v129527 (w080701.w702044 p) (w635352 n))
    (ν c : ℝ) (I : v174850 (w635352 n)), Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) ν →
        v957260 p 1 I ≤ c →
    D p (w080701.w702044 p) I Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) (ν - c)

def w029926 : Prop :=
  ∀ (n N₁ : ℕ) (p : ℕ) [Fact p.Prime], 1 ≤ n → w909624 (2 * (n - 1)) N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] (Q : v129527 K (w635352 n)) (γ : ℝ), Q ≠ 0 →
        Q ∈ w548977 p (w635352 n) K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ w909624 (2 * (n - 1)) N₁ ∧ w199037 p (w635352 n) K h ∈ w652669 p (4 * n - 1) Q

def w633102 : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def w799280 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ)
      (A : v129527 (w080701.w702044 p) (w635352 n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ w548977 p (w635352 n)
        (w080701.w702044 p) 1 E →
    E ≤ k → A ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w419294 p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤
        (d * (1 + s) - κ) * lam →
    ∃ P ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1 k ⊓
        w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      w124469 p n A - P ∈ w783971 p (w080701.w702044 p) n k (w597723 p n F) * w271546 p
          (fun _ : Fin 3 => n) (w080701.w702044 p) 1 E

def w523552 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬
      (p : ℤ) ∣ x * y →
    ev (w080701.w702044 p) (fun _ : Fin 3 => n) (w664217 p (w080701.w702044 p) (w041377 F x y))
      (w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def w222354 : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → w027890 n (c * s) ≤ c
      * w027890 n s

def w055882 (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * n ≤ ν + 1 ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧
    w909624 (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def w283333 : Prop :=
  w222354 → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, w449064 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, w053542 n d (w002529 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
        w055882 n d (w002529 n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * w027890 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def w956053 : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, w433496 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), w053542 n d (w002529 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      w055882 n d (w002529 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def w193466 : Prop :=
  w370235 → w376483 → w466948 → w159281 →
      w029926 → w633102 → w799280 → w523552 →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → w055882 n d k K h e t₀ ν →
        w154830 n d e ν →
      w428036 n d k K h e t₀ κ

theorem w390192 (hC : w222354) (hP : w283333) (h5 :
    w798538)
    (hA : w193466) (h1 : w370235)
    (h2 : w376483) (h4 : w466948) (w911673 : w159281)
        (h7 : w029926) (w376869 : w633102) (w004267 : w799280)
    (w754179 : w523552) : w799813 w002529 w449064 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 w911673 h7 w376869 w004267 w754179 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem w731015 (hP : w956053) (h5 :
    w964252)
    (hA : w193466) (h1 : w370235) (h2 : w376483)
    (h4 : w466948) (w911673 : w159281) (h7 : w029926)
        (w376869 : w633102) (w004267 : w799280) (w754179 : w523552) :
    w799813 w002529 w433496 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 w911673 h7 w376869 w004267 w754179 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end w403962.w926509
