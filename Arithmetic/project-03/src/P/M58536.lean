module
public import P.M10391

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

abbrev w635352 (n : ℕ) : Fin 2 → ℕ := fun _ => n

def w545600 (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (w080701.w702044 p)) :
    WittVector p (v129527 (w080701.w702044 p) (w635352 n)) :=
  WittVector.map (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n))) α * w317477 p (w635352 n) (w080701.w702044 p) 0 +
    WittVector.map (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n))) β * w317477 p (w635352 n) (w080701.w702044 p) 1

def w419294 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p (v129527 (w080701.w702044 p) (w635352 n)) :=
  aeval (w317477 p (w635352 n) (w080701.w702044 p)) F

def w295227 {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (v129527 K dep)) (t : ℝ) : Ideal (v129527 K dep) :=
  Ideal.span ((w360719 p (fun _ : Unit => n) K 1 t).map (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (v129527 K dep))

def w163800 (p : ℕ) [Fact p.Prime] (n : ℕ) : v129527 (w080701.w702044 p) (w635352 n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : v973332 (fun _ : Fin 3 => n))

def w313497 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    w300491 p Unit (v129527 (w080701.w702044 p) fun _ : Fin 3 => n) :=
  fun j => aeval (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p)) (w192940 F j)

def w635238 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → w000119 d F → w206100 F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ v023688 D ≤ (2 * d) ^ 3 * (1 + Real.log (w859874 F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ w206100 F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) F)

def w659270 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ w206100 F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (w080701.w702044 p)) F) →
    ∃ α β : Fin d → WittVector p (w080701.w702044 p), (∀ j < n, (w419294 p n F).coeff j = (∏ i, w545600 p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0

def w773433 (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (w080701.w702044 p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : v129527 (w080701.w702044 p) (w635352 n), Q ≠ 0 ∧ Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 e ∧
      ∀ i, Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n (α i) (β i)) ν

def w078308 : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * w027890 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 → w773433 n d e ν

def w864885 : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) → w773433 n d e ν

def w965966 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (w080701.w702044 p))
    (Q : v129527 (w080701.w702044 p) (w635352 n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) → (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 E →
    (∀ i, Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n (α i) (β i)) t) →
    w199037 p (w635352 n) (w080701.w702044 p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      w295227 p (w080701.w702044 p) (w635352 n) n (∏ i, w545600 p n (α i) (β i)) t

def w661995 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (w080701.w702044 p)) (Q : v129527 (w080701.w702044 p) (w635352 n))
    (ν c : ℝ) (I : v174850 (w635352 n)), Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) ν → v957260 p 1 I ≤ c →
    D p (w080701.w702044 p) I Q ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) (ν - c)

def w496835 : Prop :=
  ∀ (S N₁ : ℕ) (p : ℕ) [Fact p.Prime], w858573 S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : v129527 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ w548977 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ w858573 S N₁ ∧
        w199037 p dep K h ∈ w652669 p (2 * S) Q

def w912642 : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def w744259 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : v129527 (w080701.w702044 p) (w635352 n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 E →
    E ≤ k → A ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w419294 p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    ∃ P ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1 k ⊓
        w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      w163800 p n A - P ∈ w783971 p (w080701.w702044 p) n k (w313497 p n F) * w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1 E

def w199750 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (w080701.w702044 p) (fun _ : Fin 3 => n) (w664217 p (w080701.w702044 p) (w041377 F x y))
      (w199037 p (fun _ : Fin 3 => n) (w080701.w702044 p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def w654539 : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → w027890 n (c * s) ≤ c * w027890 n s

def w977675 (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * (n - 1) ≤ ν ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧ w858573 (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def w470133 : Prop :=
  w654539 → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, w449064 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, w053542 n d (w581183 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧ w977675 n d (w581183 n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * w027890 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def w355632 : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, w433496 n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), w053542 n d (w581183 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      w977675 n d (w581183 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def w157894 : Prop :=
  w635238 → w659270 → w965966 → w661995 → w496835 → w912642 → w744259 → w199750 →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → w977675 n d k K h e t₀ ν → w773433 n d e ν →
      w428036 n d k K h e t₀ κ

theorem w908520 (hC : w654539) (hP : w470133) (h5 : w078308) (hA : w157894) (h1 : w635238)
    (h2 : w659270) (h4 : w965966) (w911673 : w661995) (h7 : w496835) (w376869 : w912642) (w004267 : w744259)
    (w754179 : w199750) : w576437 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 w911673 h7 w376869 w004267 w754179 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem w254845 (hP : w355632) (h5 : w864885) (hA : w157894) (h1 : w635238) (h2 : w659270)
    (h4 : w965966) (w911673 : w661995) (h7 : w496835) (w376869 : w912642) (w004267 : w744259) (w754179 : w199750) :
    w690265 w433496 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 w911673 h7 w376869 w004267 w754179 n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end w439130.v447140
