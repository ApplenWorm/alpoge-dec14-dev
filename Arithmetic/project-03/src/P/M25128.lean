module
public import P.M04309
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

def w593378 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d ν : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), w000119 d F → 3 ≤ d → 1 ≤ ν →
    (d + ν + 2) ^ 5 < p → w851393.w032595 p 1 1 F → ¬ (p : ℤ) ∣ x * y * w206100 F x y →
    ∃ (E : ℝ) (B : v129527 (w080701.w702044 p) (w635352 2)),
      E ≤ (d + ν + 2) ^ 3 + Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ∧
      B ∈ w271546 p (w635352 2) (w080701.w702044 p) 1 (E - ((d + ν + 2) ^ 3 : ℕ)) ∧
      w199037 p (w635352 2) (w080701.w702044 p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈ w548977 p (w635352 2) (w080701.w702044 p) 1 E ∧
      w199037 p (w635352 2) (w080701.w702044 p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈
        w295227 p (w080701.w702044 p) (w635352 2) 2 (w419294 p 2 F) ν ∧
      ev (w080701.w702044 p) (w635352 2) (w664217 p (w080701.w702044 p) ![x, y])
        (w199037 p (w635352 2) (w080701.w702044 p) (X 1) ^ ((d + ν + 2) ^ 3) * B) ≠ 0

def w314367 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : w502142 R → ℤ)
    (P : v129527 (w080701.w702044 p) fun _ : w502142 R => n), 1 ≤ n → (∀ j, eval z (w549034 F R j) = 0) →
    P ∈ w783971 p (w080701.w702044 p) n k (w881762 p n R F) * w271546 p (fun _ : w502142 R => n) (w080701.w702044 p) 1 k →
    ev (w080701.w702044 p) (fun _ : w502142 R => n) (w664217 p (w080701.w702044 p) z) P = 0

def w684316 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (A : v129527 (w080701.w702044 p) (w635352 n)),
    ev (w080701.w702044 p) (fun _ : w502142 (r ^ 2 + 1) => n) (w664217 p (w080701.w702044 p) (w551180 r F x y))
      (w859392 p n (r ^ 2 + 1) A) = ev (w080701.w702044 p) (w635352 n) (w664217 p (w080701.w702044 p) ![x, y]) A

def w510937 : Prop :=
  w851393.w409826 → w593378 → w732225 → w416914 → w257447 → w314367 → w684316 → w056969 → w163691 → w019573 →
    w966790 → ∀ (d k r ν e h : ℕ), 3 ≤ d → 3 ≤ ν → (d + ν + 2) ^ 5 ≤ k → 8 * d * (d + 1) ≤ k → 2 ≤ r →
      (r ^ 2 + 1) * ((d + ν + 2) ^ 3 + e) ≤ k → Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e →
      w099654 2 d k r ((d + ν + 2) ^ 3) h e ν

def w709098 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ h e ν : ℕ, w526686 2 d (w117626 2 d t) (w298934 2 d t) ((d + ν + 2) ^ 3) h e ν (κ + 1 / ((t : ℝ) + 1))
        (1 / ((t : ℝ) + 1)) ∧
      3 ≤ ν ∧ (d + ν + 2) ^ 5 ≤ w117626 2 d t ∧ 8 * d * (d + 1) ≤ w117626 2 d t ∧
      Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e

theorem w517268 (hN : w709098) (hA : w510937) (hB : w851393.w409826) (hR : w593378)
    (hS : w732225) (hY : w416914) (hE : w257447) (w512847 : w314367) (hM : w684316) (h1 : w056969)
    (h2 : w163691) (h3 : w019573) (h4 : w966790) : w488101 := by
  intro d t hd κ hκ hβ
  obtain ⟨h, e, ν, hG, hν, h5, w376869, he⟩ := hN d t hd κ hκ hβ
  exact ⟨_, h, e, ν, hG, hA hB hR hS hY hE w512847 hM h1 h2 h3 h4 d _ _ ν e h hd hν h5 w376869 hG.2.2.2.2.2.2.2.2.2.2.2.1
    hG.2.2.2.2.2.2.2.2.2.1 he⟩

end w439130.v447140
