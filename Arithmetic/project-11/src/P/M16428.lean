import P.M70091
import P.M92319
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140.v804606
open _root_.NumberField

def w629605 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), w833705 L U → v394824 U ≤ (4 : ℝ) ^ n * n * (w224273 L + n)

def w702676 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin
               R), v249888 L T w254510 w461042 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T w254510 w461042 x ≤ w126728 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t :
          ℝ) * v674267 L T < v818239 x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), w833705 L U ∧ x ∈ U

def w674629 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w694788 : ℕ → ℕ), w040129 →
    w750765 C₃ → w191038 C₇ → w159629 Cₛ →
        w858582 w694788 → w967569 G →
    w702676 (w414760 G C₃ C₇ Cₛ w694788)

def w754176 (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

theorem w049355 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : w702676 A)
    (w051453 : w629605) (hN : w306568) (w368621 : w684879) :
    w824932 A w754176 := by
  intro n R d t hn K _ _ hd L T w254510 w461042 hF x hx hl hA
  have h7 : 0 ≤ w224273 L := (w368621.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (w754176 n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold w754176
    push_cast
    ring
  have w300638 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T w254510 w461042 hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := w368621.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := w051453 n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (w224273 L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + w224273 L) := by
      nlinarith [mul_nonneg (mul_nonneg w143865 w143865) h7, mul_nonneg w143865 h7]
    calc v818239 y ≤ v394824 U := hyh
      _ ≤ 4 ^ n * n * (w224273 L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (w224273 L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + w224273 L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + w224273 L) := by ring

theorem w090685 {w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ w075691 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {w694788 : ℕ → ℕ} (hH : w155753 w939421) (w060308 : w148568) (w825991 : w674629) (h₁ :
             w040129)
    (h₃ : w750765 C₃) (h₄ : w425427 w075691) (hCB : w641208) (w696391 :
        w939032)
    (w641463 : w589174) (w676292 : w284861) (h₇ : w191038 C₇) (w051453 :
        w629605)
    (hN : w306568) (hS : w159629 Cₛ) (hP : w858582
        w694788) (w368621 : w684879) :
    w824932 (w543805 w939421 C₃ w075691 C₇ Cₛ w694788) w754176 :=
  w049355 (w825991 _ C₃ C₇ Cₛ w694788 h₁ h₃ h₇ hS hP (w060308 w939421 C₃ w075691 hH h₃ h₄ hCB w696391 w641463 w676292))
    w051453 hN w368621

theorem w413840 {w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ w075691 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {w694788 : ℕ → ℕ}
    (w063597 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => w939421 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (w425468 : Computable fun p : ℕ × ℕ × ℕ => w075691 p.1 p.2.1 p.2.2)
    (w114470 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (w194220 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (w505693 : Computable w694788)
    (hH : w155753 w939421) (w060308 : w148568) (w825991 : w674629) (h₁ : w040129)
    (h₃ : w750765 C₃) (h₄ : w425427 w075691) (hCB : w641208) (w696391 :
        w939032)
    (w641463 : w589174) (w676292 : w284861) (h₇ : w191038 C₇) (w051453 :
        w629605)
    (hN : w306568) (hS : w159629 Cₛ) (hP : w858582
        w694788) (w368621 : w684879) :
    w405231 :=
  ⟨fun p => w543805 w939421 C₃ w075691 C₇ Cₛ w694788 p.1 p.2.1 p.2.2.1 p.2.2.2, w754176,
    w552764 w063597 c₃ w425468 w114470 w194220 w505693 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (w040872 (v100079 (w004186 4) Computable.id) (v100079 (w947723 Computable.id (w004186 1)) (w004186 2))).of_eq
      fun _ => rfl,
    w090685 hH w060308 w825991 h₁ h₃ h₄ hCB w696391 w641463 w676292 h₇ w051453 hN hS hP w368621⟩

end w403962.w560503
