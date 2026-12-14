module
public import P.M40494
public import P.M74365

@[expose] public section

namespace w387988.w304991

open w351061

theorem w673597 (h : w705132) : ∃ K : ℕ → ℕ, w043280 K := by
  choose K hK using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈K n⌉₊, fun n a b c ha hb hab habc => ?_⟩
  refine (hK n a b c ha hb hab habc).trans ?_
  gcongr
  exact Nat.le_ceil _

theorem w177568 (h : w083737) : ∃ C : ℕ → ℕ, w381151 C := by
  choose C hC using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈C n⌉₊, fun n X Y hX hY S hS => (hC n X Y hX hY S hS).trans ?_⟩
  have : 0 ≤ Y * X ^ (1 / ((n : ℝ) + 1)) := by positivity
  calc C n * Y * X ^ (1 / ((n : ℝ) + 1)) = C n * (Y * X ^ (1 / ((n : ℝ) + 1))) := by ring
    _ ≤ ⌈C n⌉₊ * (Y * X ^ (1 / ((n : ℝ) + 1))) := by gcongr; exact Nat.le_ceil _
    _ = _ := by ring

theorem w339882 (h₁ : w709514) (h₂ : w218979)
    (h₃ : w527781) (h₄ : w509498) (h₅ : w302035) (h₆ : w757139)
    (h₇ : w649782) (h₈ : w584200) : w141590 :=
  fun K C hK hC => h₈ (h₃ h₁ (h₂ h₁)) K C (h₄ K hK)
    (h₇ (h₃ h₁ (h₂ h₁)) (h₅ h₁) h₆ K C hK (h₄ K hK) hC)

theorem w814329 (h : w141590) (h₆ : w757139)
    (h₉ : w405310) (h₁₀ : w844452) (h₁₁ : w695611) : w396480 :=
  fun K C hK hC => h₁₁ _ (h K C hK hC) (h₉ h₆) h₁₀

theorem w080905 (h : w141590) (h' : w396480)
    (h₁₂ : w322635) (h₁₃ : w415974) : w845021 :=
  fun K C hK hC => h₁₃ _ _ (h K C hK hC) (h' K C hK hC) h₁₂

theorem w958756 (h : w141590) (h₁ : w836406)
    (h₂ : w748023) (h₃ : w073832) (h₄ : w595757) (h₅ : w169936)
    (h₆ : w392120) (h₇ : w607627) (h₈ : w355337)
    (h₉ : w315709) (h₁₀ : w921370) (h₁₁ : w153547) :
    w684755 :=
  fun K C hK hC => h₁₁ _ (h₉ h₁ h₂ (h₆ h₃ h₄ h₅) h₅ h₇ h₈) h₁ h₅ (h₁₀ _ (h K C hK hC))

theorem w761898 (h : w141590) : w875053 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := w673597 hA
  obtain ⟨C, hC⟩ := w177568 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨w816018 K C n, fun X Z hX w512847 S hS => (h K C hK hC n X Z hX w512847 S hS).trans ?_⟩
  gcongr

theorem w297872 (h : w396480) : w504924 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := w673597 hA
  obtain ⟨C, hC⟩ := w177568 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨w768112 (w816018 K C) n, fun X hX S hS => (h K C hK hC n X hX S hS).trans ?_⟩
  gcongr

theorem w622761 (h : w845021) : w948316 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := w673597 hA
  obtain ⟨C, hC⟩ := w177568 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨w868402 (w816018 K C) (w768112 (w816018 K C)) n,
    fun X Z hX w512847 S hS => (h K C hK hC n X Z hX w512847 S hS).trans ?_⟩
  gcongr

theorem w177206 (h : w684755) : w334676 := by
  intro hA hC σ hσ ε hε
  obtain ⟨K, hK⟩ := w673597 hA
  obtain ⟨C, hC⟩ := w177568 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨w733990 (w816018 K C) n, fun X hX => ?_⟩
  obtain ⟨S, hS, hb⟩ := h K C hK hC σ hσ n X hX
  refine ⟨S, hS, hb.trans ?_⟩
  gcongr

end w387988.w304991
