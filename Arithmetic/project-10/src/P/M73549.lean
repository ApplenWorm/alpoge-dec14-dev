module
public import P.M83014

@[expose] public section

namespace w387988

open Filter Topology

def w685268 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((w103294 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(w026787 A B)^[m] (v b)‖ +
          3 * j * C * w444119 A B)

def w495647 : Prop := w647439 → w648901 → w685268

def w550305 : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ p : ℕ, p.Prime →
    ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ), j ≤ m → (∀ b, IsCoprime (v b 0) (v b 1)) →
      (w103294 A B j v).det ≠ 0 →
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m *
            (padicValNat p (Int.gcd ((w026787 A B)^[m] (v b) 0) ((w026787 A B)^[m] (v b) 1)) : ℝ) -
          3 * j * (padicValInt p (4 * w160820 A B) : ℝ)) ≤
          (padicValInt p (w103294 A B j v).det : ℝ)

def w870023 : Prop := w648901 → w550305

def w352171 : Prop :=
  w003640 → w657579 → w648901 → w685268 → w550305 → w941190 →
    w759418 → w781043 → w430640

def w698361 : Prop :=
  w003640 → w657579 → w648901 → w647439 → w311496

theorem w193294 (hU : w495647) (hL : w870023)
    (hP : w352171) : w120704 :=
  fun hC hF w635249 hA w449987 hDiv hN ↦ hP hC hF w635249 (hU hA w635249) (hL w635249) w449987 hDiv hN

end w387988
