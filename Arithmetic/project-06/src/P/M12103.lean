import P.M89658
import P.M40766
import P.M11885

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)

namespace w045280

variable {A : v166225} {n : ℕ} {K : v479324 A n}

theorem w104751 (hK : K.w306008) :
    √(4 * (K.k * K.ρ₀) * K.S.η) ≤ K.k * K.w485201 60 / 3 ∧
      √(2 * K.k * (n * K.S.κ)) ≤ K.k * K.w485201 60 / 3 := by
  obtain ⟨w699658, -⟩ := hK.nodes
  obtain ⟨w413192, w784983, -, w194284⟩ := hK.w456294
  have hQ := hK.w311877
  have w477903 := hK.w654653 60
  have w630859 : (K.Q : ℝ) ^ 122 ≤ K.k := by exact_mod_cast w699658
  have w578897 : (1 : ℝ) ≤ K.k := (hK.v523752 122).trans w630859
  have he := hK.w317451 60
  have w401770 : (0 : ℝ) ≤ K.ρ₀ := Nat.cast_nonneg _
  have hsq : (36 : ℝ) * K.ρ₀ ≤ K.w485201 60 ^ 2 := by
    have w911673 := Real.sq_sqrt w401770
    nlinarith [Real.sqrt_nonneg (K.ρ₀ : ℝ)]
  have hη := K.S.w890138
  have w387727 := hK.w224968
  have w029414 : 0 ≤ K.k * K.w485201 60 / 3 := by positivity
  refine ⟨Real.sqrt_le_iff.2 ⟨w029414, ?_⟩, Real.sqrt_le_iff.2 ⟨w029414, ?_⟩⟩
  · have h1 : 4 * (K.k * K.ρ₀) * K.S.η ≤ 4 * (K.k * K.ρ₀) := by
      have : 0 ≤ 4 * ((K.k : ℝ) * K.ρ₀) := by positivity
      nlinarith
    have h2 : 4 * ((K.k : ℝ) * K.ρ₀) ≤ 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) := by
      have : (K.k : ℝ) ≤ (K.k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3 : 4 * ((K.k : ℝ) ^ 2 * K.ρ₀) ≤ (K.k * K.w485201 60 / 3) ^ 2 := by
      have : (0 : ℝ) ≤ (K.k : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  ·
    have w605702 : K.lam = (K.Q : ℝ) ^ 60 * K.w485201 60 := by
      rw [hK.w576254 (a := 60) (i := 0) (j := 60) rfl, v479324.w306008.w962076]
    have hnk := hK.w086607
    rw [w605702] at hnk
    have w567208 : (K.Q : ℝ) ^ 122 = (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 := by ring
    have w376242 : 18 * (2 / 5 * (K.Q : ℝ)) ≤ (K.Q : ℝ) ^ 2 := by nlinarith
    have w238992 : 0 ≤ ((K.Q : ℝ) ^ 60 * K.w485201 60) ^ 2 := sq_nonneg _
    have key : 18 * (n * K.S.κ) ≤ K.k * K.w485201 60 ^ 2 := by
      calc 18 * (n * K.S.κ) ≤ 18 * (2 / 5 * K.Q * ((K.Q : ℝ) ^ 60 * K.w485201 60) ^ 2) := by linarith
        _ = 18 * (2 / 5 * (K.Q : ℝ)) * ((K.Q : ℝ) ^ 60) ^ 2 * K.w485201 60 ^ 2 := by ring
        _ ≤ (K.Q : ℝ) ^ 2 * ((K.Q : ℝ) ^ 60) ^ 2 * K.w485201 60 ^ 2 := by
          gcongr
        _ = (K.Q : ℝ) ^ 122 * K.w485201 60 ^ 2 := by rw [w567208]
        _ ≤ K.k * K.w485201 60 ^ 2 := by gcongr
    have w532320 : (0 : ℝ) ≤ K.k := by positivity
    calc 2 * K.k * (n * K.S.κ) = K.k * (18 * (n * K.S.κ)) / 9 := by ring
      _ ≤ K.k * (K.k * K.w485201 60 ^ 2) / 9 := by gcongr
      _ = (K.k * K.w485201 60 / 3) ^ 2 := by ring

theorem w865472 (hK : K.w306008) :
    4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η + 2 * K.k * (5 * K.J) ≤ K.μ := by
  obtain ⟨-, w615223, -, -, -, -, -, w298106⟩ := hK.nodes
  have w432886 : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ K.ρ := by exact_mod_cast w615223
  push_cast at w432886
  have hη := K.S.w890138
  have w387727 := hK.w224968
  have hD := hK.w578368
  have w227209 := hK.low.2.2.1
  have w275207 := hK.w456622.2.2
  have w815241 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 20 := by
    simpa using hK.w189020 (i := 0) (j := 20) (by norm_num)
  have w401770 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hμ := hK.w837146
  have hk : (K.k : ℝ) ≤ K.k * K.ρ₀ := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨w413192, w784983, -⟩ := hK.w456294
      exact_mod_cast le_trans w784983 (le_trans (Nat.le_mul_of_pos_left _ (hK.w078410 45)) w413192)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  have w760471 : 100 * (K.ρ * K.D₀) ≤ K.S.η * K.μ :=
    (mul_le_mul_of_nonneg_right w815241 (mul_nonneg w401770 hD.le)).trans w275207
  have w679658 : K.S.η * K.μ ≤ K.μ := mul_le_of_le_one_left hμ w387727
  have h1 : 4 * (K.k * K.ρ₀) * (2 * K.D₀) / K.S.η ≤ K.μ / 2 := by
    rw [div_le_iff₀ hη]
    nlinarith
  have h2 : 2 * K.k * (5 * K.J) ≤ K.μ / 2 := by
    have : (K.k : ℝ) * K.J ≤ K.ρ * K.D₀ := by
      have w513829 := hK.w705503
      nlinarith
    nlinarith
  linarith

end w045280

open w045280 in
theorem w095422 : w756607 := by
  intro w072617 _ w727026 fibre A n K hK 𝒜 σ _ _ _ _ Z w w' α γ a y N g φ hloc w713276 w425870 hinj w729679 w181829
    hrep hframe w495259
  obtain ⟨hfin, w833458, w215061⟩ := w181829
  obtain ⟨w699658, w615223, w352744, w269587, -, w072677, w220658, w298106⟩ := hK.nodes
  have w578897 : 1 ≤ K.k := le_trans (hK.w078410 122) w699658
  have w201816 : ∀ v, A.D (g v • y) = A.D y := fun v => A.w316874 (g v) hfin
  obtain ⟨C⟩ := K.S.w727006.w482450.w701285 K.k K.ρ₀ K.k N (fun v => g v • y) hinj w729679 w578897
    fun v => ⟨hfin.v481252 (g v), w352097.w028290 w833458 (g v)⟩
  have hsum : ∑ v, A.D (g v • y) = K.k * A.D y := by simp [w201816]
  refine ⟨C, hsum, fun s hs hsN => ?_⟩
  have w513829 := hK.w388164
  have w341762 := hK.w578368
  have w227209 := hK.low.2.2.1
  have w653026 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hK.w886673
  have w432886 : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast w615223
  have w108338 : (0 : ℝ) ≤ K.k * K.ρ₀ := by positivity
  have w026999 : (K.k : ℝ) * A.D y ≤ K.D₀ :=
    (mul_le_mul_of_nonneg_left w215061 (Nat.cast_nonneg _)).trans w352744
  have w356229 : (K.k : ℝ) ≤ K.J := by
    have : (1 : ℝ) ≤ K.ρ₀ := by
      obtain ⟨w413192, w784983, -⟩ := hK.w456294
      exact_mod_cast le_trans w784983 (le_trans (Nat.le_mul_of_pos_left _ (hK.w078410 45)) w413192)
    nlinarith [(Nat.cast_nonneg K.k : (0 : ℝ) ≤ K.k)]
  refine ⟨?_, ?_⟩
  ·
    obtain ⟨hf, hl, hd⟩ := K.S.w727006.w482450.height C s hsN
    refine ⟨hf, hl.mono (w615223.trans (Nat.le_mul_of_pos_left _ two_pos)), hd.trans ?_⟩
    rw [hsum]
    have h1 : 4 * ((K.k : ℝ) * K.ρ₀) ^ 2 * w168457 s ≤ 12 * (K.ρ : ℝ) ^ 2 * K.J := by
      have hsq : ((K.k : ℝ) * K.ρ₀) ^ 2 ≤ (K.ρ : ℝ) ^ 2 := pow_le_pow_left₀ w108338 w432886 2
      nlinarith [sq_nonneg ((K.k : ℝ) * K.ρ₀)]
    have h2 : 2 * ((K.k : ℝ) * K.ρ₀) * w848556 A.F ≤ 2 * K.ρ * K.J := by
      have := hK.field.1
      nlinarith
    have w353376 : (K.ρ : ℝ) ≤ (K.ρ : ℝ) ^ 2 := by nlinarith
    have w632629 : (0 : ℝ) ≤ K.J := by linarith
    have h3 : 2 * (K.ρ : ℝ) * K.J ≤ 2 * (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right w353376 w632629]
    have h4 : K.J ≤ (K.ρ : ℝ) ^ 2 * K.J := by
      nlinarith [mul_le_mul_of_nonneg_right (w653026.trans w353376) w632629]
    push_cast
    linarith
  ·
    have e : ((100 : ℕ) : ℝ) * K.π - K.π = (99 : ℕ) * K.π := by push_cast; ring
    have w264725 : K.S.w953472 ((1 : ℕ) * K.μ) fun P => w999350 P w' ∧ ∀ v, K.S.w557519 P Z
        (w025540 (fun _ : Unit => α) (fun _ => γ) (fun _ => (N v : A.v129527)) w') a (g v • y) (K.w485201 60)
          ((99 : ℕ) * K.π) :=
      (w072617 K.S).mono hrep.2 le_rfl fun P hP hR => ⟨hframe P, fun v => by
        simpa only [e] using (w727026 K.S P Z w a y _ _ hP hR).carry Z (φ v) _ (g v) K.π hloc
          (w495259 v).1 (w495259 v).2⟩
    have w642015 : Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
      rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h
      · rfl
      · exact absurd h w713276
      · exact absurd h.symm w713276
      · rfl
    have w749115 : ∑ _β : Unit, (v296260 n K.S.κ (fun j => a (α, j)) - v296260 n K.S.κ fun j => a (γ, j)) ≤
        n * K.S.κ := by
      simpa using (w439130.E.v902892.w169684.2.2.2.2.2.2.2.2 n K.S.κ _ _ K.S.w963999 w425870).2
    have hX : ∑ v, A.D (g v • y) + w993491 K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      rw [hsum]
      linarith
    have hT : w168457 s + K.k + 1 ≤ 5 * K.J := by linarith
    have w534835 := fibre K.S Z w' a (fun _ : Unit => α) (fun _ => γ) C s (K.w485201 60) ((99 : ℕ) * K.π)
      ((1 : ℕ) * K.μ) (2 * K.D₀) (5 * K.J) (n * K.S.κ) w642015 (fun _ => w425870) w749115 hsN w269587 hX hT
      w264725
    obtain ⟨hη₁, hη₂⟩ := w104751 hK
    have hm := w865472 hK
    refine (w072617 K.S).mono w534835 ?_ fun P _ hR => ⟨hR.1, fun E hE => (hR.2 E hE).trans ?_⟩
    · push_cast
      linarith
    · have : (0 : ℝ) ≤ K.k * K.w485201 60 := mul_nonneg (Nat.cast_nonneg _) (hK.w317451 60).le
      linarith

end w439130.w906888.w682013.v992012
