module
public import P.M34956
public import P.M24516
public import P.M17626
public import P.M03355
import P.M71925

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w357961.w080701 w357961.w560388 w903466 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
theorem w079727 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ w139207 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (w242877 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω) (s : Option ℤ) (hs : w702647 p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : w131897 → Θ) (w512847 : w369767 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (w050955 : i ∉ A) (w257781 : j ∉ A) (w568087 : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : v780494 (fun ω => w798301 E i j s ω ≠ w568087 (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, v780494 (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ w139207) :
    let x := w839212 S n b E i j
    ∀ r, w225675 (v812354 p N (w072395 x) r) ^ 2 + 2 * N.card * w617411 p n b i j A t -
        w400455 w139207 T τ (Fintype.card I) N.card ≤
      w225675 (v812354 p (insert (w702647 p s) N) (Function.update (w072395 x) (w702647 p s) (t • w851296 W Z)) r) ^ 2 := by
  dsimp only
  intro r
  obtain ⟨E'', L, L', Δ, Z', hU, hF, w418712, w004698, h1, h2⟩ :=
    w605678 S b N hW hT hn hij hcard hb w536209 hsupp hint w814082 hk w328243 hτ w242877 E hE s hs Z w512847 hΘ A
      w050955 w257781 w568087 κ hL hA t ht
  have hint' : ∀ m, ∀ μ ∈ v383305 p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ := fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ v383305 p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b i m μ : ℝ) - b j m μ = 0
    · left
      exact NNReal.coe_injective (sub_eq_zero.mp h0)
    · right
      exact ⟨(w328243 m μ h0).2.1, (w328243 m μ h0).2.2⟩
  have hex := w427848 S i j b N hW hij hb hint' hd w814082 hk E'' hU hs hF w418712 A w050955 w257781 w004698 t r
  have hnum := w822923 hW hT hn (hb i) (hb j) (fun m μ => w536209 i m μ) (hsupp i) hint N hk w328243 t ht
  simp only [w769942.w400087] at hex ⊢
  have hφ : 0 ≤ w176568 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    unfold w176568
    exact Real.sqrt_nonneg _
  have hK : 1 ≤ 1 + (N.card : ℝ) ^ 2 * w176568 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    have := mul_nonneg (sq_nonneg (N.card : ℝ)) hφ
    linarith
  have w216720 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hB : 0 ≤ w139207 ^ 2 := sq_nonneg _
  have h4 : w139207 ^ 2 * T ^ 2 ≤ w139207 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left w216720 hB
  have h5 : w139207 ^ 2 * T ^ 4 ≤ w139207 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * w176568 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hK
  have w686054 : 2 * (10 ^ 3 * w139207 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * w176568 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2))) + 100 * w139207 ^ 2 * T ^ 2 ≤
      w400455 w139207 T τ (Fintype.card I) N.card := by
    unfold w400455
    nlinarith
  unfold w617411
  linear_combination h1 + hex + h2 + 2 * hnum + w686054

end w883580.Field
