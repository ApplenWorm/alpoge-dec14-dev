module
public import P.M90321
public import P.M57924

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w689905 (w : w178017 L) (ω : v052466) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : Fin 2 → w131897 → 𝓞 L) :
    w.w463243 ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (Ext.IsRat.v665726).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.w899016 P hP
  have hz : w.v886128.v896483 P n ((0 : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0) P) E = 0 := w.v886128.w469567 P h7 hE.1
  rw [hz]
  change w225675 (w.v040221 P 0) ≤ 0
  unfold w178017.v040221
  split_ifs
  · rw [(v166225.w194888 _ _ 0).2, w986523]
  · rw [w986523]

private theorem w166362 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → Fin 2 → ℕ → ℝ → ℝ≥0}
    {V : Fin 2 → w131897 → 𝓞 L} {B B' e e' : ℝ} (h : w.w463243 ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.w463243 ω S n a V B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono le_rfl hB, hf, hs.trans he, hd⟩

theorem w178017.w793105 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {V : Fin 2 → w131897 → 𝓞 L} {γ : ℝ → ℝ} (w418518 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, v872073 γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.w620358 ω S G n V)
    (w424931 : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.w463243 ω S n (fun _ => ![v872073 γ e r, v872073 γ e r]) V B e' →
        w.w463243 ω S n (fun _ => ![w321511 γ e (v872073 γ e r), w136937 e (v872073 γ e r)]) V (B + h) (e' + 2 / S)) :
    w.w463243 ω S n (fun _ => ![v872073 γ e N, v872073 γ e N]) V (N * (h + S ^ 30)) (4 * N / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hT : 0 ≤ h + S ^ 30 := add_nonneg hh (pow_nonneg hS.le 30)
  have key : ∀ r, r ≤ N →
      w.w463243 ω S n (fun _ => ![v872073 γ e r, v872073 γ e r]) V (r * (h + S ^ 30)) (4 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : (fun _ : Nat.Primes => ![v872073 γ e 0, v872073 γ e 0]) = 0 := by
        rw [w659204]
        funext P k
        fin_cases k <;> rfl
      rw [h0]
      exact w166362 (w689905 w ω hS.le n V) (by simp) (by simp)
    | succ r ih =>
      intro hr
      have hrN : r < N := by omega
      have hr1 : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
      have hB0 : 0 ≤ (r : ℝ) * (h + S ^ 30) := mul_nonneg (Nat.cast_nonneg r) hT
      have hBN : (r : ℝ) * (h + S ^ 30) + h + S ^ 30 ≤ N * (h + S ^ 30) := by
        have := mul_le_mul_of_nonneg_right hr1 hT
        linarith
      have w938736 : 0 ≤ S ^ 30 := pow_nonneg hS.le 30
      have h1 := ih (by omega)
      have h2 := w424931 r hrN _ _ hB0 (by linarith) le_rfl h1
      have hzr := hz r hrN
      have w700477 : ∀ i μ, ((w321511 γ e (v872073 γ e r) i μ : ℝ≥0) : ℝ) ≤ S := by
        intro i μ
        rw [w328801]
        refine (w825613.w346709 (fun j => w825613.w948347 (hγ μ) he₀ r j) (hγ μ) he₀ (by positivity) i).trans ?_
        linarith
      have he1 : 4 * (r : ℝ) / S + 2 / S ≤ 1 := by
        rw [← add_div, div_le_one hS]
        linarith
      have h3 := hswap _ _ _ _ (w850905 w418518 hγ he₀ hi₀ hzr) (w661527 w418518 hγ he₀ hi₀ hzr) w700477
        (w880348 he₀ r) (by linarith) he1 h2
      rw [w466351] at h3
      exact w166362 h3 (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  exact key N le_rfl

theorem w178017.w819947 (w : w178017 L) {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {V : Fin 2 → w131897 → 𝓞 L} {γ : ℝ → ℝ} (w418518 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he₀ : 0 ≤ e)
    (he : e ≤ 1) {N i₀ : ℕ} (hi₀ : i₀ + 1 ≤ n) (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, v872073 γ e r i μ = 0)
    (hN : 4 * (N : ℝ) + 2 ≤ S) {h : ℝ} (hh : 0 ≤ h) (hG : N * (h + S ^ 30) ≤ G) (hswap : w.w620358 ω S G n V)
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (w358325 : w.w990484 ω S G n V β q)
    (w424931 : ∀ r < N, ∀ B e', 0 ≤ B → B ≤ G → e' ≤ 4 * r / S →
      w.w463243 ω S n (fun _ => ![v872073 γ e r, v872073 γ e r]) V B e' →
        w.w463243 ω S n (fun _ => ![w321511 γ e (v872073 γ e r), w136937 e (v872073 γ e r)]) V (B + h) (e' + 2 / S)) :
    w.v753664 ω S n (fun _ (_ : Unit) => v872073 γ e N) β (fun _ : Unit => q) (N * (h + S ^ 30) + S ^ 30)
      ((4 * N + 1) / S) := by
  have hS : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hA := w.w793105 hreg w418518 hγ he₀ he hi₀ hz hN hh hG hswap w424931
  have hst : w849085 n (v872073 γ e N) := w457645 w418518 hγ he₀ hi₀ (w952572 he₀ hz)
  have w700477 : ∀ i μ, ((v872073 γ e N i μ : ℝ≥0) : ℝ) ≤ S := by
    intro i μ
    rw [w608685]
    have := w825613.w948347 (hγ μ) he₀ N i
    linarith
  have he1 : 4 * (N : ℝ) / S ≤ 1 := by
    rw [div_le_one hS]
    linarith
  have hx := w358325 _ _ _ _ hst hst w700477 le_rfl hG he1 hA
  rw [add_div]
  exact hx

end w883580.Field.v690086
