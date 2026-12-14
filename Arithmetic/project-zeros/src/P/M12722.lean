module
public import P.M25431
public import P.M85243
public import P.M26956
public import P.M38826
public import P.M84256
public import P.M52893
public import P.M81327
public import P.M27767
public import P.M30268
public import P.M92413
public import P.M37323
public import P.M88122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w636875.w124906

open w883580 w357961 w357961.w080701 w903466 w920300

private theorem w403833 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' w856897 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (w856897 α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
    (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)) (hU : w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    w369767 (fun ω k => w606825 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (w856897 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((w856897 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := w357961.w075803.w110713.w523873 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (w606825 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, w606825]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact w572606 h1

theorem w114818 (hH : w416668) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)]
      (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) →
      (∀ j, ∀ X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1), w369767 (fun ω k => X k ω) →
        N * ∑ α ∈ A j, w942090 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.w726261 (Q j) (w.w300709 N J X) (w.v017853 N (w887499 sc g) Ω (Q j) (A j) X)) →
    ∀ (w856897 : σ → ℕ) [∀ α, NeZero (w856897 α)], (∀ α ∈ ch, w856897 α = w484347 Q A α) →
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : w131897 → v476208 N ch q w856897) (Z : w131897 → w441683 N ch q q'), w369767 (v908891 C Z) →
    ∀ (y₀ : w.A.M.F) (ε Hx : ℝ), 0 ≤ ε →
      dist y₀ (w.w300709 N J fun k ω => v482624 N ch q q' w856897 (C ω, Z ω) k) ≤
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      w225675 (w851296 w.A.tow058570 C) ^ 2 ≤ Hx →
    ∀ j, N * ∑ α ∈ A j, w942090 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 -
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * w887499 sc g * Real.sqrt Hx ≤
      w.w726261 (Q j) y₀ ((w887499 sc g).toNNReal • w851296 w.A.tow058570 C) := by
  obtain ⟨c₀, hR⟩ := w158483 hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z w160648 σ _ _ N a q Ω _ w617340 J ch q' _ m Q A hQ w869645 hA hyp w856897 _ w815254 w854262 C Z w858106 y₀ ε Hx
    hε hy₀ w708344 j
  obtain ⟨X₁, E, X', hU, hrm, w707145, -, -⟩ := w636875.w612520 N ch q q' w856897 w C Z w858106
  have hUV : w369767 (fun ω k => w606825 ch X₁ E X' k ω) := w403833 ch X₁ E X' hU
  have h1 := hyp j (w606825 ch X₁ E X') hUV
  have h2 := hR c hc w hw sc g S z w160648 σ N a q Ω w617340 J ch q' w856897 m Q A hQ w869645 hA w815254 w854262 X₁ E X' hU j
  rw [← w707145] at h2
  have w363308 : w.w300709 N J (fun k ω => v482624 N ch q q' w856897 (C ω, Z ω) k) = w.w300709 N J (w606825 ch X₁ E X') := by
    congr 1; funext k ω; exact hrm k ω
  rw [w363308] at hy₀
  set y := w.w300709 N J (w606825 ch X₁ E X') with hy
  set t : ℝ := w887499 sc g with ht
  set x := t.toNNReal • w851296 w.A.tow058570 C with hx
  have w846707 : 0 ≤ t := by
    rw [ht]; unfold w887499
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) g.w751549.le) (Real.exp_pos _).le
  have hxm : x.v463997 = 0 := by
    rw [hx, w560912.w064075, w538099 w.A.tow058570 (w063112.w812984 w858106).1, mul_zero]
  have key := ((w.A.pl (Q j)).w453492 y y₀).2.2.2.2 ((w.A.pl (Q j)).v885041 x) v887503.o
    ((w.A.pl (Q j)).w453492 x x).2.1 (w.A.pl (Q j)).w464316
  simp only [(w.A.pl (Q j)).w206923, sub_zero] at key
  rw [(w.A.pl (Q j)).w128974, w738729 hxm] at key
  have hc' : dist y.w219048 y₀.w219048 ≤ dist y y₀ := w560912.w473092 (w280452 w.A) y y₀
  have w484146 : w225675 (w851296 w.A.tow058570 C) ≤ Real.sqrt Hx := by
    have := Real.abs_le_sqrt w708344
    rwa [abs_of_nonneg (w903466.w603083 _)] at this
  have hnx : w225675 x = t * w225675 (w851296 w.A.tow058570 C) := by
    rw [hx, w903466.w889675, Real.coe_toNNReal _ w846707]
  have hd : dist y y₀ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by rw [dist_comm]; exact hy₀
  have w728137 : dist y.w219048 y₀.w219048 * w225675 x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    rw [hnx]
    calc dist y.w219048 y₀.w219048 * (t * w225675 (w851296 w.A.tow058570 C))
        ≤ (ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) * (t * Real.sqrt Hx) :=
          mul_le_mul (hc'.trans hd) (mul_le_mul_of_nonneg_left w484146 w846707)
            (mul_nonneg w846707 (w903466.w603083 _)) (mul_nonneg hε (Real.sqrt_nonneg _))
      _ = ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by ring
  have hb : w.w726261 (Q j) y x - w.w726261 (Q j) y₀ x ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * t * Real.sqrt Hx := by
    unfold w178017.w726261
    exact (le_abs_self _).trans (key.trans w728137)
  linarith

end w920300.w636875.w124906
