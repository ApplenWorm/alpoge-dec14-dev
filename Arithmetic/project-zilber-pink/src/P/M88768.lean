module
public import P.M54430
import P.M54359
import P.M91812
import P.M47207
import P.M01722
import P.M09290

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem w406658 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207)
    (E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω) :
    dist (v812354 p N (w072395 (w839212 S n b E none (some (.inr j)))) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.v896483 S n b fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) ≤ 2 * w139207 * T := by
  have w713276 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, w839212 S n b E none (some (.inr j)) s = Cone.v896483 S n b (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro s
    unfold w839212 w026286
    congr 1
    funext ω α
    by_cases h : α = none
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hac : ∀ i, ∀ μ ∈ w357961.w560388.v383305 p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ w357961.w560388.v383305 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (w328243 m μ h0).2
  have w183210 : ∀ v ∈ N, v ≠ OnePoint.infty := fun v w573381 h => w814082 (h ▸ w573381)
  have w512847 : Indep (fun ω α => E α ω) (fun _ : w131897 => ()) := w357961.w080701.v724198.w873154 hE.1
  have hy : ∀ v ∈ N, v050344 (fun _ : w131897 => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => w357961.w080701.v887503.w918122 _
  have hL : ∀ r, v812354 p N (w072395 (w839212 S n b E none (some (.inr j)))) r =
      v812354 p N (fun v => Cone.v896483 S n b (fun ω => Function.update
        (fun α => E α ω) none (w339665 (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
          (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine w357961.w080701.w714229.w996528 N r fun v w573381 => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd w573381 w814082
    | coe w =>
      rw [w357961.w903466.w360789]
      show w839212 S n b E none (some (.inr j)) (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.w518974 N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t)
    with hA'
  have w423081 : v812354 p N (w072395 (w839212 S n b E none (some (.inr j)))) OnePoint.infty =
      (N.card : ℝ≥0) • Cone.v896483 S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) := by
    rw [hL]
    refine (Cone.w989831.w747675 S hW hb w713276 hac hk hd w183210 hE w512847 hy).trans ?_
    rw [w357961.w080701.w714229.w971349, w357961.w903466.w360789]
  have hA : ∀ β, w849085 n (A' β) := w715836 hW hb w713276 hk hsupp hac hd
  have hU : w369767 fun ω α => E (Equiv.swap none (some (.inr j)) α) ω :=
    Cone.w989831.w976986 hE _ _
  have key := Cone.w908778 S hA hb hU
  have w800729 := w179440 hW hT hn hb w713276 hk hhi hac w328243 hlo hlh
  rw [w423081, w357961.w903466.v039638, NNReal.coe_natCast]
  have hX := dist_nonneg (x := Cone.v896483 S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
    (y := Cone.v896483 S n b (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
  rw [← key, Real.sqrt_sq hX] at w800729
  exact w800729

end w883580.Field
