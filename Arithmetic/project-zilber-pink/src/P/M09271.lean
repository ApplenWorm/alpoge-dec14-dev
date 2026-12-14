module

public import P.M69870
public import P.M01645
public import P.M47207

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112 w357961.w560388 w903466 w904492 w883580.Cone

section w930574
variable {σ Γ : Type} [Fintype σ] [DecidableEq σ]

theorem w642949 (F : w131897 → σ → Γ) (hF : ∀ α, Loc fun ω => F ω α) : H F ≤ ∑ α, H fun ω => F ω α := by
  have key : ∀ s : Finset σ, H (fun ω (x : s) => F ω x) ≤ ∑ α ∈ s, H fun ω => F ω α := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hc : Loc fun _ : w131897 => () := ⟨∅, fun _ _ _ => rfl⟩
      have h0 := w304879 hc ()
      have hpr : v780494 (fun _ : w131897 => () ≠ ()) = 0 := by simp [v780494]
      rw [hpr] at h0
      simp only [Real.binEntropy_zero, zero_mul, add_zero] at h0
      have h1 : H (fun ω (x : (∅ : Finset σ)) => F ω x) ≤ H fun _ : w131897 => () :=
        w899499 hc fun ω ω' _ => funext fun x => absurd x.2 (Finset.notMem_empty _)
      simpa using h1.trans h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hs : Loc fun ω (x : s) => F ω x := Loc.v361912 (Z := fun (x : s) ω => F ω x) fun x => hF x
      have w990265 : w704569 (fun ω (x : (insert a s : Finset σ)) => F ω x)
          (v908891 (fun ω => F ω a) fun ω (x : s) => F ω x) := by
        intro ω ω' h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        funext ⟨x, hx⟩
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · exact h1
        · exact congrFun h2 ⟨x, hx'⟩
      calc H (fun ω (x : (insert a s : Finset σ)) => F ω x)
          ≤ H (v908891 (fun ω => F ω a) fun ω (x : s) => F ω x) := w899499 ((hF a).v908891 hs) w990265
        _ ≤ H (fun ω => F ω a) + H (fun ω (x : s) => F ω x) := w011795 (hF a) hs
        _ ≤ _ := by linarith
  calc H F ≤ H (fun ω (x : (Finset.univ : Finset σ)) => F ω x) :=
        w899499 (Loc.v361912 (Z := fun (x : (Finset.univ : Finset σ)) ω => F ω x) fun x => hF x)
          fun ω ω' h => funext fun α => congrFun h ⟨α, Finset.mem_univ α⟩
    _ ≤ _ := key _

theorem w259887 {m : ℕ} [NeZero m] {i j : σ} (hij : i ≠ j) {E : σ → w131897 → ZMod m}
    (hE : w369767 fun ω α => E α ω) (s : ZMod m) : w369767 fun ω α => w026286 E i j s α ω := by
  let e : (σ → ZMod m) ≃ (σ → ZMod m) :=
    { toFun := fun x => Function.update x i (x i + s * x j)
      invFun := fun x => Function.update x i (x i - s * x j)
      left_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h]
      right_inv := fun x => by
        funext α
        by_cases h : α = i
        · subst h; simp [Function.update_of_ne hij.symm]
        · simp [Function.update_of_ne h] }
  have h := w523873 hE e
  convert h using 1
  funext ω α
  by_cases h : α = i
  · subst h; simp [e, w026286, Function.update_of_ne hij.symm]
  · simp [e, w026286, Function.update_of_ne h]

end w930574

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w125577 {n : ℕ} (b : σ → ℕ → ℝ → ℝ≥0) (hb : ∀ α, w849085 n (b α)) {ϱ : ℝ≥0}
    (w041845 : ∀ α, ∀ μ ∈ v383305 p, b α 0 μ ≤ ϱ) {i j : σ} (hij : i ≠ j) {E E'' : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) (w005286 : w369767 fun ω α => E'' α ω) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ (s : ZMod (p ^ n)) α, v780494 (fun ω => w026286 E i j s α ω ≠ w026286 E'' i j s α ω) ≤ ε)
    (s : ℤ) :
    dist (w839212 S n b E i j s) (w839212 S n b E'' i j s) ≤
      4 * ϱ * (√(Fintype.card σ) * w176568 ε (n * Real.log p)) := by
  have h₁ := w259887 hij hE (s : ZMod (p ^ n))
  have h₂ := w259887 hij w005286 (s : ZMod (p ^ n))
  refine (w979182 S hb w041845 h₁ h₂).trans ?_
  gcongr
  rw [w176568, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hloc : ∀ α, Loc fun ω => w026286 E i j (s : ZMod (p ^ n)) α ω -
      w026286 E'' i j (s : ZMod (p ^ n)) α ω := fun α =>
    (h₁.1.v908891 h₂.1).comp fun x : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) => x.1 α - x.2 α
  refine (w642949 _ hloc).trans ?_
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have w463900 : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  calc ∑ α, H (fun ω => w026286 E i j (s : ZMod (p ^ n)) α ω - w026286 E'' i j (s : ZMod (p ^ n)) α ω)
      ≤ ∑ _α : σ, (Real.binEntropy ε + ε * (n * Real.log p)) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (w304879 (hloc α) 0).trans ?_
        have hq : v780494 (fun ω => w026286 E i j (s : ZMod (p ^ n)) α ω -
            w026286 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) ≤ ε := by
          simpa only [ne_eq, sub_eq_zero] using h (s : ZMod (p ^ n)) α
        have w190203 : 0 ≤ v780494 (fun ω => w026286 E i j (s : ZMod (p ^ n)) α ω -
            w026286 E'' i j (s : ZMod (p ^ n)) α ω ≠ 0) := by
          unfold v780494; exact MeasureTheory.measureReal_nonneg
        rw [hcard]
        gcongr
        exact Real.binEntropy_strictMonoOn.monotoneOn ⟨w190203, by linarith⟩ ⟨hε, by linarith⟩ hq
    _ = Fintype.card σ * (Real.binEntropy ε + ε * (n * Real.log p)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w488301 {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p))) (z z' : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) :
    w225675 (v812354 p N z r) ^ 2 - w225675 (v812354 p N z' r) ^ 2 ≤
      (∑ v ∈ N, dist (z v) (z' v)) * ∑ v ∈ N, (w225675 (z v) + w225675 (z' v)) := by
  have hd := w714229.w928192 N r (z := z) (z' := z')
  have hn : ∀ y : OnePoint (ZMod p) → M.F, w225675 (v812354 p N y r) ≤ ∑ v ∈ N, w225675 (y v) := fun y => by
    have h := w714229.w928192 N r (z := y) (z' := fun _ => 0)
    rw [w714229.w971349] at h
    exact h
  have ha := hn z
  have hb := hn z'
  have h0 : 0 ≤ w225675 (v812354 p N z' r) := dist_nonneg
  have w918091 : 0 ≤ w225675 (v812354 p N z r) := dist_nonneg
  have w631905 : w225675 (v812354 p N z r) - w225675 (v812354 p N z' r) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
    have := dist_triangle (v812354 p N z r) (v812354 p N z' r) 0
    unfold w225675
    linarith
  rw [Finset.sum_add_distrib]
  have hD : 0 ≤ ∑ v ∈ N, dist (z v) (z' v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_right w631905 (add_nonneg w918091 h0), mul_le_mul_of_nonneg_left (add_le_add ha hb) hD]

end w883580
