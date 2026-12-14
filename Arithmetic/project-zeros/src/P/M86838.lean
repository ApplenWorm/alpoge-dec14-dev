module
public import P.M41141
import P.M69373
import P.M69768
import P.M77657
import P.M62594
import P.M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w920300.w047857 w920300.v795985

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

private theorem w877657 {r n : ℕ} {x y : (w131897 → Fin (r + 1) → ZMod (p ^ n)) → W.M.F} {δ δ' : ℝ}
    (h : w838105 δ x y) (hle : δ ≤ δ') : w838105 δ' x y := by
  intro E E' hE
  exact (h E E' hE).trans hle

private theorem w675615 {σ : Type} [Fintype σ] [DecidableEq σ] (S : w357961.w560388.w911996 D) {n : ℕ}
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w883580.w849085 n (A α)) {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) :
    w530770 (w883580.Cone.v896483 S n A E) (w851296 W E) = ∑ α, w883580.Cone.v296260 p n (A α) := by
  classical
  have w413653 : ∀ α, w369767 fun ω => E ω α := fun α => ((w834876 (E := fun α ω => E ω α)).1 hE).1 α
  have w721131 : ∀ α, w704569 (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have w749115 : ∀ α, w530770 (w851296 W E) (w883580.w255659 S n (A α) fun ω => E ω α) = w883580.Cone.v296260 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := w883580.Cone.w154760 hE (w413653 α) (w721131 α)
    rw [w715882 h₂ h₁]
    exact w883580.Cone.w186632 S (hA α) (w413653 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, v050344 E (w883580.w255659 S n (A α) fun ω => E ω α) :=
    fun α _ => ((w883580.Cone.w005909 S (hA α)).eqv.v062926 (w413653 α)).mono (w721131 α)
  have h := (w883580.Cone.w095176 hE (fun α => w883580.w255659 S n (A α) fun ω => E ω α) _ hfix).2
  rw [w044525]
  show w530770 _ (w381257 Finset.univ fun α => w883580.w255659 S n (A α) fun ω => E ω α) = _
  rw [w381257, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => w749115 α

private theorem w967546 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r - k + 1)) (j : ℕ) (μ : ℝ) :
    w313887 r (r - k) k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold w313887
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem w880936 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    w687120 r k (w313887 r (r - k) k f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold w687120
  split_ifs
  · exact w967546 r k f _ j μ
  · positivity

private theorem w664612 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    w208470 r k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold w208470
  exact Finset.sup_le fun k' _ => w880936 r k' f i j μ

private theorem w964477 (r : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    w229600 r f i j μ ≤ ((10 * r : ℕ) : ℝ≥0) := by
  unfold w229600
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem w975169 (r : ℕ) (f : ℝ → ℕ) : w208470 r 0 f = w687120 r 0 (w313887 r (r - 0) 0 f) := by
  funext i j μ
  simp only [w208470, zero_add, Finset.range_one, Finset.sup_singleton]

private theorem w079200 (r k : ℕ) (f : ℝ → ℕ) :
    w208470 r (k + 1) f = fun i j μ =>
      max (w208470 r k f i j μ) (w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f) i j μ) := by
  funext i j μ
  simp only [w208470]
  rw [show Finset.range (k + 1 + 1) = insert (k + 1) (Finset.range (k + 1)) by
      ext x; simp only [Finset.mem_insert, Finset.mem_range]; omega,
    Finset.sup_insert, sup_comm]

theorem w902409 (S : w357961.w560388.w911996 D) (hW : w883580.w356041) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r) (hpr : r < p)
    (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : w533285 p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (w248363 : ∀ k ≤ r, w838105 δ (w883580.Cone.v896483 S n (w687120 r k (w313887 r (r - k) k f))) (v475459 S n ϖ r 0 f))
    (h0 : ∀ E : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 E → w225675 (w962033 (v475459 S n ϖ r 0 f E)) ≤ δ)
    {E : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hE : w369767 E) :
    dist (v475459 S n ϖ r 0 f E) (w883580.Cone.v896483 S n (w229600 r f) E) ^ 2 ≤
      10 * (r + 1) * δ * (10 * r * w225675 (w851296 W E) + w225675 (v475459 S n ϖ r 0 f E) + w225675 (w883580.Cone.v896483 S n (w229600 r f) E) +
        (r + 1) * δ) := by
  have hh : Eqv (v475459 S n ϖ r 0 f) := w845786 (m := r) (k := 0) S hW hp hn hϖ hf
  have key : ∀ k, k ≤ r → w838105 (((k : ℝ) + 1) * δ) (w883580.Cone.v896483 S n (w208470 r k f)) (v475459 S n ϖ r 0 f) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [w975169]
      convert w248363 0 (Nat.zero_le _) using 1
      simp
    | succ k ih =>
      intro w370123
      obtain ⟨c, hc, w974735, w127870⟩ := w887146 (r := r) hf (k := k) (by omega)
      have hmax := w538586 S hW (ξ₁ := w208470 r k f) (ξ₂ := w687120 r (k + 1) (w313887 r (r - (k + 1)) (k + 1) f))
        (w801971 hf) (w803240 (w510778 hf)) (K := ((6 * r : ℕ) : ℝ≥0))
        (fun α i μ _ => w664612 r k f α i μ) (fun α i μ _ => w880936 r (k + 1) f α i μ)
        hc w974735 w127870 hh (ih (by omega)) (w248363 (k + 1) w370123)
      rw [w079200]
      convert hmax using 1
      push_cast
      ring
  have hT : w838105 (((r : ℝ) + 1) * δ) (w883580.Cone.v896483 S n (w229600 r f)) (v475459 S n ϖ r 0 f) := by
    have w990265 : w208470 r r f = w229600 r f := funext fun i => funext fun j => funext fun μ => w573327 i j μ
    have := key r le_rfl
    rwa [w990265] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w472162 : 0 ≤ ((r : ℝ) + 1) * δ := by positivity
  have w611901 : w838105 (((r : ℝ) + 1) * δ) (v475459 S n ϖ r 0 f) fun E => ((10 * r : ℕ) : ℝ≥0) • w851296 W E :=
    w877657 (w577208 S hW hp hn hϖ hf) w472162
  have w918091 : ∀ E : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 E → w225675 (w962033 (v475459 S n ϖ r 0 f E)) ≤ ((r : ℝ) + 1) * δ :=
    fun E hE => (h0 E hE).trans (le_mul_of_one_le_left hδ (by linarith))
  have w137697 := w273130 S hW (b := w229600 r f) (w813479 hf) (K := ((10 * r : ℕ) : ℝ≥0))
    (fun α i μ _ => w964477 r f α i μ) hh w472162 hT w611901 w918091 hE
  have hm : w530770 (v475459 S n ϖ r 0 f E) (w851296 W E) = w530770 (w883580.Cone.v896483 S n (w229600 r f) E) (w851296 W E) := by
    rw [w894252 S hW hp hn hϖ hf hE, w675615 S (w813479 hf) hE, ← w216873 (r := r) hf]
    rfl
  rw [hm, sub_self, mul_zero, zero_add] at w137697
  rw [dist_comm]
  convert w137697 using 1
  push_cast
  ring

end w920300.v359527
