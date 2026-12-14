module
public import P.M43210
public import P.M30952
import P.M59085
import P.M92068
import P.M44795
import P.M91336
import P.M52599
public import P.M73987

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : w131897 → σ → ZMod (p ^ n)}

theorem w489683 (hW : w356041) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c)
    (hac : ∀ i, ∀ μ ∈ v383305 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ v383305 p, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : w369767 (v908891 E₁ E₂)) {Δ : Type} {Z : w131897 → Δ} (w222497 : Indep (v908891 E₁ E₂) Z) {y : Fin k → W.M.F}
    (hy : ∀ i, v050344 Z (y i)) (s : ℤ) :
    w512847 p u (fun i => (w255659 S n a (fun ω => E₁ ω + (u i : ZMod (p ^ n)) * E₂ ω) ⊞₂ w255659 S n c E₂) ⊞₂ y i) s =
      (k : ℝ≥0) • (w255659 S n (a - w518974 k a c) (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂
        w255659 S n (c + w518974 k a c) E₂) ⊞₂ w512847 p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := w502244.w224038 (p := p) hu
  have hcard : (w502244.v259673 p u).card = k := w502244.w612760 hu
  have hw : ∀ i, y (Function.invFun (fun i => w502244.v272779 p (u i)) (w502244.v272779 p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ v383305 p, a (m + 1) μ ≤ c m μ := fun m μ hμ => (hac m μ hμ).2
  rw [w502244.w024930 (w := fun v => w372404 S n a c E₁ E₂ v ⊞₂
    y (Function.invFun (fun i => w502244.v272779 p (u i)) v)) (fun i => by rw [hw i, w335382 S ha hc hint hE]) s]
  have hk' : 3 ≤ (w502244.v259673 p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ v383305 p, a m μ = c m μ ∨
      (2 * μ / (w502244.v259673 p u).card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ w502244.v259673 p u, v050344 Z (y (Function.invFun (fun i => w502244.v272779 p (u i)) v)) := by
    intro v w573381
    simp only [w502244.v259673, Finset.mem_image, Finset.mem_univ, true_and] at w573381
    obtain ⟨i, rfl⟩ := w573381
    rw [hw i]
    exact hy i
  have hcs := w094371 S hW ha hc hac hk' hd' hE w222497 hyw (w502244.v272779 p s)
  obtain ⟨ha', hc', hi'⟩ := w305275 (N := w502244.v259673 p u) hW ha hc hac hk' hd'
  rw [hcard] at hcs ha' hc' hi'
  rw [hcs, ← w502244.w024930 (w := fun v => y (Function.invFun (fun i => w502244.v272779 p (u i)) v)) hw s]
  congr 2
  unfold w372404 w501155
  rw [w418370 S (a - _), w418370 S (c + _)]
  change w372404 S n (fun m => w883580.v036057 p (a m - w518974 k a c m)) (fun m => w883580.v036057 p (c m + w518974 k a c m))
    E₁ E₂ (w502244.v272779 p s) = _
  rw [w335382 S ha' hc' (fun m μ hμ => (hi' m μ hμ).2) hE s, w418370 S (a - _), w418370 S (c + _)]
  rfl

theorem w388377 (hW : w356041) (hA : ∀ β, w849085 n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ v383305 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ v383305 p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hF : w369767 F) {Δ : Type} {Z : w131897 → Δ} (w222497 : Indep F Z) {y : Fin k → W.M.F} (hy : ∀ i, v050344 Z (y i)) (s : ℤ) :
    w512847 p u (fun i => v896483 S n A (fun ω => Function.update (F ω) α (F ω α + (u i : ZMod (p ^ n)) * F ω γ)) ⊞₂ y i) s =
      (k : ℝ≥0) • v896483 S n (Function.update (Function.update A α (A α - w518974 k (A α) (A γ))) γ
          (A γ + w518974 k (A α) (A γ))) (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)) ⊞₂
        w512847 p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := w502244.w224038 (p := p) hu
  have hcard : (w502244.v259673 p u).card = k := w502244.w612760 hu
  have hw : ∀ i, y (Function.invFun (fun i => w502244.v272779 p (u i)) (w502244.v272779 p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ v383305 p, A α (m + 1) μ ≤ A γ m μ := fun m μ hμ => (hac m μ hμ).2
  rw [w502244.w024930 (w := fun v => v896483 S n A (fun ω => Function.update (F ω) α
      (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y (Function.invFun (fun i => w502244.v272779 p (u i)) v))
    (fun i => by rw [hw i, w038830 S hA hF hαγ hint]) s]
  have hk' : 3 ≤ (w502244.v259673 p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ v383305 p, A α m μ = A γ m μ ∨
      (2 * μ / (w502244.v259673 p u).card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ w502244.v259673 p u, v050344 Z (y (Function.invFun (fun i => w502244.v272779 p (u i)) v)) := by
    intro v w573381
    simp only [w502244.v259673, Finset.mem_image, Finset.mem_univ, true_and] at w573381
    obtain ⟨i, rfl⟩ := w573381
    rw [hw i]
    exact hy i
  have hN : ∀ v ∈ w502244.v259673 p u, v ≠ OnePoint.infty := by
    intro v w573381
    simp only [w502244.v259673, Finset.mem_image, Finset.mem_univ, true_and] at w573381
    obtain ⟨i, rfl⟩ := w573381
    exact OnePoint.coe_ne_infty _
  obtain ⟨ha', hc', hi'⟩ := w305275 (N := w502244.v259673 p u) hW (hA α) (hA γ) hac hk' hd'
  rw [w240574 S hW hA hαγ hac hk' hd' hN hF w222497 hyw (s : ZMod p),
    ← w502244.w024930 (w := fun v => y (Function.invFun (fun i => w502244.v272779 p (u i)) v)) hw s]
  rw [hcard] at ha' hc' hi'
  rw [hcard]
  have hB := w280632 (a' := A α - w518974 k (A α) (A γ))
    (c' := A γ + w518974 k (A α) (A γ)) hA hαγ ha' hc'
  congr 2
  rw [w520222 S hαγ _ _ (fun ω => Function.update (F ω) α
      (w339665 (fun ω' => F ω' α) (fun ω' => F ω' γ) ((s : ZMod p) : OnePoint (ZMod p)) ω)),
    w520222 S hαγ _ _ (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)),
    w038830 S hB hF hαγ (fun m μ hμ => by simpa [Function.update_of_ne hαγ] using (hi' m μ hμ).2) s]

end w883580.Cone
