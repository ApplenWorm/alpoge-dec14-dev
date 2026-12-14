module

public import P.M69870
public import P.M33943
public import P.M48105
public import P.M01645
public import P.M09271
public import P.M47207
public import P.M74183
public import P.M67268
public import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.w769942
open w357961 w357961.w080701 w903466 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem w400087 {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : w225675 (v812354 p N z r) = w225675 (Cone.w784561 N z) := by
  unfold v812354 Cone.w784561
  rw [w722065 p _ _ (v343061 p r)]


open Classical in
theorem w579838 (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (w354103 : 0 ≤ w139207)
    {τ : ℝ} (hτ : 0 ≤ τ) (w242877 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (E E'' : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)) (hE : w369767 fun ω α => E α ω)
    (w005286 : w369767 fun ω α => E'' α ω)
    (w800729 : ∀ (s : ZMod (p ^ n)) α, v780494 (fun ω => w026286 E none (some (.inr j)) s α ω ≠
      w026286 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ)
    (N' : Finset (OnePoint (ZMod p))) (u : W.M.F) (hu : w225675 u ≤ 2 * w139207 * T) :
    w225675 (Cone.w784561 N' (Function.update (w072395 (w839212 S n b E none (some (.inr j)))) OnePoint.infty u)) ^ 2 ≤
      w225675 (Cone.w784561 N' (Function.update (w072395 (w839212 S n b E'' none (some (.inr j)))) OnePoint.infty u))
              ^ 2 + 16 * N'.card ^ 2 * w139207 ^ 2 * T ^ 2 * w176568 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * τ with hε
  set φ := w176568 ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have w018247 : 0 ≤ φ := Real.sqrt_nonneg _
  have w404670 : 0 ≤ T := by linarith
  have w041845 : ∀ α, ∀ μ ∈ w357961.w560388.v383305 p, b α 0 μ ≤ w139207.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ w354103]; exact w536209 α 0 μ
  have w472331 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * w176568 ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T := by
      rw [Real.sqrt_le_left w404670]; nlinarith
    have h2 : w176568 ε (n * Real.log p) ≤ φ := by
      simp only [hφ, w176568]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) w404670
  have hdist : ∀ s : ℤ, dist (w839212 S n b E none (some (.inr j)) s) (w839212 S n b E'' none (some (.inr j)) s) ≤
      4 * w139207 * T * φ := by
    intro s
    have := w125577 S b hb w041845 (i := none) (j := some (.inr j)) (by simp) hE w005286 hε0 (by linarith) w800729 s
    rw [Real.coe_toNNReal _ w354103] at this
    calc _ ≤ _ := this
      _ ≤ 4 * w139207 * (T * φ) := by gcongr
      _ = _ := by ring
  have w254702 : ∀ (E₀ : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)), (w369767 fun ω α => E₀ α ω) → ∀ s : ℤ,
      w225675 (w839212 S n b E₀ none (some (.inr j)) s) ≤ w139207 * T := by
    intro E₀ w636585 s
    have hu := w259887 (i := none) (j := some (.inr j)) (by simp) w636585 (s : ZMod (p ^ n))
    have := Cone.w555798 S hb w041845 hu
    rw [Real.coe_toNNReal _ w354103] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ w354103)
    rw [Real.sqrt_le_left w404670]
    have : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) w404670
    nlinarith
  set z := Function.update (w072395 (w839212 S n b E none (some (.inr j)))) OnePoint.infty u with hz
  set w855427 := Function.update (w072395 (w839212 S n b E'' none (some (.inr j)))) OnePoint.infty u with w489167
  have w775185 : ∀ v, dist (z v) (w855427 v) ≤ 4 * w139207 * T * φ := by
    intro v
    cases v with
    | infty => simp [hz, w489167]; positivity
    | coe w =>
      simp only [hz, w489167, Function.update_of_ne (OnePoint.coe_ne_infty w), w072395]
      exact hdist _
  have w815141 : ∀ v, w225675 (z v) + w225675 (w855427 v) ≤ 4 * w139207 * T := by
    intro v
    cases v with
    | infty => simp [hz, w489167]; linarith
    | coe w =>
      simp only [hz, w489167, Function.update_of_ne (OnePoint.coe_ne_infty w), w072395]
      change w225675 (w839212 S n b E none (some (.inr j)) (w.val : ℤ)) +
        w225675 (w839212 S n b E'' none (some (.inr j)) (w.val : ℤ)) ≤ _
      have := w254702 E hE (w.val : ℤ)
      have := w254702 E'' w005286 (w.val : ℤ)
      have : 0 ≤ w139207 * T := mul_nonneg w354103 w404670
      linarith
  have key := w488301 N' z w855427 OnePoint.infty
  rw [w400087, w400087] at key
  have hs1 : ∑ v ∈ N', dist (z v) (w855427 v) ≤ N'.card * (4 * w139207 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => w775185 v
  have w344415 : ∑ v ∈ N', (w225675 (z v) + w225675 (w855427 v)) ≤ N'.card * (4 * w139207 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => w815141 v
  have w659897 : 0 ≤ ∑ v ∈ N', dist (z v) (w855427 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have w728137 := mul_le_mul hs1 w344415 (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [w728137, key]

open Classical in
theorem w700449 {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : w131897 → Γ₁} {R : w131897 → Γ} {Z₀ : w131897 → Θ}
    (hT : Loc T) (w286941 : w369767 R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, v050344 Z₀ (z v))
    (w658307 : w704569 T Z₀) (t : ℝ≥0) :
    w225675 (Cone.w784561 (insert w N) (Function.update z w (t • w851296 W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      w225675 (Cone.w784561 (insert w N) (Function.update z w (t • w851296 W (v908891 T R)))) ^ 2 := by
  rw [← w400087 _ _ w, ← w400087 _ _ w]
  unfold v812354
  have w627839 : v343061 (K := w702044 p) p w ∉ N.map (v343061 p) := by rw [Finset.mem_map']; exact hw
  have w774790 : ∀ v ∈ N.map (v343061 (K := w702044 p) p), v050344 Z₀ (z (Function.invFun (v343061 (K := w702044 p) p) v)) := by
    intro v w573381
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 w573381
    rw [w714229.w737623]; exact hfix v' hv'
  have key := w938860 p (N.map (v343061 (K := w702044 p) p)) (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v))
    w627839 hT w286941 hi w774790 w658307 t (v343061 p w)
  have w428092 : (insert w N).map (v343061 (K := w702044 p) p) = insert (v343061 p w) (N.map (v343061 p)) := Finset.map_insert _ w N
  have w833458 : ∀ u : W.M.F, ∀ v ∈ insert (v343061 (K := w702044 p) p w) (N.map (v343061 p)),
      Function.update z w u (Function.invFun (v343061 (K := w702044 p) p) v) =
        Function.update (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v)) (v343061 p w) u v := by
    intro u v w573381
    rcases Finset.mem_insert.1 w573381 with rfl | w573381
    · simp [w714229.w737623]
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 w573381
      have w713276 : v' ≠ w := by rintro rfl; exact hw hv'
      rw [w714229.w737623, Function.update_of_ne w713276, Function.update_of_ne, w714229.w737623]
      exact fun h => w713276 ((v343061 (K := w702044 p) p).injective h)
  rw [w428092, w771558 p _ _ _ _ (w833458 _), w771558 p _ _ _ _ (w833458 _), ← key]
  rw [(w878789 (W := W) hTR).1, w658576]

end w883580.w769942
