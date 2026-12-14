module

public import P.M69444
public import P.M13231
public import P.M29024
public import P.M26364
public import P.M26407
public import P.M28661
public import P.M51185
public import P.M70893
public import P.M74183
public import P.M19347
public import P.M50574

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w654942

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.Filter

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}

private theorem w587658 {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    w192414 n (t • v993865 r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [w920300.w685658.w908951]
  refine w883580.w747117.w491507 (w883580.Cone.w447364 (measurable_const.indicator w117811) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem w558472 (hW : w883580.w356041) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {w499190 : ℝ≥0} (w378092 : 1 ≤ w499190)
    {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥) (w743437 : 𝒥 ⊆ v383305 p) :
    v050344 Z (w357961.w080701.v036057 W (w499190 * r) (w211686 S w499190 𝒥 Z)) ∧
    ∀ t : w228079 r, w192414 n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : v617641,
      w530770 (w211686 S w499190 𝒥 Z) (w381257 Finset.univ fun k : Fin κ => w497057 S n t (fun ω => Z ω k) u) -
               w499190 * r * κ * w790473 p n t ≤
        w530770 (w357961.w080701.v036057 W (w499190 * r) (w211686 S w499190 𝒥 Z))
          (w381257 Finset.univ fun k : Fin κ => w497057 S n t (fun ω => Z ω k) u) := by
  have w806963 : ∀ k, w369767 fun ω => Z ω k := fun k =>
    w512847.comp (w904530 (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have w990265 : ∀ k : Fin κ, w704569 (fun ω => Z ω k) Z := fun k ω ω' h => by simp only [h]
  have w605284 : ∀ t : w228079 r, w192414 n t → ∀ u : v617641,
      v050344 Z (w381257 Finset.univ fun k : Fin κ => w497057 S n t (fun ω => Z ω k) u) := fun t ht u =>
    (w140289 (X := W.M.F) Z).1.w381257 fun k _ => (w119199 S ht (w806963 k) u).mono (w990265 k)
  have w789783 : v050344 Z (w211686 S w499190 𝒥 Z) :=
    (w296129 (W := W) Z).fib _ _ _ fun x _ => w605284 _ (w587658 w117811 hrn _) _
  refine ⟨w250583 w512847.1 w789783 _, fun t ht _ u => ?_⟩
  obtain ⟨J, w513829⟩ := w512847.1
  have w781847 : w704569 Z (w886509 J) := fun ω ω' h => w513829 fun i hi => congrFun h ⟨i, hi⟩
  have hB : (w036615.v114596 J).Is (w886509 J) := w063112.w420725.mpr (w787874 J)
  have w573381 := (w605284 t ht u).mono w781847
  rw [w705388 hB (w789783.mono w781847)]
  have h1 := (w304560 (w140289 (X := W.M.F) (w886509 J)).1 (w140289 (X := W.M.F) (w886509 J)).2
    (w211686 S w499190 𝒥 Z ⊞₂ (w499190 * r : ℝ≥0) • (w036615.v114596 J).v480196 W)).2.2.1 _ w573381
  have h2 := w539883.w828581 (w381257 Finset.univ fun k : Fin κ => w497057 S n t (fun ω => Z ω k) u)
    (w211686 S w499190 𝒥 Z) ((w499190 * r : ℝ≥0) • (w036615.v114596 J).v480196 W)
  have h3 := w667358 ((w036615.v114596 J).v480196 W) Finset.univ fun k : Fin κ => w497057 S n t (fun ω => Z ω k) u
  have h4 : ∀ k ∈ (Finset.univ : Finset (Fin κ)),
      -w790473 p n t ≤ w530770 ((w036615.v114596 J).v480196 W) (w497057 S n t (fun ω => Z ω k) u) := fun k _ => by
    rw [w539883.w044525]; exact w780333 S ht (w806963 k) u _
  have h5 := Finset.sum_le_sum h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  rw [w539883.w659468, w539883.w044525 _ (w211686 S w499190 𝒥 Z),
    w539883.w044525 _ ((w036615.v114596 J).v480196 W),
    w539883.w044525 _ (w211686 S w499190 𝒥 Z ⊞₂ (w499190 * r : ℝ≥0) • (w036615.v114596 J).v480196 W)] at h2
  have hθ : (0 : ℝ) ≤ ((w499190 * r : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have w911673 := mul_le_mul_of_nonneg_left (h5.trans h3) hθ
  push_cast at w911673 h2 ⊢
  unfold w831599
  linarith

end w920300.Filter.w654942
