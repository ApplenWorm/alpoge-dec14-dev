module
public import P.M85189
public import P.M80052
public import P.M05742
public import P.M65160
public import P.M21425
public import P.M33943
import P.M44058
import P.M12300

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w599229

open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

private theorem w343188 (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F)
    (s : OnePoint (ZMod p)) (u : W.M.F) : ∑ v ∈ N, w530770 (z v) u ≤ w530770 (v812354 p N z s) u := by
  have h := w269580 p (N.map (v343061 (K := w702044 p) p)) (fun v => z (Function.invFun (v343061 (K := w702044 p) p) v))
    (v343061 (K := w702044 p) p s) u
  rw [Finset.sum_map] at h
  simpa only [w714229.w737623, v812354] using h

private theorem w901780 {w675108 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 w675108 b) (w238492 : w675108 ≤ n) :
    w883580.w849085 n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (w238492.trans hm)⟩

private theorem w368228 (a : ℝ≥0) (lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (((a • w631223 r b c) i j μ + (a • w631223 r b c) (Fin.rev i) j μ : ℝ≥0) : ℝ) *
        (w552469 r (a : ℝ) lo b c B i j μ : ℝ) =
      2 / 3 * ((w552469 r (a : ℝ) lo b c B i j μ : ℝ) * (w552469 r (a : ℝ) lo b c B i j μ : ℝ)) := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  have w573381 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
  simp only [w552469, w631223, Pi.smul_apply, smul_eq_mul, w573381]
  by_cases h : μ ∈ w058728 (a : ℝ) lo B
  · rw [Set.indicator_of_mem h, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hi]
    ring
  · simp [Set.indicator_of_notMem h]

private theorem w777476 {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : w192414 n (a • w631223 r b c)) (hK : w192414 n (w552469 r (a : ℝ) lo b c B)) (i : Fin (r + 1)) :
    w883580.Cone.v376252 p n ((a • w631223 r b c) i) (w552469 r (a : ℝ) lo b c B i) +
        w883580.Cone.v376252 p n ((a • w631223 r b c) (Fin.rev i)) (w552469 r (a : ℝ) lo b c B i) =
      2 / 3 * w883580.Cone.v376252 p n (w552469 r (a : ℝ) lo b c B i) (w552469 r (a : ℝ) lo b c B i) := by
  rw [← w883580.w492283 (hA i) (hA (Fin.rev i)) (hK i)]
  unfold w883580.Cone.v376252
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  unfold w883580.v036057
  by_cases hμ : μ ∈ v383305 p
  · simp only [Set.indicator_of_mem hμ]
    exact w368228 a lo b c B i j μ
  · simp [Set.indicator_of_notMem hμ]

private theorem w604871 {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : w192414 n (a • w631223 r b c)) (hK : w192414 n (w552469 r (a : ℝ) lo b c B)) :
    3 * w183652 p n (a • w631223 r b c) (w552469 r (a : ℝ) lo b c B) =
      w183652 p n (w552469 r (a : ℝ) lo b c B) (w552469 r (a : ℝ) lo b c B) := by
  unfold w183652
  have w501435 : ∑ i, w883580.Cone.v376252 p n ((a • w631223 r b c) (Fin.rev i)) (w552469 r (a : ℝ) lo b c B i) =
      ∑ i, w883580.Cone.v376252 p n ((a • w631223 r b c) i) (w552469 r (a : ℝ) lo b c B i) :=
    Equiv.sum_comp Fin.revPerm fun i => w883580.Cone.v376252 p n ((a • w631223 r b c) i) (w552469 r (a : ℝ) lo b c B i)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => w777476 (p := p) hA hK i
  rw [Finset.sum_add_distrib, w501435, ← Finset.mul_sum] at hsum
  linarith

theorem w766180 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → v617641)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {Δ : Type} {Z' : w131897 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (w512847 : w369767 Z) (w517611 : Indep Z Z') {B : Set ℝ} (hB : w129042 L B) (s : v617641) :
    w225675 (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s) ^ 2 ≤
      w530770 (w474316 S L r N ℓ y Z s) (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s) := by
  have hK : w192414 n (w552469 r L.a L.lo L.b L.c B) := w368586 L hB.1
  have hA : w192414 n (L.a • w631223 r L.b L.c) :=
    w141530.w827942 L.a (w901780 L.w118035 L.w795644) (w901780 L.w510227 L.w795644)
  have hu : ∀ v, w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s = w497057 S n (w552469 r L.a L.lo L.b L.c B) Z (ℓ v) :=
    fun v => (w974247 S hK (fun _ => rfl) w512847 s).trans (w974247 S hK (fun _ => rfl) w512847 (ℓ v)).symm
  have w220495 : ∀ v ∈ N, w183652 p n (L.a • w631223 r L.b L.c) (w552469 r L.a L.lo L.b L.c B) ≤
      w530770 (w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v) ⊞₂ y v) (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s) := by
    intro v w573381
    have h0 : w530770 (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s) (y v) = 0 :=
      w145035 w517611 (w328026 S hK w512847 s) (w119199 S hK w512847 s) (hy v w573381)
    have hg : w530770 (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s) (w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v)) =
        w183652 p n (L.a • w631223 r L.b L.c) (w552469 r L.a L.lo L.b L.c B) := by
      rw [w044525, hu v]
      exact w157749 S hA hK w512847 (ℓ v)
    have hb := w828581 (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s) (w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v)) (y v)
    rw [w044525]
    linarith
  have hsum := w343188 N (fun v => w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.v500975 p)
    (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s)
  have hle := Finset.sum_le_sum w220495
  rw [Finset.sum_const, hN, nsmul_eq_mul] at hle
  have w254702 : w225675 (w497057 S n (w552469 r L.a L.lo L.b L.c B) Z s) ^ 2 =
      w183652 p n (w552469 r L.a L.lo L.b L.c B) (w552469 r L.a L.lo L.b L.c B) := by
    rw [← w206583]
    exact w157749 S hK hK w512847 s
  have h3 := w604871 (p := p) hA hK
  have hL : w474316 S L r N ℓ y Z s =
      v812354 p N (fun v => w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.v500975 p) := rfl
  rw [hL, w254702]
  push_cast at hle
  linarith

end w920300.w651662.w599229
