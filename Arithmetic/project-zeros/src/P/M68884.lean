module
public import P.M75179

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w742295

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem w435402 (hW : w883580.w356041) (hp : 7 ≤ p) (L : w325693 p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : w129042 L B) :
    ∑ j ∈ Finset.range n, w696661 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) +
        ∑ e ∈ w884317 L.a L.lo, w183652 p n (w130026 r L.a L.c L.w675108 B e) (w130026 r L.a L.c L.w675108 B e) +
          w183652 p n (w552469 r L.a L.lo L.b L.c B) (w552469 r L.a L.lo L.b L.c B) + w739605 p r n := by
  haveI : IsFiniteMeasure (w099946 p) := w883580.v589840.w548934
  have w112154 := w599229.w303855 (r := r) L
  have w294159 := fun e => w599229.w561073 (r := r) L hB.1 e
  have w236722 := w599229.w368586 (r := r) L hB.1
  have w156420 : ∀ t : w228079 r, w183652 p n t t =
      ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1), ∫ μ in v383305 p, (t i j μ : ℝ) ^ 2 ∂w099946 p := by
    intro t
    simp only [w183652, w883580.Cone.v376252, w883580.Cone.w166123.w226127]
    exact Finset.sum_comm
  have w743437 : (w099946 p).real (v383305 p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq w883580.v589840.w955577
  have hc0 : (0 : ℝ) ≤ (r + 1) * (r : ℝ) ^ 2 := by positivity
  have w430034 : ∀ j, w696661 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      ∑ i : Fin (r + 1), ∫ μ in v383305 p, (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂w099946 p +
        ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in v383305 p, (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 ∂w099946 p +
          ∑ i : Fin (r + 1), ∫ μ in v383305 p, (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂w099946 p +
            (r + 1) * (r : ℝ) ^ 2 * Real.log p := by
    intro j
    have w487898 : Integrable (fun μ => ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2)
        ((w099946 p).restrict (v383305 p)) :=
      integrable_finset_sum _ fun i _ => v753082 w112154 i j
    have iL : Integrable (fun μ => ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2) ((w099946 p).restrict (v383305 p)) :=
      integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => v753082 (w294159 e) i j
    have iC : Integrable (fun μ => ∑ i : Fin (r + 1), (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2)
        ((w099946 p).restrict (v383305 p)) :=
      integrable_finset_sum _ fun i _ => v753082 w236722 i j
    have w388660 : Integrable (fun μ => ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2)
        ((w099946 p).restrict (v383305 p)) := w487898.add iL
    have w529010 : Integrable (fun μ => ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2) ((w099946 p).restrict (v383305 p)) :=
      w388660.add iC
    have hmono : w696661 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
        ∫ μ in v383305 p, (∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂w099946 p := by
      unfold w696661
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (w529010.add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem w883580.Cone.w196528] with μ hμ
      exact w328425 hW hp L hN hB j hμ
    have w046127 : ∫ μ in v383305 p, (∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂w099946 p =
        ∫ μ in v383305 p, ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂w099946 p +
          ∫ μ in v383305 p, ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 ∂w099946 p +
            ∫ μ in v383305 p, ∑ i : Fin (r + 1), (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂w099946 p +
              (w099946 p).real (v383305 p) * ((r + 1) * (r : ℝ) ^ 2) := by
      rw [integral_add w529010 (integrable_const _), integral_add w388660 iC, integral_add w487898 iL, setIntegral_const,
        smul_eq_mul]
    have w239445 : ∫ μ in v383305 p, ∑ i : Fin (r + 1), (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂w099946 p =
        ∑ i : Fin (r + 1), ∫ μ in v383305 p, (w186447 r L.a L.b L.c i j μ : ℝ) ^ 2 ∂w099946 p :=
      integral_finset_sum _ fun i _ => v753082 w112154 i j
    have eL : ∫ μ in v383305 p, ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
          (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 ∂w099946 p =
        ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in v383305 p, (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 ∂w099946 p :=
      (integral_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => v753082 (w294159 e) i j).trans
        (Finset.sum_congr rfl fun e _ => integral_finset_sum _ fun i _ => v753082 (w294159 e) i j)
    have w164545 : ∫ μ in v383305 p, ∑ i : Fin (r + 1), (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂w099946 p =
        ∑ i : Fin (r + 1), ∫ μ in v383305 p, (w552469 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂w099946 p :=
      integral_finset_sum _ fun i _ => v753082 w236722 i j
    linarith [mul_le_mul_of_nonneg_right w743437 hc0]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => w430034 j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hswap : ∑ j ∈ Finset.range n, ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        ∫ μ in v383305 p, (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 ∂w099946 p =
      ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in v383305 p, (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 ∂w099946 p :=
    Finset.sum_comm
  have hL : ∑ e ∈ w884317 (L.a : ℝ) L.lo, w183652 p n (w130026 r L.a L.c L.w675108 B e) (w130026 r L.a L.c L.w675108 B e) =
      ∑ e ∈ w884317 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in v383305 p, (w130026 r L.a L.c L.w675108 B e i j μ : ℝ) ^ 2 ∂w099946 p :=
    Finset.sum_congr rfl fun e _ => w156420 _
  have hH := w156420 (w186447 r L.a L.b L.c)
  have hC := w156420 (w552469 r L.a L.lo L.b L.c B)
  unfold w739605
  linarith

end w920300.w651662.w742295

namespace w920300.w651662.w599229

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w238013 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → v617641)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {Δ : Type} {Z' : w131897 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (w512847 : w369767 Z) (w517611 : Indep Z Z') {B : Set ℝ} (hB : w129042 L B) (s : v617641) :
    w225675 (w474316 S L r N ℓ y Z s) ^ 2 ≤
      w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) +
        ∑ e ∈ w884317 L.a L.lo, w183652 p n (w130026 r L.a L.c L.w675108 B e) (w130026 r L.a L.c L.w675108 B e) +
          w183652 p n (w552469 r L.a L.lo L.b L.c B) (w552469 r L.a L.lo L.b L.c B) +
            w225675 (v812354 p N y (s.v500975 p)) ^ 2 + w739605 p r n := by
  have hnorm : w225675 (w474316 S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, w696661 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        w225675 (v812354 p N y (s.v500975 p)) ^ 2 := by
    have h := w397498 S hW hn w512847 w517611 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => w455554.w491507 L.w118035 L.w795644 L.a)
      (fun _ => w455554.w491507 L.w510227 L.w795644 L.a) ℓ hℓ hy (s.v500975 p)
    rw [w474316, w742295.w329019]
    exact h
  have hsum := w742295.w435402 (r := r) hW hp L hN hB
  linarith

end w920300.w651662.w599229
