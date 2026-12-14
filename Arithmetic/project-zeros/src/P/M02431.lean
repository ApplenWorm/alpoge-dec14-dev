module

public import P.M91939
public import P.M05955
public import P.M84783
public import P.M24110

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


theorem w883663 (L : w325693 p n) {B : Set ℝ} (hB : w129042 L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (w163256 : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) :
    w183652 p n (w130026 r L.a L.c L.w675108 B e) (w130026 r L.a L.c L.w675108 B e) ≤
      ∑ v ∈ N, (w183652 p n (w915658 r L.a (w861882 L.a B e) (e - c v) L.b) (w130026 r L.a L.c L.w675108 B e) +
          w362081 p n (w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) (w130026 r L.a L.c L.w675108 B e)) -
        δ * w852782 p n (w130026 r L.a L.c L.w675108 B e) := by
  classical
  haveI : IsFiniteMeasure (w099946 p) := w883580.v589840.w548934
  have w743437 : MeasurableSet (v383305 p) := w883580.Cone.w166123.w016541
  set kl := w130026 r L.a L.c L.w675108 B e with w253691
  have w555514 : ∀ i j, Measurable (kl i j) := fun i j => w564474.w355041 L hB.1 r e i j
  have w428089 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ v383305 p, (kl i j μ : ℝ) ≤ C := fun i j => w564474.w166283 L r e i j
  have w998640 := fun v => w599409 L hB hrp he (e - c v)
  have w895458 : ∀ v i j, Measurable (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j) := fun v i j => ((w998640 v).1 i).1 j
  have w567796 : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ v383305 p, (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (w998640 v).1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have w930595 : ∀ v i j, Measurable ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j) := fun v i j => ((w998640 v).2.1 i).1 j
  have w577117 : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ v383305 p, ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (w998640 v).2.1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have hμm : Measurable fun μ : ℝ => μ.toNNReal := measurable_id.real_toNNReal
  have hμC : ∀ μ ∈ v383305 p, ((μ.toNNReal : ℝ≥0) : ℝ) ≤ p := fun μ hμ => by
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    rw [Real.coe_toNNReal _ (by linarith [hμ'.1])]
    exact hμ'.2.le
  have hIm : ∀ (f g : ℝ → ℝ≥0), Measurable f → Measurable g → (∃ C : ℝ, ∀ μ ∈ v383305 p, (f μ : ℝ) ≤ C) →
      (∃ C : ℝ, ∀ μ ∈ v383305 p, (g μ : ℝ) ≤ C) → Integrable (fun μ => (f μ : ℝ) * g μ) ((w099946 p).restrict (v383305 p)) :=
    fun f g hf hg ⟨w201609, hCf⟩ ⟨w217210, w376090⟩ => w564474.w629550 hf hg hCf w376090
  have e1 := w564474.w943931 (n := n) kl kl w555514 w555514 w428089 w428089
  have e2 : ∀ v, w183652 p n (w915658 r L.a (w861882 L.a B e) (e - c v) L.b) kl = ∑ j ∈ Finset.range n,
      ∫ μ in v383305 p, ∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ ∂w099946 p := fun v =>
    w564474.w943931 _ _ (w895458 v) w555514 (w567796 v) w428089
  have w694113 : ∀ v, w362081 p n ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c)) kl = ∑ j ∈ Finset.range n,
      ∫ μ in v383305 p, ∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ ∂w099946 p := fun v =>
    w564474.w943931 _ (kl ∘ Fin.rev) (w930595 v) (fun i j => w555514 _ j) (w577117 v) (fun i j => w428089 _ j)
  have w033666 : w852782 p n kl = ∑ j ∈ Finset.range n,
      ∫ μ in v383305 p, ∑ i : Fin (r + 1), 2 * w687699 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)) ∂w099946 p := by
    unfold w852782
    simp only [w564474.w794888]
    calc 2 * ∑ i : Fin (r + 1), w687699 r i * ∑ j ∈ Finset.range n,
          ∫ μ in v383305 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂w099946 p
        = ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n,
            2 * w687699 r i * ∫ μ in v383305 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂w099946 p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
            2 * w687699 r i * ∫ μ in v383305 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂w099946 p := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun i _ => (hIm _ _ (w555514 i j) hμm (w428089 i j) ⟨p, hμC⟩).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
  rw [e1, w033666]
  simp only [e2, w694113]
  have hR : ∀ (X Y : OnePoint (ZMod p) → ℕ → ℝ) (D : ℕ → ℝ),
      ∑ v ∈ N, (∑ j ∈ Finset.range n, X v j + ∑ j ∈ Finset.range n, Y v j) - (δ : ℝ) * ∑ j ∈ Finset.range n, D j =
        ∑ j ∈ Finset.range n, (∑ v ∈ N, (X v j + Y v j) - δ * D j) := by
    intro X Y D
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib.symm
  rw [hR]
  refine Finset.sum_le_sum fun j _ => ?_
  have w939974 : Integrable (fun μ => ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ) ((w099946 p).restrict (v383305 p)) :=
    integrable_finset_sum _ fun i _ => hIm _ _ (w555514 i j) (w555514 i j) (w428089 i j) (w428089 i j)
  have w289734 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ((w099946 p).restrict (v383305 p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (w895458 v i j) (w555514 i j) (w567796 v i j) (w428089 i j)
  have w352439 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)
      ((w099946 p).restrict (v383305 p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (w930595 v i j) (w555514 _ j) (w577117 v i j) (w428089 _ j)
  have w707501 : Integrable (fun μ => ∑ i : Fin (r + 1), 2 * w687699 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))
      ((w099946 p).restrict (v383305 p)) :=
    integrable_finset_sum _ fun i _ => (hIm _ _ (w555514 i j) hμm (w428089 i j) ⟨p, hμC⟩).const_mul _
  have w733127 : Integrable (fun μ => ∑ v ∈ N, ((∑ i : Fin (r + 1),
      (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + ∑ i : Fin (r + 1),
      ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ))
      ((w099946 p).restrict (v383305 p)) :=
    integrable_finset_sum _ fun v _ => (w289734 v).add (w352439 v)
  have h1 : ∫ μ in v383305 p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂w099946 p =
      ∑ v ∈ N, ∫ μ in v383305 p, ((∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂w099946 p :=
    integral_finset_sum N fun v _ => (w289734 v).add (w352439 v)
  have h2 : ∀ v, ∫ μ in v383305 p, ((∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂w099946 p =
      (∫ μ in v383305 p, (∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂w099946 p) + ∫ μ in v383305 p, (∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂w099946 p := fun v => integral_add (w289734 v) (w352439 v)
  have h3 : ∫ μ in v383305 p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * w687699 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂w099946 p =
      (∫ μ in v383305 p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂w099946 p) - ∫ μ in v383305 p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * w687699 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂w099946 p :=
    integral_sub w733127 (w707501.const_mul _)
  have h4 : ∫ μ in v383305 p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * w687699 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂w099946 p = (δ : ℝ) * ∫ μ in v383305 p, (∑ i : Fin (r + 1), 2 * w687699 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂w099946 p :=
    integral_const_mul _ _
  have w596486 : ∑ v ∈ N, ((∫ μ in v383305 p, (∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂w099946 p) + ∫ μ in v383305 p, (∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂w099946 p) -
      (δ : ℝ) * ∫ μ in v383305 p, (∑ i : Fin (r + 1), 2 * w687699 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂w099946 p =
      ∫ μ in v383305 p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (w915658 r L.a (w861882 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * w687699 r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂w099946 p := by
    rw [h3, h4, h1]
    congr 1
    exact Finset.sum_congr rfl fun v _ => (h2 v).symm
  rw [w596486]
  refine integral_mono_ae w939974 (w733127.sub (w707501.const_mul _)) (ae_restrict_of_forall_mem w743437 fun μ hμ => ?_)
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
  have h := w564474.w143779 L hB he N hN c δ w163256 j hμ (r := r)
  have w501435 : ∀ v, ∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) *
      kl (Fin.rev i) j μ = ∑ i : Fin (r + 1), ((w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) (Fin.rev i) j μ : ℝ) *
      kl i j μ := fun v => by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hsq : ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ = ∑ i : Fin (r + 1), (kl i j μ : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  simp only [w501435, hsq, Real.coe_toNNReal _ hμ0]
  exact h

end w920300.w651662
