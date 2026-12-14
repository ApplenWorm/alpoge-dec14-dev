import P.M25782
import P.M99463

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w303889.w027204
open v776857
open w772194 (v506607 w142498)

theorem w094956 {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {V : w166840 X n} {f : X → ℂ}
    {F : ι → X → ℂ} (hf : V.w750543 f) (hF : ∀ i, V.w418478 (F i)) (h : ∀ x ∈ V.Ω, ‖f x‖ ≤ ∑ i, ‖F i x‖) :
    V.w418478 f := by
  obtain ⟨a, C, -, hb⟩ := w628308 hF
  refine ⟨hf, a, Fintype.card ι * C, fun x hx => (mul_le_mul_of_nonneg_left (h x hx) (by positivity)).trans ?_⟩
  rw [Finset.mul_sum, mul_assoc, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hb i x hx

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : w166840 B 1} {u : B → w209440 k d} {Q : MvPolynomial (Fin 2) ℂ}

theorem w206355 {f : B → ℂ} (hf : U.w418478 f)
    (h : (w323645 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).w750543 fun z => f z.1) :
    (w323645 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q)).w418478 fun z => f z.1 := by
  obtain ⟨a, C, hC, hb⟩ := (w822464 hf).exists
  obtain ⟨K, hK, hQ⟩ := v776857.w111741 Q
  refine w978597 h (a := a) (m := a * (U.Δ.totalDegree + 1) + Q.totalDegree * a) (C := C * K ^ a) fun z hz => ?_
  have h1 := hb z.1 hz.1
  have h2 := w103235 ![U.p z.1 0, z.2.1]
  have h3 := hQ ![U.p z.1 0, z.2.1]
  have h4 := w584610 (U.p z.1)
  rw [w055272] at h2
  have h5 := h4.trans h2
  change ‖MvPolynomial.eval ![U.p z.1 0, z.2.1] (_ * _)‖ ^ a * ‖f z.1‖ ≤ _ * (1 + w142498 ![U.p z.1 0, z.2.1]) ^ _
  rw [map_mul, w785667, w055272, norm_mul, mul_pow, mul_right_comm, pow_add, mul_mul_mul_comm, pow_mul _ _ a,
    ← mul_pow]
  exact mul_le_mul (h1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)

theorem w541663 {Δ : MvPolynomial (Fin 2) ℂ} (hk : 0 < k) (h : (w323645 U u Δ).w750543 fun z => z.2.2)
    (hu : ∀ p, (w323645 U u Δ).w418478 fun z => (u z.1).1 p) : (w323645 U u Δ).w418478 fun z => z.2.2 := by
  have hT : (w323645 U u Δ).w418478 fun z => z.2.1 :=
    w087933 (w113339 (MvPolynomial.X 1)) fun z _ => MvPolynomial.eval_X 1
  refine w094956 (ι := Option (Option (v167553 k))) (F := fun o z => o.elim 1 fun o =>
    o.elim (z.2.1 ^ (k + 1)) fun p => (u z.1).1 p * z.2.1 ^ (p.1.1 : ℕ)) h ?_ fun z hz => ?_
  · rintro (_ | _ | p)
    exacts [w268897 1, w852067 hT _, w234660 (hu p) (w852067 hT _)]
  · simpa [Fintype.sum_option] using w742786.w606604 hk hz.2.2

end w439130.w705092.w303889.w027204
