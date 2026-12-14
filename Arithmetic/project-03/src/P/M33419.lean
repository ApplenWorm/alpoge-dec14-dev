module

public import P.M26121
import P.M07896
import P.M52950
import P.M99087
import P.M12819

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma w868206 (a : K) (i : ℕ) : w321066 (a ^ i) = i * w321066 a := by
  have h := w326956 w070094 K a (i : ℤ)
  rw [zpow_natCast] at h
  rw [h]
  simp

private lemma w807423 {hβ hγ L r : ℕ} (b c : K) (hb : w321066 b ≤ hβ)
    (hc : w321066 c ≤ hγ) (hr : r ≤ L) :
    w321066 (c * b ^ r) ≤ (hγ : ℝ) + L * hβ := by
  have hmul := (w930033 w070094 K c (b ^ r)).1
  rw [w868206] at hmul
  have w055743 : 0 ≤ w321066 b := (w317386 K).2.2.1 b
  have w975158 : (r : ℝ) ≤ L := by exact_mod_cast hr
  have w462571 : (r : ℝ) * w321066 b ≤ L * hβ :=
    calc (r : ℝ) * w321066 b ≤ L * w321066 b := mul_le_mul_of_nonneg_right w975158 w055743
      _ ≤ L * hβ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L)
  linarith

private lemma w655298 {k L hβ hγ r : ℕ} (β γ : Fin k → K)
    (w909999 : ∀ j, w321066 (β j) ≤ hβ) (w853705 : ∀ j, w321066 (γ j) ≤ hγ) (hr : r ≤ L)
    (G : Finset (Fin k)) :
    w321066 (∑ j ∈ G, γ j * β j ^ r) ≤ k * ((hγ : ℝ) + L * hβ + 1) := by
  have hsum := (w317386 K).1 (Fin k) G (fun j => γ j * β j ^ r)
  have w144707 : ∑ j ∈ G, w321066 (γ j * β j ^ r) ≤ G.card * ((hγ : ℝ) + L * hβ) := by
    have h := Finset.sum_le_sum (s := G)
      (fun j _ => w807423 (β j) (γ j) (w909999 j) (w853705 j) hr)
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (G.card : ℝ) ≤ k := by
    have h := Finset.card_le_univ G
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have w463900 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w846386 : (G.card : ℝ) * Real.log 2 ≤ G.card * 1 :=
    mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)
  have hnn : (0 : ℝ) ≤ hγ + L * hβ + 1 := by positivity
  have hsplit : (G.card : ℝ) * ((hγ : ℝ) + L * hβ + 1) =
      G.card * ((hγ : ℝ) + L * hβ) + G.card * 1 := by ring
  calc w321066 (∑ j ∈ G, γ j * β j ^ r)
      ≤ G.card * ((hγ : ℝ) + L * hβ + 1) := by linarith
    _ ≤ k * ((hγ : ℝ) + L * hβ + 1) := mul_le_mul_of_nonneg_right hcard hnn

theorem w034917 : w995612 := by
  intro K _ _ k L hβ hγ β γ hinj w713276 hL w796801 w909999 w853705 r hr
  classical
  set V : Finset K := Finset.univ.image (fun j => β j ^ L)
  set grp : K → K := fun v =>
    ∑ j ∈ Finset.univ.filter (fun j => β j ^ L = v), γ j * β j ^ r with w709065
  set W : Finset K := V.filter (fun v => grp v ≠ 0)
  have w264864 : ∀ w : W, ∃ j, β j ^ L = (w : K) := fun w => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 w.2).1
    exact ⟨j, hj⟩
  refine ⟨W.card, fun s => (W.equivFin.symm s : K), fun s => grp (W.equivFin.symm s),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  · refine And.intro (fun s => ?_) (fun s t hst m hm w462571 => ?_)
    · obtain ⟨j, hj⟩ := w264864 (W.equivFin.symm s)
      change (W.equivFin.symm s : K) ≠ 0
      rw [← hj]
      exact pow_ne_zero _ (w713276 j)
    · obtain ⟨j, hj⟩ := w264864 (W.equivFin.symm s)
      obtain ⟨i, hi⟩ := w264864 (W.equivFin.symm t)
      apply hst
      have w432456 : (β j / β i) ^ L = 1 := by
        apply w796801
        refine ⟨L * m, Nat.mul_pos hL hm, ?_⟩
        rw [pow_mul, div_pow, hj, hi]
        exact w462571
      have heq : β j ^ L = β i ^ L := by
        rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (w713276 i))] at w432456
      apply W.equivFin.symm.injective
      apply Subtype.ext
      rw [← hj, ← hi, heq]
  · intro s
    exact (Finset.mem_filter.1 (W.equivFin.symm s).2).2
  · intro s
    obtain ⟨j, hj⟩ := w264864 (W.equivFin.symm s)
    simp only [← hj, w868206]
    exact mul_le_mul_of_nonneg_left (w909999 j) (Nat.cast_nonneg L)
  · intro s
    have h := w655298 β γ w909999 w853705 hr.le
      (Finset.univ.filter (fun j => β j ^ L = (W.equivFin.symm s : K)))
    push_cast
    exact h
  · intro m
    have w220495 : ∀ j, γ j * β j ^ (L * m + r) = (γ j * β j ^ r) * (β j ^ L) ^ m := by
      intro j
      rw [pow_add, ← pow_mul]
      ring
    simp_rw [w220495]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := V)
      (g := fun j => β j ^ L) (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    have w423081 : ∀ v ∈ V, ∑ i ∈ Finset.univ.filter (fun i => β i ^ L = v),
        γ i * β i ^ r * (β i ^ L) ^ m = grp v * v ^ m := by
      intro v _
      simp only [w709065, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl w423081,
      ← Finset.sum_filter_of_ne (p := fun v => grp v ≠ 0) (fun v _ h => left_ne_zero_of_mul h)]
    exact ((Equiv.sum_comp W.equivFin.symm (fun w : W => grp w * (w : K) ^ m)).trans
      (Finset.sum_coe_sort W (fun v => grp v * v ^ m))).symm

end w439130.v447140.v804606
