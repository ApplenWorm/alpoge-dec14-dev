module

public import P.M25942
import P.M43370
import P.M87874

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem w342987.w460749 (S : w342987 dep) (t : w846893.v973332 dep → ℕ) {a : w846893.v174850 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897) :
    w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334) ≤ w553964 (S.v382616 (t + a)) := by
  have rank := w193360 (S.h.μ (MvPolynomial.monomial a 1)) (S.v382616 t)
  have image := w168669 ((S.w066179 a).v382616 t)
  have kernel := w168669 (inf_le_inf_left (S.v382616 t) (S.w187603 h))
  linarith

namespace w786309
variable (S : w342987 dep)

private theorem w598685 {t t' : w846893.v973332 dep → ℕ} (ht : t ∈ v205952 (w484530 S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ v205952 (w484530 S) (3 * S.P.Δ) S.P.Δ) : w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334) ≤ w553964 (S.v382616 t') := by
  rw [v185704 (w738275 S)] at ht ht'
  have pos : ∀ β, 0 < w484530 S β := fun β => one_pos.trans_le (w738275 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.w460749 t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.w856897 * w484530 S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, w400163 S, S.w360961, show S.P.N ≤ S.w856897 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.w856897 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

private theorem w267742 (a : ℝ) :
    ∑ t ∈ v205952 (w484530 S) a S.P.Δ, w553964 (S.v382616 t) = w553964 (S.m.a.G.v121055 (w114254 S a)) := by
  simpa only [top_inf_eq] using (w429242 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem w974605 : ∑ t ∈ v205952 (w484530 S) (2 * S.P.Δ) S.P.Δ, w553964 (S.v382616 t ⊓ S.v569334) ≤
    5 * Fintype.card (w846893.v973332 dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  simp only [inf_comm _ S.v569334]
  rw [← w429242 S.w605820]
  refine le_trans (w168669 (inf_le_inf_left _ (S.m.a.G.w020777 ?_))) S.kernel
  intro d hd _ β
  linarith [(w918611 hd β).2, w400163 S, S.w360961, show S.P.N ≤ S.w856897 from Nat.le_ceil _]

private theorem v728609 {a : ℝ} (ha : 0 ≤ a) : (v205952 (w484530 S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (w846893.v973332 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 := by
  refine (w966599 (w738275 S) ha (by linarith [S.w360961])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (v258087 (by linarith [S.w360961]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.w641148]) (by linarith [v582706 S, w281221 S, S.ok.ε_pos])) S.w926815.le

private theorem w332157 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (w846893.v973332 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 ≤
      (v205952 (w484530 S) a S.P.Δ).card := by
  refine le_trans ?_ (w435501 (w738275 S) ha (by linarith [S.w360961]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (w648329 _ (by linarith [S.w360961]) (by linarith [w421817 S])
    (by linarith [S.ok.w641148])) S.w926815.le

private theorem w971486 {η : ℝ} (hη : η = (13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε) :
    ∃ t ∈ v205952 (w484530 S) (2 * S.P.Δ) S.P.Δ, |w553964 (S.v382616 t) - S.P.r / S.w818240| ≤ 5 * η * (S.P.r / S.w818240) ∧
      w553964 (S.v382616 t ⊓ S.v569334) ≤ 5 * η * (S.P.r / S.w818240) := by
  have hΔ := S.w360961
  have hN := w400163 S
  have hb := v582706 S
  have hb₀ := w281221 S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 := mul_pos (pow_pos (by linarith) _) S.w926815
  have total : S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 * (S.P.r / S.w818240) =
      S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep) := by field_simp [S.w926815.ne']
  have up : 1 + 2 * Fintype.card (w846893.v973332 dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (w846893.v973332 dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240) ≤ (v205952 (w484530 S) a S.P.Δ).card :=
    fun a ha => by linarith [w332157 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine w284972 (T₂ := v205952 (w484530 S) (3 * S.P.Δ) S.P.Δ) (m := fun t => w553964 (S.v382616 t))
    (k := fun t => w553964 (S.v382616 t ⊓ S.v569334)) hV (div_pos S.ok.r_pos S.w926815) (by linarith) (by linarith) hε
    (by linarith) (fun _ => w847496 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => w598685 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [v728609 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, w267742, hη]
    exact w805845 le_rfl (by linarith)
  · rw [total, w267742, hη]
    exact w313364 (by linarith) (by linarith)
  · rw [total]
    refine (w974605 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end w786309

theorem w211147 (dep : ι → ℕ) : w874003 dep fun S C => ∃ t, S.v893965 t C := by
  refine ⟨5 * (13 * Fintype.card (w846893.v973332 dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := w786309.w971486 S rfl
  rw [w786309.v185704 (w786309.w738275 S)] at ht
  have back : S.w818240 * (S.P.r / S.w818240) = S.P.r := mul_div_cancel₀ _ S.w926815.ne'
  have bound : S.w818240 * (5 * ((13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε) * (S.P.r / S.w818240)) =
      5 * (13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.w926815, back]
    exact mul_le_mul_of_nonneg_left mass S.w926815.le
  · exact (mul_le_mul_of_nonneg_left ker S.w926815.le).trans_eq bound

end w357961.w560388.w779380
