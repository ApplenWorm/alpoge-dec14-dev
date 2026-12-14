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

theorem w342987.w460749 (S : w342987 dep) (t : w846893.v973332 dep → ℕ) {a : w846893.v174850 dep}
    (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.w856897) :
    w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334) ≤ w553964 (S.v382616 (t + a)) := by
  have e := w193360 (S.h.μ (MvPolynomial.monomial a 1)) (S.v382616 t)
  have h₁ := w168669 ((S.w066179 a).v382616 t)
  have h₂ := w168669 (inf_le_inf_left (S.v382616 t) (S.w187603 h))
  linarith

namespace w786309
variable (S : w342987 dep)

private theorem w598685 {t t' : w846893.v973332 dep → ℕ}
    (ht : t ∈ v205952 (w484530 S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ v205952 (w484530 S) (3 * S.P.Δ) S.P.Δ) :
    w553964 (S.v382616 t) - w553964 (S.v382616 t ⊓ S.v569334) ≤ w553964 (S.v382616 t') := by
  have hq β : (0 : ℝ) < w484530 S β := one_pos.trans_le (w738275 S β)
  simp only [v185704 (w738275 S), div_lt_iff₀ (hq _), le_div_iff₀ (hq _)] at ht ht'
  have hN : 4 * S.P.Δ ≤ S.w856897 := by
    linarith [w400163 S, S.w360961, show S.P.N ≤ S.w856897 from Nat.le_ceil _]
  have hle β : t β ≤ t' β := by
    exact_mod_cast (by linarith [(ht β).2, (ht' β).1] : (t β : ℝ) ≤ t' β)
  convert S.w460749 t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => ?_ using 3
  · funext β; simp [Nat.add_sub_cancel' (hle β)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.sub_apply]
  refine (Nat.sub_le _ _).trans ((Nat.cast_le (α := ℝ)).1 ?_)
  push_cast
  nlinarith [(ht' β).2, hq β]

private theorem w267742 (a : ℝ) :
    ∑ t ∈ v205952 (w484530 S) a S.P.Δ, w553964 (S.v382616 t) = w553964 (S.m.a.G.v121055 (w114254 S a)) := by
  simpa only [top_inf_eq] using (w429242 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem w974605 : ∑ t ∈ v205952 (w484530 S) (2 * S.P.Δ) S.P.Δ, w553964 (S.v382616 t ⊓ S.v569334) ≤
    5 * Fintype.card (w846893.v973332 dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep)) := by
  simp only [inf_comm (S.v382616 _)]
  rw [← w429242 S.w605820]
  refine le_trans (w168669 (inf_le_inf_left _ (S.m.a.G.w020777 fun d hd _ => ?_))) S.kernel
  intro β
  linarith [(w918611 hd β).2, w400163 S, S.w360961, show S.P.N ≤ S.w856897 from Nat.le_ceil _]

private theorem v728609 {a : ℝ} (ha : 0 ≤ a) : (v205952 (w484530 S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (w846893.v973332 dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 := by
  refine (w966599 (w738275 S) ha (by linarith [S.w360961])).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (v258087 (by linarith [S.w360961]) zero_le_one
    S.ok.ε_pos.le (by linarith [S.ok.w641148])
    (by linarith [v582706 S, w281221 S, S.ok.ε_pos])) S.w926815.le

private theorem w332157 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (w846893.v973332 dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 ≤
      (v205952 (w484530 S) a S.P.Δ).card := by
  refine le_trans ?_ (w435501 (w738275 S) ha (by linarith [S.w360961]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (w648329 _ (by linarith [S.w360961]) (by linarith [w421817 S])
    (by linarith [S.ok.w641148])) S.w926815.le

private theorem w971486 {η : ℝ}
    (hη : η = (13 * Fintype.card (w846893.v973332 dep) + 1) * S.P.ε) :
    ∃ t ∈ v205952 (w484530 S) (2 * S.P.Δ) S.P.Δ,
      |w553964 (S.v382616 t) - S.P.r / S.w818240| ≤ 5 * η * (S.P.r / S.w818240) ∧
      w553964 (S.v382616 t ⊓ S.v569334) ≤ 5 * η * (S.P.r / S.w818240) := by
  have hΔ : 0 < S.P.Δ := by linarith [S.w360961]
  have hV := mul_pos (pow_pos hΔ (Fintype.card (w846893.v973332 dep))) S.w926815
  have hVr : S.P.Δ ^ Fintype.card (w846893.v973332 dep) * S.w818240 * (S.P.r / S.w818240) =
      S.P.r * S.P.Δ ^ Fintype.card (w846893.v973332 dep) := by field_simp [S.w926815.ne']
  have := v582706 S
  have := w281221 S
  have hε := S.ok.ε_pos
  subst hη
  refine w284972 hV (div_pos S.ok.r_pos S.w926815) (by positivity) (by linarith) hε
    (by linarith) (fun _ => w847496 _) (Finset.card_pos.1 ?_) ((v728609 S (by linarith)).trans ?_)
    ((w332157 S (by linarith)).trans' ?_) ?_ ?_ ?_ fun _ ht _ ht' => w598685 S ht ht'
  · exact_mod_cast (mul_pos (mul_pos (by linarith) (pow_pos hΔ _)) S.w926815).trans_le
      (w332157 S (a := 2 * S.P.Δ) (by linarith))
  all_goals try rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hV.le
  all_goals rw [hVr]
  · rw [w267742]; exact w805845 le_rfl (by linarith [w400163 S])
  · rw [w267742]; exact w313364 (by linarith) (by linarith [w400163 S])
  · exact (w974605 S).trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (mul_pos S.ok.r_pos (pow_pos hΔ _)).le)
end w786309

theorem w211147 (dep : ι → ℕ) : w874003 dep fun S C => ∃ t, S.v893965 t C := by
  refine ⟨5 * (13 * Fintype.card (w846893.v973332 dep) + 1), 1, by positivity, one_pos,
    fun S _ => ?_⟩
  obtain ⟨t, ht, hm, hk⟩ := w786309.w971486 S rfl
  rw [w786309.v185704 (w786309.w738275 S)] at ht
  have hP := S.w926815
  rw [← mul_div_assoc, le_div_iff₀ hP] at hm hk
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, by linarith⟩
  rw [show S.w818240 * w553964 (S.v382616 t) - S.P.r = (w553964 (S.v382616 t) - S.P.r / S.w818240) * S.w818240 by
    field_simp [hP.ne'], abs_mul, abs_of_pos hP]
  linarith

end w357961.w560388.w779380
