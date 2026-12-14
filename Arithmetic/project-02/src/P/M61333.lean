import P.M33791

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace w800636

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : w753444 L} [w030724 Ω F] {t : Ω}
  (k : w032377) (l : w606030) (ht : v696127 L t) (X : Frame Ω F) {b : w267866 L t} {M : w289150 Ω F S} (hM : w690427 b.1 M)
include k l ht X hM

theorem w431608 {J : Type} (A : Finset J) (G : J → S.w931005 → F) (m : J → ℤ) (hG : ∀ j, w076709 M (G j)) :
    w076709 M (∏ j ∈ A, G j ^ m j) ∧ w157548 M (∏ j ∈ A, G j ^ m j) = ∑ j ∈ A, m j • w157548 M (G j) := by
  obtain ⟨m1, w066881⟩ := l.mul L Ω F t ht X b S M hM
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨h1, h2, -⟩ := m1 1 one_ne_zero
    refine ⟨h1, h2.trans ?_⟩
    ext x
    simp [v432712 k.w482450.w907986 one_ne_zero, x.v976526 k.w482450.w633397]
  | insert j A hj ih =>
    obtain ⟨p1, p2, -⟩ := (w066881 _ (hG j)).1 (m j)
    obtain ⟨w087246, w105579, -⟩ := (w066881 _ p1).2.1 _ ih.1
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ⟨w087246, by rw [w105579, p2, ih.2]⟩

theorem w275443 (hF : w889322) (hG : w951072) {ι : Type} [Fintype ι] {s : ι → F} {Φ : Finset F} (hs : v665085 Φ s)
    (hΦ : w077896 M Φ) (x : w877358 Ω F) : lead b.1 x (w096292 M s (M.sp x)) = w553964 (v807956 s x b.1) := by
  obtain ⟨g1, g2, -, -, w120277⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have h1 := (l.one L Ω F t ht X b S M hM _ g1).1 x _ (M.w827493 x)
  rw [g2, ((hF L Ω F t ht ι s hs.1).1 x).1, neg_inj] at h1
  rw [w120277, lead, h1]

end w800636

theorem w617796 : w200967 := by
  intro k l hF hG hN hR L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  obtain ⟨X⟩ := k.w911203 (Ω := Ω) (F := F)
  have hC := k.w482450
  suffices h : ∀ b : w267866 L t, 0 ≤ E ∧ _ from ⟨(h (k.w551985 ht).some).1, fun b => (h b).2⟩
  intro b
  obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
  obtain ⟨g1, g2, -, w969539, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have g' := fun j => hG L Ω F t ht X b S M hM (κ j) (s' j) Φ (hs' j) hΦ
  obtain ⟨p1, p2⟩ := w800636.w431608 k l ht X hM Finset.univ (fun j => w096292 M (s' j)) m fun j => (g' j).1
  simp only [fun j => (g' j).2.1] at p2
  have hG' : ∀ β, (∏ j, w096292 M (s' j) ^ m j) β = ∏ j, w096292 M (s' j) β ^ m j := fun β => by simp
  generalize (∏ j, w096292 M (s' j) ^ m j) = G' at p1 p2 hG'
  rw [← p2] at hE
  have hz : w095070 Ω s σ = v964276 Ω σ + w157548 M (w096292 M s) := by rw [g2, w095070]
  have hc0 : b.1 (c b) ≠ 0 := (map_ne_zero _).2 (hc b).1
  have hmem : (c b)⁻¹ • φ ∈ w210261 M G' := fun β => by
    refine (((l.rings L Ω F t ht X b S M hM).2 β).2.2.1 _).2 fun V hV hO => ?_
    choose a ha using fun j => ((g' j).2.2.1 β).1
    have := (hc b).2 V hV a fun j => by
      rw [ha]
      exact ⟨(g' j).1.ne β, fun e => hO _ (((g' j).2.2.1 β).2 e)⟩
    simpa only [ha, hG'] using this
  obtain ⟨-, -, w179563, w413218, w225275, -⟩ := l.one L Ω F t ht X b S M hM _ p1
  obtain ⟨n1, w570428⟩ := (w413218 _).1 hmem
  rw [w225275, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc0), mul_one] at w570428
  refine ⟨fun x => ?_, ?_⟩
  · have := (hC.w335429 Ω F _ _).1 ((Submodule.smul_mem_iff _ (inv_ne_zero (hc b).1)).1 n1) x
    rw [x.w428718 hφ] at this
    rw [hE, Finsupp.add_apply, v432712 hC.w907986 hφ, Finsupp.zero_apply]
    omega
  have e := hR L Ω F t ht X b S M hM G' _ φ σ p1 g1 hφ hσ.1 (hE ▸ hz ▸ hd)
  unfold v629579 at e
  rw [← hE, ← hz] at e
  have e1 : E.sum (fun x j => (j : ℝ) * (w553964 (b.1 (x.val (σ / x.v901826 ^ x.v121985 σ))) - w553964 (v807956 s x b.1))) =
      E.sum fun x j => j * w553964 (b.1 (x.val (σ / w096292 M s (M.sp x)))) := Finset.sum_congr rfl fun x hx => by
    have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx)
    rw [hz, ← w507089.v323729 k l ht X hM g1 hσ.1 (M.w827493 x)] at h0
    simp only
    rw [← w418042 _ h0, (w902728 hC b.1 x).v964276 hσ.1 (g1.ne _), w800636.w275443 k l ht X hM hF hG hs hΦ, lead]
  have e2 : (w095070 Ω s σ).sum (fun x j => (j : ℝ) * (w553964 (b.1 (x.val (φ / x.v901826 ^ x.v121985 φ))) -
      ∑ j, m j * w553964 (v807956 (s' j) x b.1))) = (w095070 Ω s σ).sum fun x j => j * w553964 (b.1 (x.val (φ / G' (M.sp x)))) :=
    Finset.sum_congr rfl fun x hx => by
      have h0 := (hd x).resolve_right (Finsupp.mem_support_iff.1 hx)
      rw [hE, ← w507089.v323729 k l ht X hM p1 hφ (M.w827493 x)] at h0
      have hA := w902728 hC b.1 x
      simp only
      rw [← w418042 _ h0, hA.v964276 hφ (p1.ne _), hG', hA.v227210 _ _ fun j _ => zpow_ne_zero _ ((g' j).1.ne _),
        Finset.sum_congr rfl fun j _ => (hA.v802288 ((g' j).1.ne _) (m j)).trans
          (by rw [w800636.w275443 k l ht X hM hF hG (hs' j) hΦ]), lead]
  have hr' : ∀ i, M.v i σ / w422934 M (w096292 M s) i = r := fun i => by
    rw [hr i, ← (w969539 i).2, mul_div_cancel_right₀ _ ((l.one L Ω F t ht X b S M hM _ g1).2.2.1 i)]
  have w694113 : w162444 s 1 b.1 σ = r := by
    have := S.pos
    rw [(hN L Ω F t ht X b S M hM ι s Φ hs hΦ 1 σ (by simpa using hσ.2.1)).1]
    simp [w901410, hr', Finset.sup_const Finset.univ_nonempty]
  have w033666 : (∑ j, m j * (w574403 Ω (s' j)).v957260 : ℤ) = ∑ i, w246623 M G' i := by
    rw [← (l.deg L Ω F t ht X b S M hM _ p1).1, p2]
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp [v211053.v957260]
    | insert j A hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, v211053.w763942, v211053.w276862, ih]
  have w574061 : w553964 (b.1 (c b)) * (w574403 Ω s).v957260 ≤ ∑ i, w553964 (M.v i φ / w422934 M G' i) * w246623 M (w096292 M s) i := by
    rw [← g2, (l.deg L Ω F t ht X b S M hM _ g1).1, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (w599189
      (pos_iff_ne_zero.2 (div_ne_zero ((map_ne_zero _).2 hφ) (w179563 i))) (le_trans ?_ w570428)) (by exact_mod_cast (w969539 i).1)
    exact Finset.le_sup (f := fun i => M.v i φ / w422934 M G' i) (Finset.mem_univ i)
  simp only [hr', ← Finset.mul_sum] at e
  rw [e1, e2, w694113, w033666, Int.cast_sum]
  linarith

end w439130.w893729.Inter
