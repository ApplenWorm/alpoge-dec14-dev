module
public import P.M31661
public import P.M59638
public import P.M19620
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L}

theorem w273531 (hI : w595660 h) (p : v921748 L) {Γ Δ : Type} [Fintype Γ] {E : w131897 → Γ} (hE : w369767 E)
    {Z : w131897 → Δ} (hi : Indep E Z) {q y : h.W.M.F} (hq : v050344 Z q) (w190203 : w521195 q) (hy : v050344 Z y)
    (hy0 : w521195 y) (t : ℝ≥0) :
    (h.v485645 p).b y ((h.v485645 p).v885041 (q ⊞₂ t • w851296 h.W E)) ≤ (h.v485645 p).b y ((h.v485645 p).v885041 q) := by
  classical
  haveI : h.W.IsDense := Ext.w175832 h.toExt
  obtain ⟨B, w550553, w182151⟩ := w369767.w503276 hE hi
  have hFE : w851296 h.W E = B.top h.W := by
    unfold w851296 w036615.top
    rw [w550553]
  rw [hFE]
  have hcone := Ext.w038301 h.toExt
  have w364524 : w521195 (B.top h.W) := (B.w252960 (W := h.W)).1
  have w901643 : w521195 (B.v480196 h.W) := (B.w252960 (W := h.W)).2
  have w595136 : w521195 (0 : h.W.M.F) := by
    have h0 := hcone.2.2 0 _ w364524
    rwa [w903466.zero_smul'] at h0
  set 𝒦 : Set h.W.M.F := {x | w521195 x ∧ B.w662836 x}
  have w209780 : w848504 𝒦 := by
    refine ⟨⟨w595136, (w607628 (X := h.W.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨hcone.2.2 c x hx.1, (w607628 (X := h.W.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨hcone.2.1 x x' hx.1 hx'.1, (w607628 (X := h.W.M.F) B).1.box x hx.2 x' hx'.2⟩
  have w175351 : ∀ x ∈ 𝒦, w521195 x ∧ B.w662836 x := fun x hx => hx
  have w008460 : (B.top h.W).v463997 = 0 := w364524.v463997
  have w315921 : (B.v480196 h.W).v463997 = 0 := w901643.v463997
  have w685535 : t • B.top h.W ∈ 𝒦 := w209780.smul t _ ⟨w364524, (w036615.w208856 (W := h.W) B).1⟩
  have w866745 : t • B.v480196 h.W ∈ 𝒦 := w209780.smul t _ ⟨w901643, (w036615.w208856 (W := h.W) B).2⟩
  have w304729 : B.w932892 h.W q := v050344.v187697 hq w182151
  have w902913 : B.w932892 h.W (0 : h.W.M.F) := v050344.v187697 ((w140289 Z).1.zero) w182151
  have w096621 : B.w932892 h.W y := v050344.v187697 hy w182151
  have w728137 := w280000 w209780 w175351 w685535 w866745 w304729 w902913
  have w689457 := w280000 w209780 w175351 w685535 w685535 w304729 w902913
  have hnt : B.v480196 h.W ⊞₂ B.top h.W = 0 := w352282.v431133 (W := h.W) B
  have hsq : w225675 (B.v480196 h.W) ^ 2 + w225675 (B.top h.W) ^ 2 + 2 * w530770 (B.v480196 h.W) (B.top h.W) = 0 := by
    rw [← w909958, hnt, w986523]; ring
  have w461071 : |w530770 (B.v480196 h.W) (B.top h.W)| ≤ w225675 (B.v480196 h.W) * w225675 (B.top h.W) := w248048 _ _
  have hnn : w225675 (B.v480196 h.W) = w225675 (B.top h.W) := by
    have w112245 : -(w225675 (B.v480196 h.W) * w225675 (B.top h.W)) ≤ w530770 (B.v480196 h.W) (B.top h.W) := by
      linarith [neg_abs_le (w530770 (B.v480196 h.W) (B.top h.W))]
    have w354342 : (w225675 (B.v480196 h.W) - w225675 (B.top h.W)) ^ 2 =
        w225675 (B.v480196 h.W) ^ 2 + w225675 (B.top h.W) ^ 2 - 2 * (w225675 (B.v480196 h.W) * w225675 (B.top h.W)) := by ring
    have h1 : (w225675 (B.v480196 h.W) - w225675 (B.top h.W)) ^ 2 ≤ 0 := by
      rw [w354342]; linarith [hsq, w112245]
    have h2 : w225675 (B.v480196 h.W) - w225675 (B.top h.W) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have w322118 : w530770 (B.top h.W) (B.v480196 h.W) = -w225675 (B.top h.W) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [w044525]; linarith
  have hsum : t • B.v480196 h.W ⊞₂ t • B.top h.W = 0 := by rw [← w658576, hnt, w903466.v171606]
  have hx0 : (q ⊞₂ t • B.top h.W).v463997 = 0 := by
    rw [w560912.w115079, w190203.v463997, w560912.w064075, w008460]; ring
  have hu0 : (t • B.v480196 h.W).v463997 = 0 := by rw [w560912.w064075, w315921, mul_zero]
  have w343311 : (t • B.top h.W).v463997 = 0 := by rw [w560912.w064075, w008460, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((h.v485645 p).v885041 (c • t • B.v480196 h.W)) ((h.v485645 p).v885041 (c • t • B.top h.W)) =
      c * dist (t • B.v480196 h.W) (t • B.top h.W) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.v480196 h.W) (t • B.top h.W) =
        dist ((c * t) • B.v480196 h.W) ((c * t) • B.top h.W) := by
      rw [w903466.v039638, w903466.v039638, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, w903466.zero_smul', w903466.zero_smul', dist_self, dist_self]
    · have w702062 : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (w142571.F (Setoid.ker E)).v818032 := w437213 hE.1
      have hxn : ((w142571.w747705 ⊤ B.I).move B.g.1).v818032 := (w497121 B.I).move B.g.2
      have w406352 : B.top h.W = h.W.F (w142571.F (Setoid.ker E)) := by
        unfold w036615.top; rw [w550553]
      have w523588 : B.v480196 h.W = h.W.F ((w142571.w747705 ⊤ B.I).move B.g.1) := by
        unfold w036615.v480196 w457746
        rw [w058570.v050755, w058570.w692932 _ _ (w497121 B.I)]
      obtain ⟨w231743, hIn⟩ := hxn
      obtain ⟨w779882, w982066⟩ := hxt
      have hpn : (((w142571.w747705 ⊤ B.I).move B.g.1).v563462 ((c * t : ℝ≥0) : ℝ)).v818032 := ⟨w231743, hIn.v563462 w702062⟩
      have w167635 : ((w142571.F (Setoid.ker E)).v563462 ((c * t : ℝ≥0) : ℝ)).v818032 := ⟨w779882, w982066.v563462 w702062⟩
      have hsn : (c * t) • B.v480196 h.W = h.W.F (((w142571.w747705 ⊤ B.I).move B.g.1).v563462 ((c * t : ℝ≥0) : ℝ)) := by
        rw [w523588, h.W.scale (c * t) _ ha ⟨w231743, hIn⟩]
      have hst : (c * t) • B.top h.W = h.W.F ((w142571.F (Setoid.ker E)).v563462 ((c * t : ℝ≥0) : ℝ)) := by
        rw [w406352, h.W.scale (c * t) _ ha ⟨w779882, w982066⟩]
      have hm1 : ((c * t) • B.v480196 h.W).v463997 = 0 := by rw [w560912.w064075, w315921, mul_zero]
      have w304552 : ((c * t) • B.top h.W).v463997 = 0 := by rw [w560912.w064075, w008460, mul_zero]
      have key := hI p _ _ hpn w167635
      rw [← hsn, ← hst, w738729 hm1, w738729 w304552] at key
      exact key
  have hip : w530770 (q ⊞₂ t • B.top h.W) (t • B.v480196 h.W) + w530770 (q ⊞₂ t • B.top h.W) (t • B.top h.W) = 0 := by
    have e1 : w530770 (q ⊞₂ t • B.top h.W) (t • B.v480196 h.W) = w530770 (t • B.top h.W) (t • B.v480196 h.W) + w530770 q 0 := by
      rw [w661912 q, ← w728137.2.1, w360789]
    have e2 : w530770 (q ⊞₂ t • B.top h.W) (t • B.top h.W) = w530770 (t • B.top h.W) (t • B.top h.W) + w530770 q 0 := by
      rw [w661912 q, ← w689457.2.1, w360789]
    have e0 : w530770 q (0 : h.W.M.F) = 0 := by
      have := w335579 (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, w903466.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, w335579, w335579, w322118, w206583]; ring
  have w003997 : w530770 y (t • B.v480196 h.W) = 0 := by
    rw [w044525]; exact w887121 w866745.1 w866745.2 w096621
  have w266882 : (q ⊞₂ t • B.top h.W) ⊞₂ t • B.v480196 h.W = q := by
    have := w728137.2.2
    rw [w360789, w360789] at this
    rw [w661912 q, this, w661912 (t • B.top h.W), hsum, w305512]
  have key := w345585 (h.v485645 p) hx0 hu0 w343311 hy0.v463997 hsum hiso hip
  rw [w003997, add_zero, w266882] at key
  exact key

end w883580.Field.v690086
