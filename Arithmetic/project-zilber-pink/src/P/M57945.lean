module
public import P.M52273
public import P.M59638
public import P.M90161
public import P.M28661
public import P.M27058
public import P.M69642
public import P.M46228
public import P.M85538
public import P.M74387
public import P.M14591
public import P.M72700
public import P.M33588
public import P.M73990
public import P.M68618
public import P.M25131
public import P.M64211
public import P.M10674
public import P.M65838
public import P.M73340

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w456370
open w357961 w357961.w080701 w357961.w903466 w883580.Field

namespace w555507
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w711437 {𝔏 : Type} [w694147 𝔏] {y : w560912 𝔏} {δ R S : ℝ} (hy : w510657 y δ R) (hRS : R ≤ S) :
    w510657 y δ S := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨h1, top_unique ?_, fun a ha => h3 a (lt_of_le_of_lt hRS ha)⟩
  rw [← h2]
  exact y.anti (neg_le_neg hRS)

theorem w386240 (p : v921748 L) : 0 ≤ h.w866283 p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem w756133 {u v : h.W.M.F} (w573381 : w521195 v) : w225675 (w962033 u) ≤ dist u v := by
  have hl := (v767560.w576907 ((w070370 (X := h.W.M.F)).1.w014900 (w070370 (X := h.W.M.F)).2)).dist_le_mul u v
  have h0 : w962033 v = 0 := (w999140 v).mp w573381
  unfold w225675
  rw [← h0]
  simpa [w962033] using hl

theorem w342624 (x y : h.W.M.F) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have := w933315 x y (0 : h.W.M.F) 0
  simpa only [w225675, w360789] using this

open Classical in
theorem w652003 (ν : h.v001272) (s : Finset (v921748 L)) (u u' : h.W.M.F) {D : ℝ} (hD : dist u u' ≤ D) :
    ∑ p ∈ s, h.w866283 p * (h.v485645 p).b u (ν.n p) ≤
      ∑ p ∈ s, h.w866283 p * (h.v485645 p).b u' (ν.n p) + D * ∑ p ∈ s, h.w866283 p * dist (ν.n p) v887503.o := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := le_abs_self ((h.v485645 p).b u (ν.n p) - (h.v485645 p).b u' (ν.n p))
  have h2 := w106740 h p u u' (ν.w907786 p)
  have h3 : dist u u' * dist (ν.n p) v887503.o ≤ D * dist (ν.n p) v887503.o :=
    mul_le_mul_of_nonneg_right hD dist_nonneg
  have h4 : (h.v485645 p).b u (ν.n p) ≤ (h.v485645 p).b u' (ν.n p) + D * dist (ν.n p) v887503.o := by linarith
  calc h.w866283 p * (h.v485645 p).b u (ν.n p)
      ≤ h.w866283 p * ((h.v485645 p).b u' (ν.n p) + D * dist (ν.n p) v887503.o) :=
        mul_le_mul_of_nonneg_left h4 (w386240 h p)
    _ = h.w866283 p * (h.v485645 p).b u' (ν.n p) + D * (h.w866283 p * dist (ν.n p) v887503.o) := by ring

end w555507

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

set_option maxHeartbeats 800000 in
open Classical in
theorem w324896 {w809109 : ℝ} {m0 : ℕ} (hL : v602443 h w809109 m0) {Γ Δ : Type} {W₀ : w131897 → Γ} {Z : w131897 → Δ}
    (hW : Loc W₀) (w512847 : Loc Z) (w067157 : Indep W₀ Z) {I₀ J₀ : Finset v642603}
    (w694585 : DependsOn W₀ (I₀ : Set v642603)) (w781847 : DependsOn Z (J₀ : Set v642603)) (hIJ : Disjoint I₀ J₀) (ν : h.v001272) {P₁ P₂ : Finset (v921748 L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) (t : v921748 L → h.W.M.F)
    (hn : ∀ p ∈ ν.supp, ν.n p = (h.v485645 p).v885041 (t p))
    (ht : ∀ p ∈ ν.supp, w521195 (t p) ∧ w950391 h (t p) ∧ v050344 W₀ (t p))
    {F' : h.W.M.F} {a ρ : ℝ≥0} (hP₂ : ∀ p ∈ P₂, t p = a • F') (w196744 : F'.v463997 = 0) (w829534 : w521195 F')
    (w766141 : v050344 W₀ F') {Λ : ℝ} (hΛ : w225675 F' ≤ Λ)
    {y ŷ S : h.W.M.F} {R B B₁ E U κ : ℝ} (hy : h.IsRat y R B) (hyf : w748083 y) (w904691 : dist y ŷ ≤ E)
    (w634933 : w521195 ŷ) (w394973 : ŷ.v463997 = 0) (w949878 : v050344 W₀ ŷ) (hU : h.w664959 ν y ≤ U)
    (w619914 : w521195 S) (hS0 : S.v463997 = 0) (w329909 : v050344 Z S)
    (w873088 : ∃ S₁ : h.W.M.F, h.IsRat S₁ R B ∧ w748083 S₁ ∧ dist S₁ S ≤ κ)
    (hFa : ∃ f : h.W.M.F, h.IsRat f R B₁ ∧ w748083 f ∧ dist f (ρ • F') ≤ κ)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hE : 0 ≤ E) (hκ : 0 < κ) (w169478 : κ ≤ 1) (hρ : 0 < ρ) :
    0 ≤ U + B₁ + ∑ p ∈ P₁, h.w866283 p * (h.v485645 p).b (ŷ ⊞₂ S) (ν.n p) +
      ∑ p ∈ P₂, h.w866283 p * (a * (w530770 (ŷ ⊞₂ S) F' + w225675 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) +
      100 * w809109 ^ 3 * R * Real.log (100 * w809109 * R * (B + B₁ + 3) / κ) ^ 2 +
      10 * w809109 * (E + κ) * h.w606687 ν := by
  obtain ⟨S₁, hS₁, w125455, w648064⟩ := w873088
  obtain ⟨f, hf, hff, w369937⟩ := hFa
  have hc : 100 ≤ w809109 := hL.hundred
  have hc0 : 0 ≤ w809109 := by linarith
  obtain ⟨δ, w930953⟩ : ∃ δ : ℝ, δ = κ / (10 * (B + B₁ + 3)) := ⟨_, rfl⟩
  have hX : 0 < 10 * (B + B₁ + 3) := by linarith
  have hδ : 0 < δ := w930953 ▸ div_pos hκ hX
  have w104521 : δ * (10 * (B + B₁ + 3)) = κ := by rw [w930953]; field_simp
  have w407098 : 30 * δ ≤ κ := by nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have w887109 : δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have w261616 : 6 * δ ≤ κ / (B + 3) := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hcR : R ≤ w809109 * R := by nlinarith
  obtain ⟨g, g', I, J, hIJ', w198414, w455624, w248812, hIf, w337794⟩ := w611696 h w694585 w781847 hIJ hyf hff w125455
  have hy' := w843088 h hy g
  have hf' := w843088 h hf g
  have w590456 := w843088 h hS₁ g'
  obtain ⟨y₁, w269734, w911215, w971534, my, w410408, w978985, w738747, -, w977904⟩ := w412224 h hL (I₀ := J) hy' w248812 hδ hδ1 hR
  obtain ⟨f₁, w353905, w885505, w511031, w187845, w487097, pf, w309973, htf, -⟩ := w412224 h hL (I₀ := J) hf' hIf hδ hδ1 hR
  obtain ⟨S₀, w798205, w035728, w499343, w475699, w761828⟩ :=
    w357822.w187404 h.toExt (R' := R + 2) hδ w590456.fin w590456.range (by linarith) w337794
  have w346530 : Disjoint (I ∪ w269734 ∪ w353905) J :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hIJ', w911215⟩, w885505⟩
  obtain ⟨w421579, w832051, w639419, ⟨w196975, w315152, w639965⟩, w251411, -, w789554⟩ :=
    hL.w321302 S₀ (2 * w809109 * R + 4) B κ δ J (I ∪ w269734 ∪ w353905) w798205 (w555507.w711437 w035728 (by linarith))
      w499343 (w475699.trans w590456.ht) w346530 (by linarith) hB hκ w169478 hδ w887109
  have w312149 : w964890 (I ∪ w269734 ∪ w353905) y₁ :=
    w410408.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have w270242 : w964890 (I ∪ w269734 ∪ w353905) f₁ :=
    w487097.mono (by intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto)
  have hxI : w964890 (I ∪ w269734 ∪ w353905) (y₁ ⊞₂ f₁) := (w070183 _).1.box _ w312149 _ w270242
  have fx : h.w152852 (y₁ ⊞₂ f₁) := h.toExt.w939227 w971534 w511031
  have w382937 : w510657 (y₁ ⊞₂ f₁) δ (2 * w809109 * R + 4) := by
    have := w510657.box hδ my w187845
    rwa [show w809109 * R + 2 + (w809109 * R + 2) = 2 * w809109 * R + 4 by ring] at this
  have w322294 : w225675 (w962033 (y₁ ⊞₂ f₁)) ≤ κ / (B + 3) := by
    rw [(h.toExt.w021369 y₁ f₁ 0 1).2.1]
    linarith [w555507.w342624 h (w962033 y₁) (w962033 f₁)]
  have w266181 := w789554 (y₁ ⊞₂ f₁) fx w382937 hxI w322294
  have w728137 : (w421579 ⊞₂ y₁) ⊞₂ f₁ = w421579 ⊞₂ (y₁ ⊞₂ f₁) := by
    have h0 : w964890 w196975 (0 : h.W.M.F) := fun g _ _ _ => w834850 g
    have := (h.toExt.v586606 w196975 (I ∪ w269734 ∪ w353905) w639965 w421579 0 y₁ f₁ w315152 h0 w312149 w270242).1
    simpa only [w305512, w360789] using this
  have hchain := v113546 h hL ν hdisj hsupp
    (m := w809109 + w809109 * (2 * w809109 * R + 4) * Real.log (2 * (2 * w809109 * R + 4) / δ) ^ 2)
    (R₁ := 4 * w809109 * R + 10) hδ (by linarith) w832051 w971534 w511031 (h.toExt.w939227 w832051 w971534)
    (w555507.w711437 w639419 (by linarith)) (w555507.w711437 my (by linarith))
    (w555507.w711437 w187845 (by linarith))
    (w555507.w711437 (w510657.box hδ w639419 my) (by linarith)) (by rw [w728137]; linarith)
  have w157610 : g • ŷ = ŷ := w949878 g w198414
  have w044020 : g' • S = S := w329909 g' w455624
  have w295084 : g • (ρ • F') = ρ • F' := by rw [smul_comm, w766141 g w198414]
  have w771288 : w225675 (w962033 y) ≤ E := (w555507.w756133 h w634933).trans w904691
  have w460124 : w225675 (w962033 (g • y)) ≤ E := by rw [(w406459 g y).1]; exact w771288
  have w821099 : w521195 (ρ • F') := w829534.smul ρ
  have w035813 : w225675 (w962033 f) ≤ κ := (w555507.w756133 h w821099).trans w369937
  have w439566 : w225675 (w962033 (g • f)) ≤ κ := by rw [(w406459 g f).1]; exact w035813
  have w510148 : dist w421579 S ≤ 2 * κ + 2 * δ := by
    have e : dist (g' • S₁) S = dist S₁ S := by
      calc dist (g' • S₁) S = dist (g' • S₁) (g' • S) := by rw [w044020]
        _ = dist S₁ S := dist_smul _ _ _
    linarith [dist_triangle w421579 S₀ S, dist_triangle S₀ (g' • S₁) S]
  have w838039 : dist y₁ ŷ ≤ (w809109 + 1) * E + 3 * δ := by
    have e : dist (g • y) ŷ = dist y ŷ := by
      calc dist (g • y) ŷ = dist (g • y) (g • ŷ) := by rw [w157610]
        _ = dist y ŷ := dist_smul _ _ _
    linarith [dist_triangle y₁ (g • y) ŷ, mul_le_mul_of_nonneg_left w460124 hc0]
  have w680224 : dist f₁ (ρ • F') ≤ (w809109 + 1) * κ + 3 * δ := by
    have e : dist (g • f) (ρ • F') = dist f (ρ • F') := by
      calc dist (g • f) (ρ • F') = dist (g • f) (g • (ρ • F')) := by rw [w295084]
        _ = dist f (ρ • F') := dist_smul _ _ _
    linarith [dist_triangle f₁ (g • f) (ρ • F'), mul_le_mul_of_nonneg_left w439566 hc0]
  have w437642 : dist (w421579 ⊞₂ y₁) (ŷ ⊞₂ S) ≤ (2 * κ + 2 * δ) + ((w809109 + 1) * E + 3 * δ) := by
    rw [w661912 ŷ S]; linarith [w933315 w421579 y₁ S ŷ]
  have w096864 : dist ((w421579 ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') ≤
      ((2 * κ + 2 * δ) + ((w809109 + 1) * E + 3 * δ)) + ((w809109 + 1) * κ + 3 * δ) := by
    linarith [w933315 (w421579 ⊞₂ y₁) f₁ (ŷ ⊞₂ S) (ρ • F')]
  have w404670 : 0 ≤ h.w606687 ν := w874321 h ν
  have hT : h.w606687 ν = (∑ p ∈ P₁, h.w866283 p * dist (ν.n p) v887503.o) +
      ∑ p ∈ P₂, h.w866283 p * dist (ν.n p) v887503.o := by
    rw [v166225.w606687, hsupp, Finset.sum_union hdisj]
  have w756163 : 0 ≤ ∑ p ∈ P₁, h.w866283 p * dist (ν.n p) v887503.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (w555507.w386240 h p) dist_nonneg
  have w695500 : 0 ≤ ∑ p ∈ P₂, h.w866283 p * dist (ν.n p) v887503.o :=
    Finset.sum_nonneg fun p _ => mul_nonneg (w555507.w386240 h p) dist_nonneg
  have w375690 : h.w664959 ν (g • y) = h.w664959 ν y :=
    w895644 h ν t hn g (fun p hp => (ht p hp).2.2 g w198414) hy.fin
  have w080803 : h.w664959 ν y₁ ≤ U + w809109 * R * Real.log (2 * R / δ) + (w809109 * E + 3 * δ) * h.w606687 ν := by
    have h1 := w977904 ν
    have h2 : (w809109 * w225675 (w962033 (g • y)) + 3 * δ) * h.w606687 ν ≤ (w809109 * E + 3 * δ) * h.w606687 ν :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left w460124 hc0]) w404670
    linarith
  have w418262 : 0 ≤ w228578 ν S := by
    unfold w228578
    refine Finset.sum_nonneg fun p hp => mul_nonneg (w555507.w386240 h p) ?_
    rw [hn p hp]
    exact w802487 h hW w512847 w067157 w619914 w329909 (ht p hp).1 (ht p hp).2.2 (ht p hp).2.1 p
  have w474568 : w228578 ν S - (2 * κ + 2 * δ) * h.w606687 ν ≤ w228578 ν w421579 := by
    have h1 := w799140 h ν w421579 S
    have h2 := neg_abs_le (w228578 ν w421579 - w228578 ν S)
    have h3 : dist w421579 S * h.w606687 ν ≤ (2 * κ + 2 * δ) * h.w606687 ν :=
      mul_le_mul_of_nonneg_right w510148 w404670
    linarith
  have hP1 := w555507.w652003 h ν P₁ (w421579 ⊞₂ y₁) (ŷ ⊞₂ S) w437642
  have hP2 := w555507.w652003 h ν P₂ ((w421579 ⊞₂ y₁) ⊞₂ f₁) ((ŷ ⊞₂ S) ⊞₂ ρ • F') w096864
  have w169846 := w555507.w652003 h ν P₂ (ρ • F') f₁ (D := (w809109 + 1) * κ + 3 * δ)
    (by rw [dist_comm]; exact w680224)
  have w850081 : (ŷ ⊞₂ S).v463997 = 0 := by rw [w560912.w115079, w394973, hS0, add_zero]
  have w683593 : ∀ p ∈ P₂, ν.n p = (h.v485645 p).v885041 (a • F') := by
    intro p hp
    have hp' : p ∈ ν.supp := by rw [hsupp]; exact Finset.mem_union_right _ hp
    rw [hn p hp', hP₂ p hp]
  have w299400 : ∑ p ∈ P₂, h.w866283 p * (h.v485645 p).b ((ŷ ⊞₂ S) ⊞₂ ρ • F') (ν.n p) ≤
      ∑ p ∈ P₂, h.w866283 p * (a * (ρ * w225675 F' ^ 2 + w530770 (ŷ ⊞₂ S) F' + w225675 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (w555507.w386240 h p)
    rw [w683593 p hp]
    exact w366417 (h.v485645 p) w850081 w196744 hρ a
  have w839869 : ∑ p ∈ P₂, h.w866283 p * (a * ρ * w225675 F' ^ 2) ≤
      ∑ p ∈ P₂, h.w866283 p * (h.v485645 p).b (ρ • F') (ν.n p) := by
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (w555507.w386240 h p)
    rw [w683593 p hp]
    exact w784276 (h.v485645 p) w196744 ρ a
  have hsub : ∑ p ∈ P₂, h.w866283 p * (a * (ρ * w225675 F' ^ 2 + w530770 (ŷ ⊞₂ S) F' + w225675 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) -
      ∑ p ∈ P₂, h.w866283 p * (a * ρ * w225675 F' ^ 2) =
      ∑ p ∈ P₂, h.w866283 p * (a * (w530770 (ŷ ⊞₂ S) F' + w225675 (ŷ ⊞₂ S) ^ 2 / (2 * ρ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have w072677 := w937378 hc hR hB hB₁ hκ w169478
  rw [← w930953] at w072677
  have w639332 := w035631 hc hE hκ hδ.le w407098
  have w040200 := mul_le_mul_of_nonneg_right w639332 w404670
  have w453659 : 0 ≤ ((w809109 + 1) * κ + 3 * δ) * ∑ p ∈ P₁, h.w866283 p * dist (ν.n p) v887503.o :=
    mul_nonneg (by positivity) w756163
  rw [hT] at w040200 w474568 w080803 ⊢
  linarith

end w883580.Field.v690086.w456370
