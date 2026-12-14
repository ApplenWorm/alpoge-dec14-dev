module
public import P.M25131
public import P.M24021
public import P.M49982
public import P.M73990
import P.M73340
import P.M28661
import P.M12605
import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal

namespace w883580.Field.w255540
open w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w079723 (h : v166225 L) : h.v001272 := ⟨∅, fun _ => v887503.o, fun p => (h.v485645 p).w464316⟩

theorem w425228 (h : v166225 L) (y : h.W.M.F) : h.w664959 (w079723 h) y = h.v319926 y := by
  simp [v166225.w664959, w079723]

theorem w593996 {M : Type} [w694147 M] {y : w560912 M} {δ R : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (h : w510657 y (n * δ) R) : w510657 y δ R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, h2, h3⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : 0 < (n : ℝ) * δ := mul_pos hn' hδ
  have w389279 : a ≤ δ * ⌈a / δ⌉ := by
    have := Int.le_ceil (a / δ)
    rwa [div_le_iff₀ hδ, mul_comm] at this
  have w872992 : δ * ⌈a / δ⌉ ≤ (n * δ) * ⌈a / (n * δ)⌉ := by
    have hc : a / (n * δ) ≤ ⌈a / (n * δ)⌉ := Int.le_ceil _
    have hc' : a / δ ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by
      push_cast
      rw [div_le_iff₀ hnd] at hc
      rw [div_le_iff₀ hδ]
      nlinarith
    have := Int.ceil_le.2 hc'
    have h' : ((⌈a / δ⌉ : ℤ) : ℝ) ≤ ((n * ⌈a / (n * δ)⌉ : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    nlinarith
  apply le_antisymm
  · rw [h1 a]
    exact y.anti w872992
  · exact y.anti w389279

theorem w323305 {M : Type} [w694147 M] {y : w560912 M} {δ R : ℝ} (h : w510657 y δ R) {t : ℝ≥0} (ht : 0 < t) :
    w510657 (t • y) (t * δ) (t * R) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have w846707 : t ≠ 0 := ht.ne'
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [w560912.w927538 w846707, w560912.w927538 w846707, h1 (a / t), div_div, mul_assoc, mul_div_cancel_left₀ _ ht']
  · rw [w560912.w927538 w846707, neg_div, mul_div_cancel_left₀ _ ht', h2]
  · rw [w560912.w927538 w846707]
    apply h3
    rw [gt_iff_lt, lt_div_iff₀ htp, mul_comm]
    exact ha

theorem w124233 (h : Ext L) (g : w354531 v642603) {y : h.W.M.F} {δ R : ℝ} (hy : w510657 y δ R) :
    w510657 (h.W.v481252 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [w058570.w372066, w058570.w372066, ← h1 a]
  · rw [w058570.w372066, h2]; simp
  · rw [w058570.w372066, h3 a ha]; simp

theorem w565366 {h : Ext L} {K K' : Finset v642603} {x x' : h.W.M.F} (hx : w964890 K x)
    (hx' : w964890 K' x') : w964890 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx.mono Finset.subset_union_left g I' hg hd
  have e' := hx'.mono Finset.subset_union_right g I' hg hd
  rw [w058570.v050755] at e e' ⊢
  rw [w058570.w648701, e, e']

theorem w592838 {h : Ext L} {K : Finset v642603} {x : h.W.M.F} (hx : w964890 K x) (c : ℝ≥0) :
    w964890 K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [w058570.v050755] at e ⊢
  rw [w058570.w527087, e]

theorem w281504 {h : Ext L} (x : h.W.M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [w658576, w224828]
  norm_num

theorem w781714 {h : Ext L} (x : h.W.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

theorem w293002 {h : Ext L} (x : h.W.M.F) : x ⊞₂ x = (2 : ℝ≥0) • x := by
  have e := w224828 (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e]
  norm_num

end w883580.Field.w255540

namespace w883580.Field.w264774
open w357961 w903466 v767560

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w351926 : ∃ C : ℝ, ∀ (w421579 v : h.W.M.F) (R₁ R₂ δ δ' : ℝ) (m : ℕ) (J' K I' : Finset v642603),
    h.w152852 w421579 → w510657 w421579 δ R₁ → w080701.w964890 J' w421579 → h.w152852 v → w510657 v δ' R₂ →
    w080701.w964890 K v → Disjoint K (J' ∪ I') → 1 ≤ m → δ = m * δ' → 0 < δ' → δ ≤ 1 → 1 ≤ R₁ → 1 ≤ R₂ →
    ∃ (v' : h.W.M.F) (K' : Finset v642603), h.w152852 v' ∧ w510657 v' (δ' / 2) R₂ ∧ w080701.w964890 K' v' ∧
      Disjoint K' (J' ∪ I') ∧ w080701.w962033 v' = w080701.w962033 v ∧
      w225675 v' ^ 2 = (w225675 v ^ 2 + w225675 (w080701.w962033 v) ^ 2) / 2 ∧
      h.v319926 (w421579 ⊞₂ v') ≤ h.v319926 (w421579 ⊞₂ v) + C * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') := by
  classical
  obtain ⟨w010438, w536415⟩ := h.w631431
  set w277002 := max w010438 0 with w590289
  have hB0 : h.w292158 w277002 := w536415 w277002 (le_max_left _ _)
  refine ⟨w277002 / 2, ?_⟩
  intro w421579 v R₁ R₂ δ δ' m J' K I' w974013 w276320 w315152 w498977 w230514 w118537 hdisj hm hδ w472162 hδ1 hR₁ hR₂
  obtain ⟨g, K₂, hK₂, hex⟩ := w080701.w070184 K (J' ∪ I')
  have w994600 := (w080701.w617952.renaming hex).1
  set w := g • v with w381514
  have w666194 : w = h.W.v481252 g v := w058570.v050755 h.W g v
  have w631577 : h.w152852 w := w666194 ▸ h.w931878 g w498977
  have w777156 : w510657 w δ' R₂ := w666194 ▸ w255540.w124233 h.toExt g w230514
  have hwK : w080701.w964890 K₂ w := by
    have e := w080701.w964890.w800454 (I := ∅) (by simpa using w118537) hex (by simp)
    simpa using e
  have w980549 : Disjoint K K₂ := (hK₂.mono_right Finset.subset_union_left).symm
  have w213934 : Disjoint J' (K ∪ K₂) := by
    refine Finset.disjoint_union_right.2 ⟨?_, ?_⟩
    · exact (hdisj.mono_right Finset.subset_union_left).symm
    · exact (hK₂.mono_right (fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _ hx))).symm
  set v' := (1 / 2 : ℝ≥0) • (v ⊞₂ w) with w509176
  have hvw : v ⊞₂ w = (2 : ℝ≥0) • v' := (w255540.w781714 (v ⊞₂ w)).symm
  have w080318 : h.w152852 v' := by
    have e := h.w178366 (1 / 2 : ℝ≥0) 0 (h.w939227 w498977 w631577)
    simp only [w560912.w352774] at e
    exact e
  have w034140 : w080701.w964890 (K ∪ K₂) v' := w255540.w592838 (w255540.w565366 w118537 hwK) _
  have hp := h.toExt.w021369 v w (1 / 2) g
  have w683248 : w080701.w962033 w = w080701.w962033 v := (h.toExt.w021369 v v 0 g).2.2.2
  have w544673 : w080701.w962033 v' = w080701.w962033 v := by
    rw [w509176, (h.toExt.w021369 (v ⊞₂ w) v (1 / 2) g).2.2.1, (h.toExt.w021369 v w 0 g).2.1, w683248,
      w255540.w281504]
  have w728137 := h.toExt.v586606 K K₂ w980549 v v w w w118537 w118537 hwK hwK
  have w653346 : w225675 w ^ 2 = w225675 v ^ 2 := by
    rw [← w206583, ← w206583, w666194, w058570.w808764]
  have hip : w530770 v w = w225675 (w080701.w962033 v) ^ 2 := by
    rw [w728137.2.1, w683248, w206583]
  refine ⟨v', K ∪ K₂, w080318, ?_, w034140, ?_, w544673, ?_, ?_⟩
  ·
    have e := w255540.w323305 (w510657.box w472162 w230514 w777156) (t := (1 / 2 : ℝ≥0)) (by norm_num)
    convert e using 2
    · push_cast; ring
    · push_cast; ring
  · exact Finset.disjoint_union_left.2 ⟨hdisj, hK₂.mono_right Finset.subset_union_right⟩
  ·
    rw [w509176, w889675, mul_pow, w909958, w653346, hip]
    push_cast
    ring
  ·
    have w044020 : g • w421579 = w421579 := w315152 g (K ∪ K₂) w994600 w213934
    set a := w421579 ⊞₂ v with w692773
    have haF : h.w152852 a := h.w939227 w974013 w498977
    have hga : g • a = w421579 ⊞₂ w := by
      rw [w692773, w058570.v050755, w058570.w648701, ← w058570.v050755, ← w058570.v050755, w044020]
    have w305990 : h.w152852 (g • a) := by rw [w058570.v050755]; exact h.w931878 g haF
    have w884580 : δ' ≤ δ := by
      rw [hδ]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have w988865 : w510657 w421579 δ' R₁ := w255540.w593996 w472162 hm (hδ ▸ w276320)
    have haM : w510657 a δ' (R₁ + R₂) := w510657.box w472162 w988865 w230514
    have w506218 : w510657 (g • a) δ' (R₁ + R₂) := by
      rw [w058570.v050755]; exact w255540.w124233 h.toExt g haM
    have w046396 := hB0 a (g • a) δ' (R₁ + R₂) w472162 (by linarith) haF w305990 haM w506218 (w255540.w079723 h) ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero, w255540.w425228] at w046396
    have w149566 : h.v319926 (g • a) = h.v319926 a := by rw [w058570.v050755]; exact h.w828727 g haF
    have hvw' : w080701.w964890 (K ∪ K₂) v := w118537.mono Finset.subset_union_left
    have hww' : w080701.w964890 (K ∪ K₂) w := hwK.mono Finset.subset_union_right
    have w795422 : a ⊞₂ g • a = (2 : ℝ≥0) • (w421579 ⊞₂ v') := by
      rw [hga, w692773, (h.toExt.v586606 J' (K ∪ K₂) w213934 w421579 w421579 v w w315152 w315152 hvw' hww').1, hvw,
        w255540.w293002, ← w658576]
    have h2 : h.v319926 (a ⊞₂ g • a) = 2 * h.v319926 (w421579 ⊞₂ v') := by
      rw [w795422]
      have e := h.w315560 (2 : ℝ≥0) 0 (w421579 ⊞₂ v')
      simp only [w560912.w352774] at e
      exact_mod_cast e
    rw [h2, w149566] at w046396
    have e : w277002 / 2 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') =
        w277002 * (R₁ + R₂) * Real.log (2 * (R₁ + R₂) / δ') / 2 := by ring
    rw [e]
    linarith

end w883580.Field.w264774
