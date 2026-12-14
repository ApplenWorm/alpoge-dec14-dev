import P.M11548
import P.M51342
import P.M17967

noncomputable section

namespace w439130.w893729.v024315.w419139

open Module w902588 IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]
  {t : Ω} {X : Frame Ω F} {b : w267866 L t} {S : w753444 L} {M : w289150 Ω F S}

theorem w874764 (k : w439130.w893729.w032377) (hB : v696127 L t) (hM : w887255 X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    {β : S.w931005} {x : w877358 Ω F} (hx : M.Over x β) : x.v494659 0 (q * M.gen X β ^ 2) := by
  by_cases hp : q * M.gen X β ^ 2 = 0
  · exact Or.inl hp
  have h0 : q ≠ 0 := fun h => hp (by rw [h, zero_mul])
  have hg := (k.form.w702814 L Ω F t hB X b S M hM.pre β 2 q).2.2.1 h0 x hx
  have hR := (k.w482450.w335429 Ω F ((2 : ℤ) • X.K + 0) q).1 hq x
  rw [x.w428718 h0] at hR
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at hR
  rw [x.w428718 hp]
  simp only [zpow_ofNat] at hg
  rw [hg]
  linarith

theorem w228450 (k : w439130.w893729.w032377) (hB : v696127 L t) (hM : w887255 X b.1 M) {q : F} (hq : q ∈ X.R 2 0)
    (hn : w460837 X 2 b.1 q ≤ 1) (β : S.w931005) : q * M.gen X β ^ 2 ∈ M.v129527 β := by
  have hc := (k.form.w460837 L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2
  have hg := k.form.w702814 L Ω F t hB X b S M hM.pre β 2 q
  simp only [zpow_ofNat] at hg
  rw [hc] at hn
  refine ⟨fun x hx => w874764 k hB hM hq hx, ?_, ?_⟩
  · rw [hg.1]
    exact (Finset.le_sup (f := fun i => M.w393737 X 2 i q) (Finset.mem_univ _)).trans hn
  · rw [hg.2.1]
    exact (Finset.le_sup (f := fun i => M.w393737 X 2 i q) (Finset.mem_univ _)).trans hn

omit [Algebra L Ω] in
theorem w976331 (k : w439130.w893729.w032377) (β : S.w931005) : (1 : F) ∈ M.v129527 β := by
  refine ⟨fun x _ => ?_, by rw [map_one], by rw [map_one]⟩
  have := x.w133803 k.w482450.w041664 (1 : Ω)
  rwa [map_one] at this

omit [Algebra L Ω] in
theorem w409953 (k : w439130.w893729.w032377) {β : S.w931005} {a a' : F} (ha : a ∈ M.v129527 β) (ha' : a' ∈ M.v129527 β) :
    a - a' ∈ M.v129527 β :=
  ⟨fun x hx => x.w305260 k.w482450.w633397 k.w482450.w252861 (ha.1 x hx) (ha'.1 x hx),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.1 ha'.2.1),
    (Valuation.map_sub _ _ _).trans (max_le ha.2.2 ha'.2.2)⟩

omit [w030724 Ω F] in
theorem w439618 (hM : w887255 X b.1 M) {β : S.w931005} {a : F} (ha : a ∈ M.v129527 β) {x : w877358 Ω F}
    (hx : M.Over x β) : b.1 (x.val a) ≤ 1 := by
  have h := (hM.value β a ha).2 x hx
  have e : x.val a = (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) + algebraMap L Ω (β.2.val (M.red β.1 a)) := by
    ring
  rw [e]
  exact (b.1.map_add _ _).trans (max_le h.le (b.v179990 _))

theorem v082918 (k : w439130.w893729.w032377) (hB : v696127 L t) (hM : w887255 X b.1 M) {β : S.w931005} {x : w877358 Ω F}
    (hx : M.Over x β) {ι : Type} (s : Finset ι) (a : ι → Ω) (q : ι → F) (hq : ∀ i, q i ∈ X.R 2 0) :
    x.val ((∑ i ∈ s, a i • q i) * M.gen X β ^ 2) = ∑ i ∈ s, a i * x.val (q i * M.gen X β ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_mul, Finset.sum_empty]
    exact (x.v089108 k.w482450 (Or.inl rfl)).2 (Or.inl rfl)
  | insert j s hj ih =>
    have hs : ∑ i ∈ s, a i • q i ∈ X.R 2 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq i)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mul,
      x.v854966 k.w482450.w633397 k.w482450.w252861 k.w482450.w041664 k.w482450.w701526
        (w874764 k hB hM (Submodule.smul_mem _ _ (hq j)) hx) (w874764 k hB hM hs hx), ih, smul_mul_assoc,
      x.v210575 k.w482450 _ (w874764 k hB hM (hq j) hx)]

theorem w502884 (k : w439130.w893729.w032377) (hB : v696127 L t) (hM : w887255 X b.1 M) {P : Finset S.w931005}
    (hP : w439130.w893729.w740853 X b.1 M P) (hfin : Module.Finite Ω (X.R 2 0)) :
    w902588.v885827 b.1 (w460837 X 2 b.1) (X.R 2 0) := by
  obtain ⟨i₀⟩ := S.pos
  have := k.w482450.w807625 L (S.K i₀)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (w877358 L (S.K i₀)))
  have hD : X.D (M.z i₀) ≠ 0 := by
    intro hD
    obtain ⟨s₃, -, -, w107972⟩ := hP.gen ⟨i₀, P₀⟩
    have hg := (k.form.w702814 L Ω F t hB X b S M hM.pre ⟨i₀, P₀⟩ 3 s₃).1
    have h0 : M.w393737 X 3 i₀ s₃ = 0 := by simp [w289150.w393737, hD]
    simp only [zpow_ofNat] at hg
    rw [h0, Valuation.zero_iff] at hg
    apply w107972
    rw [hg, (hM.w156057 _ 0 (by simp)).2 (by simp)]
    exact (P₀.v089108 k.w482450 (Or.inl rfl)).2 (Or.inl rfl)
  have hs : (fun i => (X.D (M.z i) ^ (2 : ℤ))⁻¹) ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp [hD] at this
  refine (hM.dim _ (X.R 2 0) hs hfin).congr fun q hq => ?_
  rw [(k.form.w460837 L Ω F t hB X b S M hM.pre 2 (by norm_num) q hq).2]
  simp [w289150.w393737, div_eq_mul_inv]

theorem v570682 (k : w439130.w893729.w032377) (hB : v696127 L t) (hM : w887255 X b.1 M)
    (w119982 : w902588.v885827 b.1 (w460837 X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.w931005}
    {x : w877358 Ω F} (hx : M.Over x β) : b.1 (x.val (q * M.gen X β ^ 2)) ≤ w460837 X 2 b.1 q := by
  obtain ⟨r, f, hs, hf⟩ := w119982
  have hfR : ∀ i, f i ∈ X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨a, rfl⟩ := w430315.v361618 q (hs ▸ hq)
  rw [v082918 k hB hM hx _ a f hfR, hf]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right zero_le ?_).trans (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i))
  exact w439618 hM (w228450 k hB hM (hfR i) (hf.apply i).le β) hx

theorem v847862 (k : w439130.w893729.w032377) (hB : v696127 L t) (hM : w887255 X b.1 M)
    (w119982 : w902588.v885827 b.1 (w460837 X 2 b.1) (X.R 2 0)) {q : F} (hq : q ∈ X.R 2 0) {β : S.w931005}
    {x x' : w877358 Ω F} (hx : M.Over x β) (hx' : M.Over x' β) :
    b.1 (x.val (q * M.gen X β ^ 2) + x'.val (q * M.gen X β ^ 2)) ≤ w460837 X 2 b.1 q :=
  (b.1.map_add _ _).trans (max_le (v570682 k hB hM w119982 hq hx) (v570682 k hB hM w119982 hq hx'))

theorem v859438 (k : w439130.w893729.w032377) (hB : v696127 L t) (hM : w887255 X b.1 M) {P : Finset S.w931005}
    (hP : w439130.w893729.w740853 X b.1 M P) : ∀ β ∈ P, S.w224517 β ∉ P := by
  intro β hβ hβ'
  obtain ⟨φ, hφ, hn, w573381⟩ := hP.free β hβ
  have w925635 : β ∈ S.v259673 := hP.sub hβ
  have w713276 : S.w224517 β ≠ β := by
    unfold w753444.v259673 at w925635
    exact (Set.Finite.mem_toFinset _).1 w925635
  have h1 := w573381 β hβ
  have h2 := w573381 (S.w224517 β) hβ'
  simp only [↓reduceIte] at h1
  simp only [w713276, ↓reduceIte] at h2
  rw [(k.model.w140320 L Ω F t hB X b S M hM.pre β w925635).1, neg_sq] at h2
  have h3 := hM.w901253 b.2.1 (w228450 k hB hM hφ hn β)
  rw [h1, h2] at h3
  exact one_ne_zero h3

theorem v948563 (k : w439130.w893729.w032377) (hg : 2 ≤ w236986 Ω F) : 0 < finrank Ω (X.R 2 0) := by
  have h0 : (0 : v211053 Ω F).v957260 = 0 := by simp [v211053.v957260]
  have hK := k.w482450.w350606 Ω F X
  have hd := k.w482450.w556807 Ω F ((2 : ℤ) • X.K + 0) (by
    rw [v211053.w763942, v211053.w276862, hK, h0]
    have : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
    linarith)
  have hR : (finrank Ω (X.R 2 0) : ℤ) = _ := hd
  rw [v211053.w763942, v211053.w276862, hK, h0] at hR
  have : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
  have : (0 : ℤ) < finrank Ω (X.R 2 0) := by rw [hR]; linarith
  exact_mod_cast this

end w439130.w893729.v024315.w419139
