module

public import P.M34014
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M10674
public import P.M50433
public import P.M16159
public import P.M28661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def v711957 (v : w844553 p) : ℕ →₀ w702044 p := v.mapRange WittVector.constantCoeff (map_zero _)

private def v579139 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* w702044 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (w702044 p)

private def w618713 (g : w234091 p m) : (ℕ →₀ w702044 p) →ₗ[w702044 p] (ℕ →₀ w702044 p) :=
  Finsupp.linearCombination (w702044 p) fun l => (g.1 (v663444 l)).mapRange (v579139 p m) (map_zero _)

private theorem w167462 (x : ZMod (p ^ (m + 1))) : v579139 p m x = (x.val : w702044 p) := by
  rw [v579139, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem w912379 (g : w234091 p m) (a : w617383 p m) :
    w618713 g (a.mapRange (v579139 p m) (map_zero _)) = (g.1 a).mapRange (v579139 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, w618713, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : w617383 p m) = c • v663444 l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem w362400 (g : w234091 p m) (x : ℕ →₀ w702044 p) : w618713 g⁻¹ (w618713 g x) = x := by
  have : (w618713 g⁻¹).comp (w618713 g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : w618713 g (Finsupp.single l c) = c • (g.1 (v663444 l)).mapRange (v579139 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, w912379]
    have : (g⁻¹).1 (g.1 (v663444 l)) = v663444 l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ w702044 p) →ₗ[w702044 p] (ℕ →₀ w702044 p) => f x) this

private theorem w026179 (g : w234091 p m) (v : w844553 p) : v711957 (w988010 g v) = w618713 g (v711957 v) := by
  unfold v711957
  rw [w618713, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    w988010]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, w018176, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, w167462]

private theorem w669245 (v : w844553 p) : v.v522967 ↔ v711957 v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : v608917 p →+* w702044 p)).ne_zero
    exact this (by simpa [v711957] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [v711957] using hl)⟩

private theorem w261646 (g : w234091 p m) {v : w844553 p} (w573381 : v.v522967) : (w988010 g v).v522967 := by
  rw [w669245] at w573381 ⊢
  intro h
  rw [w026179] at h
  exact w573381 (by rw [← w362400 g (v711957 v), h, map_zero])

private theorem w183047 {A : Type} [Fintype A] (k : A) : w585325 A k ≠ 0 := Nat.succ_ne_zero _

private theorem w735014 {A : Type} [Fintype A] (r : A → v608917 p) (k : A) : w102906 r (w585325 A k) = r k := by
  classical
  simp [w102906, Finsupp.finsetSum_apply, Finsupp.single_apply, (w585325 A).injective.eq_iff]

private theorem w900347 {A : Type} [Fintype A] (r : A → v608917 p) {l : ℕ} (hl : ∀ k, w585325 A k ≠ l) :
    w102906 r l = 0 := by
  classical
  simp [w102906, Finsupp.finsetSum_apply, hl]

private theorem w823212 {A σ : Type} [Fintype A] {w : Matrix σ A (v608917 p)} (hw : w012146 w) (α : σ) :
    (w102906 (w α)).v522967 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨w585325 A k, by rw [w735014]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem w208565 (n : ℤ) :
    (p : v608917 p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : v608917 p) - (n : v608917 p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : v608917 p) = (((n : ZMod (p ^ (m + 1))).val : ℤ) : v608917 p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : v608917 p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem w367124 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (v663444 (w585325 A γ) : w617383 p m)) (w585325 A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (w585325 A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem w159960 {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ} (hl : ∀ β, w585325 A β ≠ l) :
    (∑ γ, c γ • (v663444 (w585325 A γ) : w617383 p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem w406487 (g : w234091 p m) {A : Type} [Fintype A] (r : A → v608917 p) :
    w988010 g (w102906 r) = ∑ k, r k • w018176 (g.1 (v663444 (w585325 A k))) := by
  rw [w988010, w102906, ← Finsupp.sum_finsetSum_index (h := fun l x => x • w018176 (g.1 (v663444 l))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section w618230
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : w234091 p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (v663444 (w585325 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (v663444 (w585325 A' β) : w617383 p m))
include hg

private theorem w194367 (r : A → v608917 p) {l : ℕ} (hl : ∀ β, w585325 A' β ≠ l) : w988010 g (w102906 r) l = 0 := by
  rw [w406487, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, w018176, Finsupp.mapRange_apply, hg, w159960 _ hl]
  simp

private theorem w829025 (w : Matrix σ A (v608917 p)) (α : σ) :
    (w988010 g (w102906 (w α))).v341837 (m + 1) (w102906 ((w * L.map (Int.cast : ℤ → v608917 p)) α)) := by
  intro l
  by_cases hl : ∃ β, w585325 A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [w735014, Matrix.mul_apply, w406487, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, w018176, Finsupp.mapRange_apply, hg, w367124, Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (w208565 _) _
  · simp only [not_exists] at hl
    rw [w194367 g L hg _ hl, w900347 _ hl, sub_zero]
    exact dvd_zero _
end w618230

theorem w689555 : w762519 := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a w512847 w189426 hw
  obtain ⟨g, w586492, w552813, hg⟩ := names p m Z L w512847 w189426
  have image : ∀ k, w205776 (v735729 m Z) (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 (w585325 A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, w357546, w080701.w703576.w514360]
    funext ω
    simp only [w205776, Function.comp_apply, w080701.v957874]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z w512847 β]
    rfl
  unfold w575309
  rw [w080701.w093033, w080701.w093033]
  refine congrArg _ (funext fun α => ?_)
  rw [w080701.w093033, w080701.w093033]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have w961853 : w102906 (w α) 0 = 0 := w900347 _ w183047
  have hvU := w823212 hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, w102906 (w α) l ≠ 0 →
      w205776 (v735729 m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
              (w357546 (Function.Embedding.refl ℕ) (v663444 l : w617383 p m)) =
        w205776 (v735729 m Z) (w357546 (Function.Embedding.refl ℕ) (g.1 (v663444 l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, w585325 A k = l := by
      by_contra hn
      exact hl (w900347 _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ w189426 k, image k]
  rw [move p W D S U lam m hU hI ok R (v735729 m Z) _ g (w102906 (w α)) _ w961853 hvU hj w586492 w552813 compat,
    R.Λ.congr _ _ _ (w194367 g L hg _ w183047) (w900347 _ w183047)
      (w261646 g hvU) hj (w829025 g L hg w α)]

end w920300.w296662.w565755
