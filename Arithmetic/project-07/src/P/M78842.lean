module

public import P.M55302
public import P.M26432

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {I : Type} [Fintype I]

namespace w478601
variable (F : w478601 M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def v804236 (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def w779923 (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.v804236 f Z n
def w441683 (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ v602622 Z, F.p {k | h k = m} w ∈ v602622 Z

variable {F}
theorem v208099.v791119 {c : w904492.v174840 M} (hc : F.v208099 c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  simp only [(hc n).1, Int.cast_le]
theorem v208099.w979995 {c : w904492.v174840 M} (hc : F.v208099 c f) (n : ℤ) : c.z'.step (-n) = F.E {k | f k ≤ n} := by
  simp only [(hc (-n)).2, neg_le_neg_iff, Int.cast_le]
theorem v208099.w888118 {c : w904492.v174840 M} (hc : F.v208099 c f) (Z : M.Sub Unit) : c.w888118 Unit Z = F.w779923 f Z := by
  refine iSup_congr fun n => ?_
  rw [w778425, w778425, w778425, hc.v791119, hc.w979995, ← Int.cast_one, ← Int.cast_add, hc.v791119]
  rfl
theorem v208099.eq {c c' : w904492.v174840 M} (hc : F.v208099 c f) (hc' : F.v208099 c' f) : c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨w560912.ext (funext fun a => (hc' a).1.trans (hc a).1.symm), w560912.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem w826480 (f : I → ℤ) : Monotone (F.w779923 f) := by
  obtain ⟨c, hc⟩ := F.w823411 f
  simpa only [← funext hc.w888118] using c.w419972 Unit
theorem w946286 (f : I → ℤ) (Z : M.Sub Unit) : val (F.w779923 f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.w823411 f
  exact hc.w888118 Z ▸ c.w947992 Unit Z
theorem w335195 (f : I → ℤ) (Y Z : M.Sub Unit) : w919496.v560712 (F.w779923 f Y) (F.w779923 f Z) ≤ w919496.v560712 Y Z :=
  w919496.w446086 (F.w826480 f) (F.w946286 f) Y Z

theorem w822391 {c c' : w904492.v174840 M} (hc : F.v208099 c f) (hc' : F.v208099 c' g) (hB : ∀ k ∉ B, f k = g k) (X : w657597 M)
    {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) : w919496.v560712 (X.w467236 γ c) (X.w467236 γ c') ≤ 4 * val (F.E B) := by
  have sp : ∀ C, v149832 (F.E Bᶜ) (F.E B) (F.E C) := fun C => by simpa using F.w353939 Bᶜ C
  refine w657597.w822391 hγ X c c' (F.w483480 B).symm (fun a => ?_) fun a => ?_
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    exact ⟨sp _, sp _, sp _, sp _⟩
  · rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
    simp only [← w741550]
    constructor <;> exact congrArg F.E (Set.ext fun k => and_congr_left fun hk => by simp [hB k hk])
theorem w808376 (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    w919496.v560712 (F.w779923 f Z) (F.w779923 g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.w823411 f
  obtain ⟨c', hc'⟩ := F.w823411 g
  have one : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  simpa only [w657597.w450087 one, hc.w888118, hc'.w888118] using F.w822391 hc hc' hB (w657597.const Z) one

variable {F}
theorem w323018 {n : ℤ} {y : M.W} :
    y ∈ v602622 (F.v804236 f Z n) ↔ ∃ z ∈ v602622 Z, z ∈ v602622 (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · rintro ⟨hy, hy'⟩
    obtain ⟨z, ⟨hz, hz'⟩, v, w573381, e⟩ := w039789.1 hy
    refine ⟨z, hz, hz', ?_⟩
    have h₁ : F.p {k | f k ≤ n} y = y := F.w191126.1 hy'
    rw [← h₁, ← e, map_add, w400189 w573381 (B := {k | f k ≤ n}) (by tiles), add_zero]
    exact w686579 hz' fun k hk => ⟨le_of_eq, fun h => le_antisymm h hk⟩
  · rintro ⟨z, hz, hz', rfl⟩
    refine ⟨w039789.2 ⟨z, ⟨hz, hz'⟩, -F.p (Set.univ ∩ {k | f k = n}ᶜ) z, Submodule.neg_mem _
      (w202270 hz' fun k hk h => lt_of_le_of_ne hk (Ne.symm h.2)), ?_⟩, w202270 hz' fun k _ h => le_of_eq h⟩
    have := F.w437354 Set.univ {k | f k = n} z
    rw [Set.univ_inter, w501560] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem w357954 {n : ℤ} {z : M.W} (hz : z ∈ v602622 Z) (hz' : z ∈ v602622 (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ v602622 (F.w779923 f Z) := w319274 (le_iSup (F.v804236 f Z) n) (w323018.2 ⟨z, hz, hz', rfl⟩)
theorem w366166 {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.w779923 f Z = s.sup (F.v804236 f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.v804236 f Z) n)
  by_cases hn : n ∈ s
  · exact Finset.le_sup hn
  · refine w876561 fun y hy => ?_
    obtain ⟨z, -, hz, rfl⟩ := w323018.1 hy
    rw [w400189 hz (B := {k | f k = n}) fun k _ h => hn ((show f k = n from h) ▸ hs k)]
    exact Submodule.zero_mem _
theorem w074739 {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ v602622 Z, z ∈ v602622 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) : v602622 (F.w779923 f Z) ≤ T := by
  rw [w366166 (s := Finset.univ.image f) fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)]
  refine w089527 fun n _ y hy => ?_
  obtain ⟨z, hz, hz', rfl⟩ := w323018.1 hy
  exact H n z hz hz'
theorem w053260 {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ v602622 Z, z ∈ v602622 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ v602622 T) : F.w779923 f Z ≤ T :=
  w876561 fun _ hw => w074739 H hw
theorem w687101 {T : M.Sub Unit} (w512847 : F.w441683 h Z) (H : ∀ k₀, ∀ z ∈ v602622 Z,
    z ∈ v602622 (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ v602622 T) : F.w779923 f Z ≤ T := by
  refine w053260 fun n z hz hz' => ?_
  rw [← F.w834174 h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hk : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := hk
    rw [← w529629]
    exact H k₀ _ (w512847 _ z hz) (w202270 hz' fun k hk hk' => ⟨hk, hk'⟩)
  · rw [w400189 hz' (B := {k | f k = n} ∩ {k | h k = m}) fun k _ hk' => hk ⟨k, hk'⟩]
    exact Submodule.zero_mem _

theorem w306721 (F : w478601 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.w441683 f (F.w779923 (-f) Z) := by
  intro m w hw
  refine w074739 (T := (v602622 (F.w779923 (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => ?_) hw
  rw [Submodule.mem_comap]
  by_cases hn : n = -m
  · rw [w965311 (F.w786214 _ z) (B := {k | f k = m}) (by tiles)]
    exact w357954 hz hz'
  · rw [w400189 (F.w786214 _ z) (B := {k | f k = m}) (by tiles)]
    exact Submodule.zero_mem _
theorem w292670 (F : w478601 M I) (f : I → ℤ) (A : Set I) : F.w779923 f (F.E A) = F.E A :=
  w919496.w088851 (w053260 fun _ _ hz _ => w202270 hz fun _ hk _ => hk) (F.w946286 f _).ge
theorem w754616 (F : w478601 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.w779923 f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.w946286 f (Z ⊓ _)]
  congr 1
  refine le_antisymm (w876561 fun w hw => ?_)
    (le_inf (F.w826480 f inf_le_left) ((F.w826480 f inf_le_right).trans (F.w292670 f _).le))
  rw [← F.w191126.1 hw.2]
  refine w074739 (T := (v602622 (F.w779923 f (Z ⊓ _))).comap (F.p {k | n ≤ f k})) (fun l z hz hz' => ?_) hw.1
  rw [Submodule.mem_comap]
  by_cases hl : n ≤ l
  · rw [w965311 (F.w786214 _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact w357954 ⟨hz, w319274 (w689939 fun k hk => hl.trans hk) hz'⟩ hz'
  · rw [w400189 (F.w786214 _ z) (B := {k | n ≤ f k}) (by tiles)]
    exact Submodule.zero_mem _

theorem w834841 (w512847 : F.w441683 h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) : F.w779923 f Z = F.w779923 g Z := by
  refine w919496.w088851 (w687101 w512847 fun k₀ z hz hz' => ?_) (by rw [w946286, w946286])
  rw [w686579 hz' (B' := {k | g k = g k₀}) fun k hk => by
    simp only [Set.mem_ofPred_eq, le_antisymm_iff, H k k₀ hk.2, H k₀ k hk.2.symm]]
  exact w357954 hz (w319274 (w689939 fun k hk => (H k₀ k hk.2.symm).1 hk.1) hz')
theorem w619240 (hY : F.w441683 h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) : F.w779923 g (F.w779923 f Y) = F.w779923 g Y := by
  refine (w919496.w088851 (w687101 hY fun k₀ z hz hz' => ?_) (by rw [w946286, w946286, w946286])).symm
  have h₁ : F.p {k | f k = f k₀} z ∈ v602622 (F.w779923 f Y) :=
    w357954 hz (w319274 (w689939 fun k hk => H k₀ k hk.2.symm hk.1) hz')
  have h₂ := w357954 (f := g) (n := g k₀) h₁ (w202270 hz' fun k hk _ => hk.1)
  rwa [w529629, w686579 hz' (B := _ ∩ {k | f k = f k₀}) (B' := {k | g k = g k₀}) fun k hk =>
    and_iff_left_of_imp fun e => le_antisymm (H k k₀ hk.2 (le_of_eq e)) (H k₀ k hk.2.symm hk.1)] at h₂
theorem w547565 (hY : F.w441683 h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    w919496.v560712 (F.w779923 g (F.w779923 f Y)) (F.w779923 g Y) ≤ 4 * val (F.E B) := by
  classical
  let s : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have ne : ∀ k, (s k).Nonempty := fun k => ⟨k, by simp [s]⟩
  let f' : I → ℤ := fun k => (s k).sup' (ne k) f
  have ref : ∀ k l, h k = h l → g k ≤ g l → f' k ≤ f' l := fun k l e hg =>
    Finset.sup'_mono f (fun i hi => by simp only [s, Finset.mem_filter] at *; exact ⟨hi.1, hi.2.1.trans e,
      hi.2.2.trans hg⟩) (ne k)
  rw [← w619240 hY ref]
  refine (F.w335195 g _ _).trans (F.w808376 (fun k hk => le_antisymm ?_ ?_) Y)
  · exact Finset.le_sup' f (by simp [s])
  · exact Finset.sup'_le _ _ fun l hl => by simp only [s, Finset.mem_filter] at hl; exact H k hk l hl.2.1 hl.2.2
end w478601

def w476332 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem w198770 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : w476332 x s Z ≤ s.card * M.v296260 := by
  rw [w476332]
  simpa using Finset.sum_le_card_nsmul s _ M.v296260 fun n _ => w919496.w472769 (le_top (a := Z ⊓ x n))
theorem w977257 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    w476332 x s Y - w476332 x s Z ≤ s.card * w919496.v560712 Y Z := by
  rw [w476332, w476332, ← Finset.sum_sub_distrib]
  simpa using Finset.sum_le_card_nsmul s _ (w919496.v560712 Y Z) fun n _ =>
    ((le_abs_self _).trans (w919496.w318761 _ _)).trans (w919496.w899867 Y Z (x n))

namespace w478601
variable (F : w478601 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem w579862 (A : Set I) : F.w779923 g (Z ⊓ F.E A) ≤ F.w779923 g Z ⊓ F.E A :=
  le_inf (F.w826480 g inf_le_left) ((F.w826480 g inf_le_right).trans (F.w292670 g A).le)
theorem w453858 (A : ℤ → Set I) : w476332 (fun n => F.E (A n)) s Z ≤ w476332 (fun n => F.E (A n)) s (F.w779923 g Z) :=
  Finset.sum_le_sum fun n _ => (F.w946286 g _).ge.trans (w919496.w472769 (F.w579862 g Z (A n)))
theorem w001179 : w476332 (fun n => F.E {k | n ≤ f k}) s (F.w779923 f Z) = w476332 (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.w754616 f Z n
theorem w155109 (n : ℤ) : (F.w779923 g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.w779923 g (F.v804236 f Z n) := by
  set S := (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k} with hS
  set P := F.E {k | n < f k} with hP
  set Q := F.E {k | f k ≤ n} with hQ
  have hPQ : IsCompl P Q := by simpa only [Set.compl_ofPred, not_lt] using F.w483480 {k | n < f k}
  have hU : F.w779923 g (S ⊓ Q) ≤ Q := (F.w579862 g S _).trans inf_le_right
  have w572634 : P ≤ F.w779923 g S := (F.w292670 g _).ge.trans (F.w826480 g le_sup_right)
  have w359946 : ∀ U ≤ Q, val (U ⊔ P) = val U + val P := fun U hU => by
    have := w919496.w391512 U P
    rwa [(hPQ.disjoint.mono_right hU).symm.eq_bot, w694147.val_bot, add_zero] at this
  have e : F.w779923 g (S ⊓ Q) ⊔ P = F.w779923 g S := by
    refine w919496.w088851 (sup_le (F.w826480 g inf_le_left) w572634) (le_of_eq ?_)
    rw [w359946 _ hU, w946286, w946286, ← w359946 _ inf_le_right, sup_comm, inf_comm,
      ← sup_inf_assoc_of_le _ (show P ≤ S from le_sup_right), hPQ.sup_eq_top, top_inf_eq]
  calc _ ≤ (F.w779923 g (S ⊓ Q) ⊔ P) ⊓ Q := inf_le_inf_right _ (e ▸ sup_le (F.w826480 g le_sup_left) w572634)
    _ = F.w779923 g (S ⊓ Q) := by rw [sup_inf_assoc_of_le _ hU, hPQ.inf_eq_bot, sup_bot_eq]
theorem w890103 (hs : ∀ k, f k ∈ s) : w919496.v560712 (F.w779923 f (F.w779923 g Z)) (F.w779923 g (F.w779923 f Z)) ≤
    2 * (w476332 (fun n => F.E {k | n ≤ f k}) s (F.w779923 g Z) - w476332 (fun n => F.E {k | n ≤ f k}) s Z) := by
  have w573381 : val (F.w779923 f (F.w779923 g Z)) = val (F.w779923 g (F.w779923 f Z)) := by simp only [w946286]
  have h₁ := w919496.w557622 (F.w779923 f (F.w779923 g Z)) (F.w779923 g (F.w779923 f Z))
  rw [w919496.w189959, show w919496.rel (F.w779923 g (F.w779923 f Z)) _ = w919496.rel _ (F.w779923 g (F.w779923 f Z)) by linarith, ← two_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [w366166 (f := f) (Z := F.w779923 g Z) hs, w476332, w476332, ← Finset.sum_sub_distrib]
  refine (w919496.w573233 _ _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  refine (w919496.w895721 _ ((F.w155109 f g Z n).trans (F.w826480 g (le_iSup (F.v804236 f Z) n)))).trans ?_
  refine ((w919496.w800780 _ _ _).trans (w919496.w650781 _ _ _)).trans (le_of_eq ?_)
  rw [w919496.rel, inf_eq_right.2 (F.w579862 g Z _), w946286]
end w478601
end w357961.w080701.v687446
