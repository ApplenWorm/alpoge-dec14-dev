module
public import P.M73749
import P.M33230
import P.M64137

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [w855532 N] [DecidableEq N]

namespace w142571
open w889567
variable {I I' : Finset N} {x x' y : w142571 N}

private lemma w662212 {r : ℝ} (hr : r ∈ Set.Ioc 0 (w536605 I (w253013 I))) : (F (w253013 I)).v538031 I r = 1 := by
  rw [w960763 le_rfl hr]; simp [hr.2]

private lemma w890324 {r : ℝ} (hr : r ∈ Set.Ioc 0 (w536605 I (w253013 I))) : (v665726 : w142571 N).v538031 I r = 0 := by
  rw [v665726, w960763 le_top hr, w844830]; simp [not_le.2 hr.1]

private lemma w700762 {r : ℝ} (hr : r ∈ Set.Ioc 0 (w536605 I (w253013 I))) : (w747705 ⊤ I).v538031 I r = -1 := by
  have e := w957157 (w566887 (I := I) le_top) 1 hr
  rw [w892483, w890324 hr] at e
  linarith

private lemma w392374 (I : Finset N) (x : w142571 N) : 0 ≤ w401833 I x x :=
  intervalIntegral.integral_nonneg (w482438 _ _) fun _ _ => mul_self_nonneg _

theorem w882850.symm (h : w882850 I x x') : w882850 I x' x := w348679 h

theorem w892331.w789513 (h : x.w892331 I) {ξ w005195 : ℝ} (hξ : 0 < ξ) (w474137 : 0 < w005195) :
    w882850 I (x.v563462 ξ) (x.v563462 w005195) :=
  ⟨h.v563462 hξ, h.v563462 w474137, fun s t =>
    (le_total (s / ξ) (t / w005195)).imp (fun e => w196757 h e) fun e => w196757 h e⟩

theorem w892331.w742381 (h : x.w892331 I) : w882850 I x v665726 :=
  ⟨h, w413883, fun s t => by rw [w168728]; exact w546084 (w245513 x I s) _⟩

theorem w882850.lift' (h : w882850 I x x') {ϱ w457498 : ℝ} (w041845 : 0 ≤ ϱ) (w213400 : 0 ≤ w457498) :
    w882850 I (x.lift ϱ I) (x'.lift w457498 I) :=
  ⟨h.1.lift w041845, h.2.1.lift w213400, fun s t => by rw [w570245, w570245]; exact h.2.2 _ _⟩

theorem w892331.w628933 (h : x.w892331 I) {ϱ w457498 : ℝ} (w041845 : 0 ≤ ϱ) (w213400 : 0 ≤ w457498) :
    w882850 I (x.lift ϱ I) (x.lift w457498 I) ∧ w882850 I (x.lift ϱ I) (F (w253013 I)) ∧
      w882850 I x (w747705 ⊤ I) :=
  ⟨w443841 h |>.lift' w041845 w213400,
    ⟨h.lift w041845, w861120 le_rfl, fun s t => by rw [w835970]; exact w546084 (w245513 _ I s) _⟩,
    ⟨h, w566887 le_top, fun s t => by rw [w008293]; exact w546084 (w245513 x I s) _⟩⟩

theorem w882850.lift (h : w882850 I x x') {ϱ : ℝ} (w041845 : 0 ≤ ϱ) :
    w882850 I (x.lift ϱ I) (x'.lift ϱ I) ∧ w368385 I (x.lift ϱ I) (x'.lift ϱ I) = w368385 I x x' := by
  refine ⟨h.lift' w041845 w041845, ?_⟩
  unfold w368385
  rw [v221101 fun r hr => by rw [w957157 h.1 ϱ hr, w957157 h.2.1 ϱ hr, add_sub_add_left_eq_sub]]

theorem w940446 (x x' : w142571 N) {ξ w005195 : ℝ} (hξ : 0 < ξ) (w474137 : 0 < w005195) :
    w401833 I (x.v563462 ξ) (x'.v563462 w005195) = ξ * w005195 * w401833 I x x' := by
  simp only [w401833, w261709 _ hξ, w261709 _ w474137, ← intervalIntegral.integral_const_mul]
  congr 1; ext r; ring

theorem w882850.v563462 (h : w882850 I x x') {ξ w005195 : ℝ} (hξ : 0 < ξ) (w474137 : 0 < w005195) :
    w882850 I (x.v563462 ξ) (x'.v563462 w005195) ∧ w401833 I (x.v563462 ξ) (x'.v563462 w005195) = ξ * w005195 * w401833 I x x' :=
  ⟨⟨h.1.v563462 hξ, h.2.1.v563462 w474137, fun s t => h.2.2 (s / ξ) (t / w005195)⟩, w940446 x x' hξ w474137⟩

theorem w617725 {Y Y' : v973332 N} (h : Y.w662836 I) (le : Y ≤ Y') :
    w882850 I (F Y) (F Y') ∧ w401833 I (F Y) (F Y') = w536605 I Y' := by
  have h' : Y'.w662836 I := le_trans h le
  refine ⟨⟨w861120 h, w861120 h', fun s t => ?_⟩, w761863 h le⟩
  rw [w402580 h, w402580 h']
  split_ifs <;> first
    | exact Or.inl le_rfl | exact Or.inl le | exact Or.inl h | exact Or.inl h' | exact Or.inl le_top
    | exact Or.inr h | exact Or.inr h' | exact Or.inr le_top

theorem w741643 (h : w882850 I x x') (h' : w882850 I' x x') : w401833 I x x' = w401833 I' x x' := by
  have hx := h.1.v003453 h'.1
  have hx' := h.2.1.v003453 h'.2.1
  rw [w139030 hx hx' Finset.inter_subset_left h, w139030 hx hx' Finset.inter_subset_right h']

theorem w367426 (I : Finset N) (x x' : w142571 N) : w401833 I x x' = w401833 I x' x := by
  simp only [w401833]; congr 1; ext r; ring

private lemma w136600 (I : Finset N) (x x' : w142571 N) :
    w401833 I x x' = ∫ r in (0 : ℝ)..w536605 I (w253013 I), w994507 (w740982 I x) r * w994507 (w740982 I x') r := by
  simp only [w401833, w638248]

theorem w705745 (h : x.w892331 I) (h' : x'.w892331 I) :
    w368385 I x x' ^ 2 = w401833 I x x + w401833 I x' x' - 2 * w401833 I x x' := by
  rw [w368385, Real.sq_sqrt (intervalIntegral.integral_nonneg (w482438 _ _) fun _ _ => sq_nonneg _)]
  simp only [w136600, w638248]
  have := (w507505 h).w451501 (w507505 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [this]

theorem w908984 (h : x.w892331 I) (h' : x'.w892331 I) :
    w401833 I x x' ^ 2 ≤ w401833 I x x * w401833 I x' x' := by
  simp only [w136600]; exact (w507505 h).w229454 (w507505 h')

set_option linter.unusedVariables false in
theorem w958102 (h : x.w892331 I) (h' : x'.w892331 I) {ϱ : ℝ} (w041845 : 0 ≤ ϱ) :
    w401833 I (x.lift ϱ I) x' = ϱ * w401833 I (F (w253013 I)) x' + w401833 I x x' := by
  have e : w401833 I (x.lift ϱ I) x' = ∫ r in (0 : ℝ)..w536605 I (w253013 I),
      (ϱ * ((F (w253013 I)).v538031 I r * x'.v538031 I r) + x.v538031 I r * x'.v538031 I r) := by
    unfold w401833
    exact v221101 fun r hr => by rw [w957157 h ϱ hr, w662212 hr]; ring
  have i₁ := (w507505 (w861120 (I := I) le_rfl)).w277577 (w507505 h')
  have i₂ := (w507505 h).w277577 (w507505 h')
  simp only [← w638248] at i₁ i₂
  rw [e, intervalIntegral.integral_add (i₁.const_mul ϱ) i₂, intervalIntegral.integral_const_mul]
  rfl

set_option linter.unusedVariables false in
theorem w074446 (h : x.w892331 I) : w401833 I (w747705 ⊤ I) x = -w401833 I (F (w253013 I)) x := by
  unfold w401833
  rw [← intervalIntegral.integral_neg]
  exact v221101 fun r hr => by rw [w700762 hr, w662212 hr]; ring

open Classical in
def norm (x : w142571 N) : ℝ := if h : x.v818032 then √(w401833 h.choose x x) else 0

theorem v466085 (x : w142571 N) : 0 ≤ x.norm := by
  unfold norm
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem w892331.v118927 (h : x.w892331 I) : x.norm ^ 2 = w401833 I x x := by
  have hp : x.v818032 := ⟨I, h⟩
  simp only [norm, hp, ↓reduceDIte]
  rw [Real.sq_sqrt (w392374 _ _)]
  exact w741643 (w443841 hp.choose_spec) (w443841 h)

private lemma w543640 {b : ℝ} (hb : 0 ≤ b) (e : x.norm ^ 2 = b ^ 2) : x.norm = b := by
  rw [← Real.sqrt_sq (v466085 x), e, Real.sqrt_sq hb]

theorem w895962 : (v665726 : w142571 N).norm = 0 :=
  w543640 le_rfl <| by rw [(w413883 (I := (∅ : Finset N))).v118927, w836055]; ring

theorem v818032.v627964 (h : x.v818032) : x.norm = 0 ↔ x = v665726 := by
  obtain ⟨I, hI⟩ := h
  refine ⟨fun h0 => w866072 hI ?_, fun e => e ▸ w895962⟩
  rw [← hI.v118927, h0]; ring

theorem v818032.w946668 (h : x.v818032) {ξ : ℝ} (hξ : 0 < ξ) : (x.v563462 ξ).norm = ξ * x.norm := by
  obtain ⟨I, hI⟩ := h
  refine w543640 (mul_nonneg hξ.le (v466085 _)) ?_
  rw [(hI.v563462 hξ).v118927, w940446 _ _ hξ hξ, mul_pow, hI.v118927]; ring

theorem v818032.w381395 (h : x.v818032) {g : Equiv.Perm (v257026 N)} (hg : w663204 g) : (x.move g).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, w513829⟩ := hg
  have hK := w513829.mono (Finset.subset_union_right (s₁ := I))
  have hx := hI.v426630 (Finset.subset_union_left (s₂ := J))
  refine w543640 (v466085 _) ?_
  rw [(hx.move hK.w901088.1 hK.w901088.2).v118927, hx.v118927]
  simp only [w401833, w385019 hK]

theorem v057921 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).v118927, w784743 h h' hd, h.v118927, h'.v118927]

theorem w892331.w846101 (h : x.w892331 I) {ξ w005195 : ℝ} (hξ : 0 < ξ) (w474137 : 0 < w005195) :
    w368385 I (x.v563462 ξ) (x.v563462 w005195) = |ξ - w005195| * x.norm := by
  have e : w368385 I (x.v563462 ξ) (x.v563462 w005195) = √((ξ - w005195) ^ 2 * w401833 I x x) := by
    simp only [w368385, w401833, w261709 _ hξ, w261709 _ w474137, ← intervalIntegral.integral_const_mul]
    congr 2; ext r; ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← h.v118927, Real.sqrt_sq (v466085 _)]

theorem w892331.w262073 (h : x.w892331 I) : w368385 I x v665726 = x.norm := by
  rw [← Real.sqrt_sq (v466085 x), h.v118927, w368385, w401833]
  congr 1
  exact v221101 fun r hr => by rw [w890324 hr]; ring

theorem w103648 {J : Type} (s : Finset J) (x : J → w142571 N) (A : J → Finset N)
    (h : ∀ j ∈ s, (x j).w892331 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (v078602 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [v022271, w895962]; simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, (x i).w892331 (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hds : (s : Set J).PairwiseDisjoint A := hd.subset (by simp)
    have hdj : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
      hd (by simp) (by simp [hi]) fun e => hj (e ▸ hi)
    rw [v801870, v057921 (h j (Finset.mem_insert_self _ _)) (w534032 s x A hs hds) hdj, ih hs hds,
      Finset.sum_insert hj]
end w142571

open w142571 in
theorem w895936.v678537 {m : ℕ} (c : w895936 m) {x : Fin m → w142571 v642603}
    (h : ∀ j, (x j).w892331 (c.I j)) :
    (c.pow x).norm = (w142571.w849374 (List.ofFn x)).norm := by
  classical
  have hm : ∀ j k, ((x j).move (c.g j k).1).w892331 (c.I' j k) := fun j k => (h j).move (c.w727026 j k) (c.w249021 j k)
  have hB : ∀ j, (v078602 Finset.univ fun k => (x j).move (c.g j k).1).w892331 (Finset.univ.biUnion (c.I' j)) := fun j =>
    w534032 _ _ _ (fun k _ => hm j k) fun k _ k' _ hk => c.w038914 fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  have hq : ∀ j, (0 : ℝ) < 1 / √(c.q j) := fun j => by have := c.pos j; positivity
  refine w543640 (v466085 _) ?_
  simp only [w895936.pow, w110504]
  rw [w103648 _ _ _ (fun j _ => (hB j).v563462 (hq j)) fun j _ j' _ hj =>
      (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ =>
        c.w038914 fun e => hj (Sigma.mk.inj_iff.1 e).1,
    w103648 _ _ c.I (fun j _ => h j) fun j _ j' _ hj => c.w821279 hj]
  refine Finset.sum_congr rfl fun j _ => ?_
  have w190203 : (c.q j : ℝ) ≠ 0 := by exact_mod_cast (c.pos j).ne'
  rw [v818032.w946668 ⟨_, hB j⟩ (hq j), mul_pow, w103648 _ _ _ (fun k _ => hm j k)
      fun k _ k' _ hk => c.w038914 fun e => hk (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
  simp only [v818032.w381395 ⟨_, h j⟩ (c.g _ _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

open w142571 in
theorem w816265.w065311 (W : w816265) {x : w142571 v642603} (h : x.v818032) : (W.v644959 x).norm = x.norm := by
  obtain ⟨I, hI⟩ := h
  have hcp : ∀ c, (x.v003468 c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := w828516 c I
    rw [hg x hI]; exact v818032.w381395 ⟨I, hI⟩ g.2
  refine w543640 (v466085 _) ?_
  rw [w816265.v644959, w103648 _ _ (fun c => I.image (v642603.v602423 c)) (fun c hc => (hI.v003468 c).v563462 (W.pos c hc))
    fun c _ c' _ hcc => Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact hcc (v642603.w613597 e).1.symm]
  calc ∑ c ∈ W.s, ((x.v003468 c).v563462 (W.w c)).norm ^ 2 = ∑ c ∈ W.s, W.w c ^ 2 * x.norm ^ 2 :=
        Finset.sum_congr rfl fun c hc => by rw [v818032.w946668 ⟨_, hI.v003468 c⟩ (W.pos c hc), mul_pow, hcp]
    _ = x.norm ^ 2 := by rw [← Finset.sum_mul, W.sq, one_mul]
end w357961
