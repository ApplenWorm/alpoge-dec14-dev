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
theorem w882850.symm (h : w882850 I x x') : w882850 I x' x := w348679 h
theorem w892331.w789513 (h : x.w892331 I) {ξ w005195 : ℝ} (hξ : 0 < ξ) (w474137 : 0 < w005195) :
    w882850 I (x.v563462 ξ) (x.v563462 w005195) :=
  ⟨h.v563462 hξ, h.v563462 w474137, fun _ _ => (w443841 h).2.2 _ _⟩
theorem w892331.w742381 (h : x.w892331 I) : w882850 I x v665726 :=
  ⟨h, w413883, fun s t => w168728 (I := I) t ▸ w546084 (w245513 x I s) _⟩
theorem w882850.lift' (h : w882850 I x x') {ϱ w457498 : ℝ} (w041845 : 0 ≤ ϱ) (w213400 : 0 ≤ w457498) :
    w882850 I (x.lift ϱ I) (x'.lift w457498 I) :=
  ⟨h.1.lift w041845, h.2.1.lift w213400, fun s t => by rw [w570245, w570245]; exact h.2.2 _ _⟩
theorem w892331.w628933 (h : x.w892331 I) {ϱ w457498 : ℝ} (w041845 : 0 ≤ ϱ) (w213400 : 0 ≤ w457498) :
    w882850 I (x.lift ϱ I) (x.lift w457498 I) ∧ w882850 I (x.lift ϱ I) (F (w253013 I)) ∧
      w882850 I x (w747705 ⊤ I) :=
  ⟨(w443841 h).lift' w041845 w213400,
    ⟨h.lift w041845, w861120 le_rfl, fun s t => w835970 (I := I) t ▸ w546084 (w245513 _ I s) _⟩,
    ⟨h, w566887 le_top, fun s t => w008293 (I := I) t ▸ w546084 (w245513 x I s) _⟩⟩
theorem w882850.lift (h : w882850 I x x') {ϱ : ℝ} (w041845 : 0 ≤ ϱ) :
    w882850 I (x.lift ϱ I) (x'.lift ϱ I) ∧ w368385 I (x.lift ϱ I) (x'.lift ϱ I) = w368385 I x x' := by
  refine ⟨h.lift' w041845 w041845, congrArg Real.sqrt (w889567.v221101 fun r hr => ?_)⟩
  rw [w957157 h.1 ϱ hr, w957157 h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem w940446 (x x' : w142571 N) {ξ w005195 : ℝ} (hξ : 0 < ξ) (w474137 : 0 < w005195) :
    w401833 I (x.v563462 ξ) (x'.v563462 w005195) = ξ * w005195 * w401833 I x x' := by
  simp only [w401833, w261709 _ hξ, w261709 _ w474137, mul_mul_mul_comm ξ _ w005195,
    intervalIntegral.integral_const_mul]
theorem w882850.v563462 (h : w882850 I x x') {ξ w005195 : ℝ} (hξ : 0 < ξ) (w474137 : 0 < w005195) :
    w882850 I (x.v563462 ξ) (x'.v563462 w005195) ∧ w401833 I (x.v563462 ξ) (x'.v563462 w005195) = ξ * w005195 * w401833 I x x' :=
  ⟨⟨h.1.v563462 hξ, h.2.1.v563462 w474137, fun _ _ => h.2.2 _ _⟩, w940446 x x' hξ w474137⟩
theorem w617725 {Y Y' : v973332 N} (h : Y.w662836 I) (le : Y ≤ Y') :
    w882850 I (F Y) (F Y') ∧ w401833 I (F Y) (F Y') = w536605 I Y' := by
  have h' : Y'.w662836 I := h.trans le
  refine ⟨⟨w861120 h, w861120 h', fun s t => ?_⟩, w761863 h le⟩
  rw [w402580 h, w402580 h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem w741643 (h : w882850 I x x') (h' : w882850 I' x x') : w401833 I x x' = w401833 I' x x' :=
  (w139030 (h.1.v003453 h'.1) (h.2.1.v003453 h'.2.1) Finset.inter_subset_left h).trans
    (w139030 (h.1.v003453 h'.1) (h.2.1.v003453 h'.2.1) Finset.inter_subset_right h').symm
theorem w367426 (I : Finset N) (x x' : w142571 N) : w401833 I x x' = w401833 I x' x := by
  simp only [w401833, mul_comm]
theorem w705745 (h : x.w892331 I) (h' : x'.w892331 I) :
    w368385 I x x' ^ 2 = w401833 I x x + w401833 I x' x' - 2 * w401833 I x x' := by
  have := (w507505 h).w451501 (w507505 h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [w368385, Real.sq_sqrt (intervalIntegral.integral_nonneg (w482438 _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem w908984 (h : x.w892331 I) (h' : x'.w892331 I) :
    w401833 I x x' ^ 2 ≤ w401833 I x x * w401833 I x' x' := (w507505 h).w229454 (w507505 h')
set_option linter.unusedVariables false in
theorem w958102 (h : x.w892331 I) (h' : x'.w892331 I) {ϱ : ℝ} (w041845 : 0 ≤ ϱ) :
    w401833 I (x.lift ϱ I) x' = ϱ * w401833 I (F (w253013 I)) x' + w401833 I x x' := by
  have top := ((w507505 (w861120 (I := I) le_rfl)).w277577 (w507505 h')).const_mul ϱ
  have pair := (w507505 h).w277577 (w507505 h')
  simp only [← w638248] at top pair
  rw [w401833, w401833, w401833, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine w889567.v221101 fun r hr => ?_
  rw [w957157 h ϱ hr, w863097 w835970 hr, one_mul, add_mul]
set_option linter.unusedVariables false in
theorem w074446 (h : x.w892331 I) : w401833 I (w747705 ⊤ I) x = -w401833 I (F (w253013 I)) x := by
  rw [w401833, w401833, ← intervalIntegral.integral_neg]
  refine w889567.v221101 fun r hr => ?_
  rw [w863097 w008293 hr, w863097 w835970 hr, neg_mul]

open Classical in
def norm (x : w142571 N) : ℝ := if h : x.v818032 then √(w401833 h.choose x x) else 0
theorem v466085 (x : w142571 N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem w892331.v118927 (h : x.w892331 I) : x.norm ^ 2 = w401833 I x x := by
  have plus : x.v818032 := ⟨I, h⟩
  rw [norm, dite_eq_left plus, w741643 (w443841 plus.choose_spec) (w443841 h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (w482438 _ _) fun _ _ => mul_self_nonneg _
theorem w895962 : (v665726 : w142571 N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((w413883 (I := ∅)).v118927.trans (w836055 _))
theorem v818032.v627964 (h : x.v818032) : x.norm = 0 ↔ x = v665726 := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => w866072 h (by rw [← h.v118927, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ w895962⟩
theorem v818032.w946668 (h : x.v818032) {ξ : ℝ} (hξ : 0 < ξ) : (x.v563462 ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (v466085 _) (mul_nonneg hξ.le (v466085 _)) two_ne_zero, (h.v563462 hξ).v118927,
    w940446 x x hξ hξ, mul_pow, h.v118927, sq]
theorem v818032.w381395 (h : x.v818032) {g : Equiv.Perm (v257026 N)} (hg : w663204 g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.w892331 (I ∪ J) := h.v426630 Finset.subset_union_left
  have w876644 : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (v466085 _) (v466085 _) two_ne_zero, on.v118927,
    (on.move w876644.w901088.1 w876644.w901088.2).v118927, w401833, w401833, w385019 w876644]
theorem v057921 (h : x.w892331 I) (h' : x'.w892331 I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).v118927, h.v118927, h'.v118927, w784743 h h' hd]
theorem w892331.w846101 (h : x.w892331 I) {ξ w005195 : ℝ} (hξ : 0 < ξ) (w474137 : 0 < w005195) :
    w368385 I (x.v563462 ξ) (x.v563462 w005195) = |ξ - w005195| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ w368385 I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (v466085 _))
    two_ne_zero, w705745 (h.v563462 hξ) (h.v563462 w474137), w940446 x x hξ hξ, w940446 x x w474137 w474137,
    w940446 x x hξ w474137, mul_pow, sq_abs, h.v118927]
  ring
theorem w892331.w262073 (h : x.w892331 I) : w368385 I x v665726 = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ w368385 I _ _ from Real.sqrt_nonneg _) (v466085 _) two_ne_zero,
    w705745 h w413883, w836055, w836055, h.v118927]
  ring

theorem w103648 {J : Type} (s : Finset J) (x : J → w142571 N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).w892331 (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (v078602 s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [v022271, w895962, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).w892331 (A k) := fun k hk => h k (sub hk)
    have w821279 : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [v801870, v057921 (h j (Finset.mem_insert_self j s)) (w534032 s x A on (hd.subset sub)) w821279,
      ih on (hd.subset sub), Finset.sum_insert hj]
end w142571

open w142571 in
theorem w895936.v678537 {m : ℕ} (c : w895936 m) {x : Fin m → w142571 v642603}
    (h : ∀ j, (x j).w892331 (c.I j)) :
    (c.pow x).norm = (w142571.w849374 (List.ofFn x)).norm := by
  have w560302 : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.w038914 ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => w560302 k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).w892331 (c.I' j k) := fun j k => (h j).move (c.w727026 j k) (c.w249021 j k)
  have block : ∀ j, (v078602 Finset.univ fun k => (x j).move (c.g j k).1).w892331 (Finset.univ.biUnion (c.I' j)) :=
    fun j => w534032 _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have w030100 : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have w542889 : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => w560302 k k' fun e => ne (congrArg Sigma.fst e)
  simp only [w895936.pow, w110504]
  rw [← pow_left_inj₀ (w142571.v466085 _) (w142571.v466085 _) two_ne_zero,
    w103648 _ _ _ (fun j _ => (block j).v563462 (w030100 j)) w542889,
    w103648 _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.w821279 ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [v818032.w946668 ⟨_, block j⟩ (w030100 j), mul_pow, w103648 _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => v818032.w381395 ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open w142571 in
theorem w816265.w065311 (W : w816265) {x : w142571 v642603} (h : x.v818032) : (W.v644959 x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.v003468 c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := w828516 c I
    rw [hg x h, v818032.w381395 ⟨I, h⟩ g.2]
  have w560302 : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (v642603.v602423 c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (v642603.w613597 e).1.symm
  rw [← pow_left_inj₀ (w142571.v466085 _) (w142571.v466085 _) two_ne_zero, w816265.v644959,
    w103648 _ _ _ (fun c hc => (h.v003468 c).v563462 (W.pos c hc)) w560302,
    Finset.sum_congr rfl fun c hc => by rw [v818032.w946668 ⟨_, h.v003468 c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end w357961
