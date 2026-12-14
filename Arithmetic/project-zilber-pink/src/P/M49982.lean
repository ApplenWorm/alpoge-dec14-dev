module
public import P.M16644
public import P.M51880
public import P.M25131
public import P.M76118
public import P.M38009
public import P.M31210
public import P.M05376
public import P.M74073
public import P.M01681
public import P.M40893
public import P.M12605
public import P.M28661
public import P.M71103
public import P.M47387
public import P.M88122
public import P.M69934

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace w303574
open w357961

theorem w290311 {R : Type} [CommRing R] {M : v747052 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : v747052.v968609 U ι S) : v747052.v968609 V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem w066692 {R : Type} [CommRing R] {M N : v747052 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : v747052.v968609 U ι S) : v747052.v968609 V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.w169061]; exact .map t ha
  | comap t _ hb => rw [φ.w884161]; exact .comap t hb

theorem w292467 (I : Finset v642603) : ∀ (k : ℕ) (I₀ : Finset v642603),
    ∃ (g : Fin k → w354531 v642603) (J : Fin k → Finset v642603),
      (∀ j, ∃ I', I ⊆ I' ∧ (w253013 I').move (g j).1 = w253013 (J j) ∧ (v187697 I').move (g j).1 = v187697 (J j)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ ∀ j, Disjoint (J j) I₀
  | 0, _ => ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | k + 1, I₀ => by
    obtain ⟨g, J, hm, hd, h0⟩ := w292467 I k I₀
    obtain ⟨I', g', hdisj, -, hf, ho⟩ :=
      w357961.w946979.w596407 (I ∪ I₀ ∪ Finset.univ.biUnion J)
    have w513829 : ∀ j, Disjoint (J j) I' := fun j =>
      Finset.disjoint_of_subset_left
        ((Finset.subset_biUnion_of_mem J (Finset.mem_univ j)).trans Finset.subset_union_right) hdisj
    refine ⟨Fin.snoc (α := fun _ => w354531 v642603) g g', Fin.snoc (α := fun _ => Finset v642603) J I', ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact ⟨_, Finset.subset_union_left.trans Finset.subset_union_left, by simpa using hf,
          by simpa using ho⟩
      · simpa using hm j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast j => simpa using (w513829 j).symm
      | cast i =>
        induction j using Fin.lastCases with
        | last => simpa using w513829 i
        | cast j =>
          simpa using hd i j (fun e => hij (by rw [e]))
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using (Finset.disjoint_of_subset_left
          (Finset.subset_union_right.trans Finset.subset_union_left) hdisj).symm
      · simpa using h0 j

theorem w983985 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] (f : X → ℝ) (h0 : f 0 = 0)
    (w081924 : ∀ x y, f (x ⊞₂ y) = f x + f y) {σ : Type} (s : Finset σ) (u : σ → X) :
    f (w381257 s u) = ∑ i ∈ s, f (u i) := by
  unfold w381257
  rw [← Finset.sum_map_toList s (fun i => f (u i))]
  generalize s.toList = l
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, w081924, ih]

theorem w616387 {L' : Type} [w694147 L'] {D : Set L'} (hD : w481926 D) {S : L'} (hS : S ∈ D) (t : ℝ) :
    (w560912.v777704 S).step t ∈ D := by
  rw [w560912.w340612]
  split_ifs
  exacts [hD.top, hS, hD.bot]

theorem w204412 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)
    {D : Set (h.W.M.Sub Unit)} (hD : w481926 D) {k : ℕ} (u : Fin k → h.W.M.F)
    (hu : ∀ j t, (u j).step t ∈ D) (t : ℝ) : (w381257 Finset.univ u).step t ∈ D := by
  have hc : w848504 {y : h.W.M.F | ∀ t, y.step t ∈ D} :=
    ⟨fun t => hD.w767154 t, fun c y hy => hD.w927538 c hy, fun x hx y hy => hD.w823686 hx hy⟩
  exact (hc.w381257 (fun j _ => hu j)) t

end w303574

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w553509 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.w569171 k A) :
    ∃ w809109 : ℝ, ∀ I₀ : Finset v642603, ∃ (T : Fin k → h.W.M.Sub Unit) (J : Fin k → Finset v642603),
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ (∀ j, Disjoint (J j) I₀) ∧
      ∀ j, v747052.v968609 (w127576 w142571.v818032 h.W.F (J j)) Unit (T j) ∧
        w919496.v560712 (T j) (A j) ≤ 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) ∧ -h.w445346 (T j) ≤ w809109 := by
  have hε : (0 : ℝ) < 1 / (10 * (Fintype.card h.D : ℝ) ^ 2) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    positivity
  choose w744651 w000721 w775091 using fun j => h.dense Unit (A j) _ hε
  choose I hI using fun j => w885144 (W := h.W) (w000721 j)
  refine ⟨∑ j, |h.w445346 (w744651 j)|, fun I₀ => ?_⟩
  obtain ⟨g, J, hm, hdisj, h0⟩ := w303574.w292467 (Finset.univ.biUnion I) k I₀
  refine ⟨fun j => (h.W.act.hom (g j)).app Unit (w744651 j), J, hdisj, h0, fun j => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨I', w005810, hf, ho⟩ := hm j
    refine w303574.w066692 _ (fun S hS => w119323 hf ho hS) ?_
    exact w303574.w290311
      (w345894 ((Finset.subset_biUnion_of_mem I (Finset.mem_univ j)).trans w005810)) (hI j)
  · have hfix := hA.fixed j (g j)
    calc w919496.v560712 ((h.W.act.hom (g j)).app Unit (w744651 j)) (A j)
        = w919496.v560712 ((h.W.act.hom (g j)).app Unit (w744651 j)) ((h.W.act.hom (g j)).app Unit (A j)) := by
          rw [hfix]
      _ ≤ w919496.v560712 (w744651 j) (A j) :=
          w919496.w446086 (OrderHomClass.mono _)
            (fun a => by rw [w322504.w230914, w322504.w230914]; exact h.W.w610832 _ _ _) _ _
      _ = w919496.v560712 (A j) (w744651 j) := w919496.w640794 _ _
      _ ≤ _ := (w775091 j).le
  · have w795580 : h.w445346 ((h.W.act.hom (g j)).app Unit (w744651 j)) = h.w445346 (w744651 j) := by
      simp only [Ext.w445346]
      rw [h.w921794, h.deg.act _ _ (h.w918207 _ (w000721 j))]
    rw [w795580]
    exact (neg_le_abs _).trans
      (Finset.single_le_sum (f := fun i => |h.w445346 (w744651 i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))

theorem w024039 : ∃ c : ℝ, ∀ (x : h.W.M.F) (I₀ : Finset v642603), x.v463997 = 0 →
    ∃ (φ : h.W.M.F) (J : Finset v642603), h.w152852 φ ∧ φ.v463997 = 0 ∧ w964890 J φ ∧ Disjoint J I₀ ∧
      w032032 φ (8 * (Fintype.card h.D : ℝ) ^ 2 * w225675 (w962033 x)) ∧ w521195 (x ⊞₂ φ) ∧
      h.v319926 φ ≤ c * w225675 (w962033 x) := by
  classical
  have w110546 : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have : 0 < Fintype.card h.D := Fintype.card_pos_iff.mpr h.b.index_nonempty
    exact_mod_cast this
  generalize hd : (Fintype.card h.D : ℝ) = d at w110546 ⊢
  have w579870 : (0 : ℝ) < d := by linarith
  obtain ⟨k, hk, A, hA⟩ := h.w038612
  have w453312 : (k : ℝ) ≤ d := by rw [← hd]; exact_mod_cast hk
  obtain ⟨w809109, hT⟩ := h.w553509 hA
  obtain ⟨T, J, -, -, w022437⟩ := hT ∅
  rw [hd] at w022437
  set w577698 := Finset.univ.biUnion J with w338346
  have w015207 : w127576 w142571.v818032 h.W.F w577698 ⊆ h.W.v160903 := by
    rintro U ⟨y, a, hy, -, rfl⟩
    exact ⟨y, a, hy, rfl⟩
  have w697923 : ∀ j, v747052.v968609 (w127576 w142571.v818032 h.W.F w577698) Unit (T j) := fun j =>
    w303574.w290311 (w345894 (Finset.subset_biUnion_of_mem J (Finset.mem_univ j))) (w022437 j).1
  have w600426 : ∀ j, h.W.v968609 (T j) := fun j => w303574.w290311 w015207 (w697923 j)
  obtain ⟨F, w168374, hF⟩ := w138169.v483019 h T w600426
  set c' : ℝ := ∑ U ∈ F, |h.w445346 U| with hc'
  have w911698 : 0 ≤ c' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w591794 : ∀ U ∈ F, -h.w445346 U ≤ c' := fun U hU =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun U => |h.w445346 U|) (fun _ _ => abs_nonneg _) hU)
  refine ⟨16 * d ^ 2 * c', fun x I₀ hx => ?_⟩
  set θ := w225675 (w962033 x) with hθ
  have w965683 : 0 ≤ θ := dist_nonneg
  have hlg : ∀ i, 1 / d ≤ val (A i) := fun i => by
    rw [w322504.w230914, ← hd]; exact h.w185643 _ (hA.fixed i) (hA.ne_bot i)
  have w337848 : ∀ i, 0 < val (A i) := fun i => lt_of_lt_of_le (by positivity) (hlg i)
  have w066682 : ∀ i, 1 ≤ val (A i) * d := fun i => (div_le_iff₀ w579870).1 (hlg i)
  have w978027 : ∀ i, |w530770 x (w560912.v777704 (A i))| ≤ θ := fun i => (h.w284214 hA x x).2.2 i
  have hb : ∀ i, |w530770 x (w560912.v777704 (A i)) / val (A i)| ≤ d * θ := by
    intro i
    rw [abs_div, abs_of_pos (w337848 i), div_le_iff₀ (w337848 i)]
    calc |w530770 x (w560912.v777704 (A i))| ≤ θ * 1 := by rw [mul_one]; exact w978027 i
      _ ≤ θ * (val (A i) * d) := mul_le_mul_of_nonneg_left  (w066682 i) w965683
      _ = d * θ * val (A i) := by ring
  have w908846 : ∀ i j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
      w919496.v560712 (T j) (A j) / val (A i) := by
    intro i j
    have hl := w337848 i
    rw [Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have hmono : val (T i ⊓ A i) ≤ val (A i) := w919496.strict.monotone inf_le_right
      have hrel : val (A i) - val (T i ⊓ A i) ≤ w919496.v560712 (T i) (A i) := by
        have : val (A i) ≤ val (T i ⊔ A i) := w919496.strict.monotone le_sup_right
        unfold w919496.v560712; linarith
      rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, div_le_one hl]; exact hmono),
        one_sub_div hl.ne']
      exact div_le_div_of_nonneg_right hrel hl.le
    · rw [sub_zero, abs_of_nonneg (div_nonneg (w694147.w919790 _) hl.le)]
      apply div_le_div_of_nonneg_right _ hl.le
      have hbot : T j ⊓ A i ⊓ A j = ⊥ := by rw [inf_assoc, hA.w821279 i j hij, inf_bot_eq]
      have w245098 := w919496.w391512 (T j ⊓ A i) (A j)
      rw [hbot, w694147.val_bot] at w245098
      have h1 : val (T j ⊓ A i ⊔ A j) ≤ val (T j ⊔ A j) :=
        w919496.strict.monotone (sup_le_sup_right inf_le_left _)
      have h2 : val (T j ⊓ A j) ≤ val (A j) := w919496.strict.monotone inf_le_right
      unfold w919496.v560712; linarith
  have w096985 : ∀ i, ∑ j, |(fun i j => val (T j ⊓ A i) / val (A i) : Matrix (Fin k) (Fin k) ℝ) i j -
      (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10 := by
    intro i
    have w220495 : ∀ j, |val (T j ⊓ A i) / val (A i) - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤
        d * (1 / (10 * d ^ 2)) := by
      intro j
      refine (w908846 i j).trans ?_
      rw [div_le_iff₀ (w337848 i)]
      calc w919496.v560712 (T j) (A j) ≤ 1 / (10 * d ^ 2) * 1 := by rw [mul_one]; exact (w022437 j).2.1
        _ ≤ 1 / (10 * d ^ 2) * (val (A i) * d) := mul_le_mul_of_nonneg_left (w066682 i) (by positivity)
        _ = d * (1 / (10 * d ^ 2)) * val (A i) := by ring
    calc _ ≤ ∑ _j : Fin k, d * (1 / (10 * d ^ 2)) := Finset.sum_le_sum fun j _ => w220495 j
      _ = k * (d * (1 / (10 * d ^ 2))) := by simp
      _ ≤ d * (d * (1 / (10 * d ^ 2))) := mul_le_mul_of_nonneg_right w453312 (by positivity)
      _ = 1 / 10 := by
          have := w579870.ne'
          first | (field_simp; done) | (field_simp; ring)
  obtain ⟨c, w291209, hc⟩ := w644886.w079990 _ w096985
    (fun i => w530770 x (w560912.v777704 (A i)) / val (A i)) (mul_nonneg w579870.le w965683) hb
  set cc : Fin k → ℝ≥0 := fun j => ⟨c j, (hc j).1⟩ with hcc
  have w081578 : ∀ j, (cc j : ℝ) = c j := fun j => rfl
  set w101846 : h.W.M.F := w381257 Finset.univ fun j => cc j • w560912.v777704 (T j) with w290478
  have w772130 : ∀ z : h.W.M.F, w530770 (0 : h.W.M.F) z = 0 := fun z => by
    simp [w903466.w530770, w903466.w225675, dist_comm]
  have w099521 : ∀ i, w530770 w101846 (w560912.v777704 (A i)) = -w530770 x (w560912.v777704 (A i)) + 2 * (d * θ) * val (A i) := by
    intro i
    rw [w290478, w303574.w983985 (fun y => w530770 y (w560912.v777704 (A i))) (w772130 _)
      (fun y z => (h.w284214 hA y z).2.1 i)]
    have hi := w291209 i
    beta_reduce at hi
    simp only [w126598, w560912.w229852, w081578]
    have hl := (w337848 i).ne'
    have : ∑ j, c j * val (T j ⊓ A i) =
        val (A i) * ∑ j, val (T j ⊓ A i) / val (A i) * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp
    rw [this, hi]
    first | (field_simp; done) | (field_simp; ring)
  have w959942 : ∑ i, val (A i) = 1 := by
    have := hA.sum ⊤
    simp only [top_inf_eq] at this
    have hm1 : w322504.w553964 (⊤ : h.W.M.Sub Unit) = 1 := h.W.mass
    simp only [w322504.w230914]
    rw [this, hm1]
  have hμ : w101846.v463997 = 2 * (d * θ) := by
    rw [← w468510.w237230 h hA w101846]
    simp only [w099521, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, w959942,
      w468510.w237230 h hA x, hx]
    ring
  have w687996 : ∑ j, (cc j : ℝ) ≤ 4 * d ^ 2 * θ := by
    calc ∑ j, (cc j : ℝ) ≤ ∑ _j : Fin k, 4 * (d * θ) := Finset.sum_le_sum fun j _ => (hc j).2
      _ = k * (4 * (d * θ)) := by simp
      _ ≤ d * (4 * (d * θ)) := mul_le_mul_of_nonneg_right w453312 (by positivity)
      _ = 4 * d ^ 2 * θ := by ring
  obtain ⟨hr0, hr1⟩ := w733938.w468551 h T cc
  have w481319 : h.w152852 w101846 := by
    unfold Ext.w152852
    exact ⟨F.finite_toSet.subset (by rintro _ ⟨a, rfl⟩; exact hF cc a), fun a => w168374 _ (hF cc a)⟩
  have w829029 : w101846.w219048 = ((1 : ℝ≥0) • w101846).v933416 (-w101846.v463997) := by rw [one_smul]; rfl
  have w494229 : h.w152852 w101846.w219048 := by rw [w829029]; exact h.w178366 1 _ w481319
  have w749115 : w357961.v296260 (h.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact h.W.mass
  have w995971 : ∀ t, w101846.w219048.step t = w101846.step (t + 2 * (d * θ)) := fun t => by
    rw [w829029, one_smul, w560912.w328518, hμ, sub_neg_eq_add]
  have hD := w808506 (W := h.W) (w127576 w142571.v818032 h.W.F w577698)
  have w167976 : w964890 w577698 w101846.w219048 := by
    apply w494930
    intro t
    rw [w995971]
    rw [w290478]
    exact w303574.w204412 h hD _ (fun j t => hD.w927538 (cc j)
      (w303574.w616387 hD
        (w322504.w274566 (M := h.W.M) (𝒰 := w127576 w142571.v818032 h.W.F w577698) (w697923 j))) t) _
  obtain ⟨g, I', w752982, w986404⟩ := w070184 w577698 I₀
  refine ⟨g • w101846.w219048, I', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w058570.v050755]; exact h.w931878 g w494229
  · rw [w058570.v050755, w058570.w882102]; exact w560912.w432460 w749115 w101846
  · have := w964890.w800454 (I := ∅) (by simpa using w167976) w986404 (Finset.disjoint_empty_left _)
    simpa using this
  · exact Finset.disjoint_of_subset_right Finset.subset_union_right w752982
  · unfold w032032
    refine ⟨?_, fun a ha => ?_⟩
    · have h4 : (0 : ℝ) ≤ 4 * d - 1 := by linarith
      have hle : -(8 * d ^ 2 * θ) + 2 * (d * θ) ≤ 0 := by
        nlinarith [mul_nonneg w579870.le w965683, mul_nonneg (mul_nonneg w579870.le w965683) h4]
      rw [w760627, w995971, hr0 _ hle, map_top]
    · have hlt : ∑ j, (cc j : ℝ) < a + 2 * (d * θ) := by
        nlinarith [w687996, ha, mul_nonneg (sq_nonneg d) w965683, mul_nonneg w579870.le w965683]
      rw [w760627, w995971, hr1 _ hlt, map_bot]
  · refine (h.w284214 hA (x ⊞₂ g • w101846.w219048) x).1.2 fun i => ?_
    have hfix : g • w560912.v777704 (A i) = w560912.v777704 (A i) := by
      refine w560912.ext (funext fun t => ?_)
      rw [w760627, w560912.w340612]
      split_ifs
      · exact map_top ((h.W.act.hom g).app Unit)
      · exact hA.fixed i g
      · exact map_bot ((h.W.act.hom g).app Unit)
    have w575453 : w530770 (g • w101846.w219048) (w560912.v777704 (A i)) = w530770 w101846.w219048 (w560912.v777704 (A i)) := by
      conv_lhs => rw [← hfix]
      rw [w058570.v050755, w058570.v050755, w058570.w808764]
    rw [(h.w284214 hA x (g • w101846.w219048)).2.1 i, w575453, w560912.w219048, w560912.w129695, w560912.w489059, w099521, hμ]
    ring
  · rw [w058570.v050755, h.w828727 g w494229, w829029, h.w315560, NNReal.coe_one, one_mul]
    have w221876 : 0 ≤ ∑ j, (cc j : ℝ) := Finset.sum_nonneg fun j _ => (cc j).2
    have hR : w032032 w101846 (∑ j, (cc j : ℝ)) := by
      unfold w032032
      exact ⟨hr0 _ (neg_nonpos.2 w221876), fun a ha => hr1 a ha⟩
    refine (w937586.w695353 h w101846 w481319 w221876 w911698 hR fun a => w591794 _ (hF cc a)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right w687996 w911698, mul_nonneg (mul_nonneg (sq_nonneg d) w965683) w911698]

end Ext

end w883580.Field
