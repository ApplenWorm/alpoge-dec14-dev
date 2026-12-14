module
public import P.M31661
public import P.M12358
public import P.M59638
public import P.M53282
public import P.M68071
public import P.M62551
public import P.M70893
public import P.M58202
public import P.M85227

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L}

theorem w092564 (hI : w595660 h) (p : v921748 L) {I₀ w121925 : Finset v642603} (hd : Disjoint I₀ w121925)
    {a : w142571 v642603} (ha : a.v818032) (hu : w964890 I₀ (h.W.F a)) {x : h.W.M.F} (hx : w964890 w121925 x)
    (hx0 : x.v463997 = 0) : (h.v485645 p).b (h.W.F a) ((h.v485645 p).v885041 x) ≤ 0 := by
  obtain ⟨I, haI⟩ := ha
  obtain ⟨g₀, T', hT', hg₀, hp₂⟩ := w883580.w404863 haI (I \ I₀) (I ∪ I₀ ∪ w121925) (fun n hn => by simp [hn])
  have w222789 : Disjoint T' I₀ := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have w480146 : Disjoint T' w121925 := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hT'
  have hF : h.W.F (a.move g₀.1) = h.W.F a := by
    have h1 : g₀ • h.W.F a = h.W.F a :=
      hu g₀ _ hg₀ (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, w222789.symm⟩)
    rw [w058570.v050755, w058570.w692932 _ _ ⟨I, haI⟩] at h1
    exact h1
  set p₂ := a.move g₀.1 with w150058
  set I₂ := (I \ (I \ I₀)) ∪ T' with w798848
  have hI₂ : Disjoint I₂ w121925 := by
    refine Finset.disjoint_union_left.mpr ⟨?_, w480146⟩
    refine Finset.disjoint_of_subset_left ?_ hd
    intro n hn
    simp only [Finset.mem_sdiff, not_and, not_not] at hn
    exact hn.2 hn.1
  have w271586 : p₂.v818032 := ⟨I₂, hp₂⟩
  have hvol : (h.v485645 p).w907786 ((h.v485645 p).v885041 x) = 0 := ((h.v485645 p).w453492 x x).2.1
  set β := (h.v485645 p).b (h.W.F a) ((h.v485645 p).v885041 x) with hβ
  have key : ∀ N : ℕ, 1 ≤ N → ∃ (q : w142571 v642603) (K : Finset v642603), q.w892331 K ∧ Disjoint K w121925 ∧
      w225675 (h.W.F q) ^ 2 = N * w225675 (h.W.F a) ^ 2 ∧ (N : ℝ) * β ≤ (h.v485645 p).b (h.W.F q) ((h.v485645 p).v885041 x) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact ⟨p₂, I₂, hp₂, hI₂, by rw [hF]; push_cast; ring, by rw [hF, hβ]; simp⟩
    | succ N hN ih =>
      obtain ⟨q, K, w469301, hK, hn, hb⟩ := ih
      obtain ⟨g, J', hJ', hg, hp₃⟩ := w883580.w404863 hp₂ I₂ (I₂ ∪ K ∪ w121925) (fun n hn => by simp [hn])
      have hp₃' : (p₂.move g.1).w892331 J' := hp₃.v426630 (by intro n hn; simp at hn ⊢; tauto)
      have w999167 : Disjoint J' w121925 := Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ'
      have w258504 : Disjoint K J' :=
        (Finset.disjoint_of_subset_right (by intro n hn; simp [hn]) hJ').symm
      have hgx : g • x = x :=
        hx g _ hg (Finset.disjoint_union_right.mpr ⟨hI₂.symm, w999167.symm⟩)
      have hu' : h.W.F (p₂.move g.1) = g • h.W.F a := by
        rw [← hF, w058570.v050755, w058570.w692932 _ _ w271586]
      have w681560 : q.v818032 := ⟨K, w469301⟩
      have w730174 : (p₂.move g.1).v818032 := ⟨J', hp₃'⟩
      have w190203 : (h.W.F q).v463997 = 0 := (h.W.w292090 w681560).1
      have w343311 : (h.W.F (p₂.move g.1)).v463997 = 0 := (h.W.w292090 w730174).1
      have w483761 : w225675 (h.W.F (p₂.move g.1)) = w225675 (h.W.F a) := by
        rw [(h.W.w292090 w730174).2, w142571.v818032.w381395 w271586 (show w663204 g.1 from g.2),
          ← (h.W.w292090 w271586).2, hF]
      refine ⟨q.add (p₂.move g.1), K ∪ J', w469301.add hp₃' w258504, Finset.disjoint_union_left.mpr ⟨hK, w999167⟩, ?_, ?_⟩
      · rw [h.W.add K J' q _ w469301 hp₃' w258504, w909958, h.W.w914592 w469301 hp₃' w258504, hn, w483761]
        push_cast
        ring
      · rw [h.W.add K J' q _ w469301 hp₃' w258504]
        have hiso : ∀ t : ℝ≥0, dist ((h.v485645 p).v885041 (t • h.W.F q)) ((h.v485645 p).v885041 (t • h.W.F (p₂.move g.1))) =
            t * dist (h.W.F q) (h.W.F (p₂.move g.1)) := by
          intro t
          by_cases ht : t = 0
          · subst ht
            rw [((h.v485645 p).w453492 (h.W.F q) (h.W.F q)).2.2.2.1,
              ((h.v485645 p).w453492 (h.W.F (p₂.move g.1)) (h.W.F q)).2.2.2.1]
            simp
          · have w217079 : (0 : ℝ) < t := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
            have hsq := h.W.scale t q ht w681560
            have w905690 := h.W.scale t (p₂.move g.1) ht w730174
            have hqs : (q.v563462 t).v818032 := ⟨K, w469301.v563462 w217079⟩
            have hus : ((p₂.move g.1).v563462 t).v818032 := ⟨J', hp₃'.v563462 w217079⟩
            rw [← hsq, ← w905690, hI p _ _ hqs hus, w738729 (h.W.w292090 hqs).1,
              w738729 (h.W.w292090 hus).1, hsq, w905690, w903466.v039638]
        have w046396 := w957328 (h.v485645 p) w190203 w343311 hiso hvol
        have hb' : (h.v485645 p).b (h.W.F (p₂.move g.1)) ((h.v485645 p).v885041 x) = β := by
          rw [hu', w058570.v050755]
          conv_lhs => rw [← hgx, w058570.v050755, w982185.w275783 h p g x,
            w982185.w115964 h p g (h.W.F a) ((h.v485645 p).v885041 x)]
        push_cast
        linarith
  by_contra hpos
  push_neg at hpos
  set c := w225675 (h.W.F a) * w225675 x with hc
  have hc0 : 0 ≤ c := mul_nonneg (w603083 _) (w603083 _)
  set N : ℕ := ⌈(c / β) ^ 2⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have w115282 : (c / β) ^ 2 < N := by
    rw [hN]; push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  obtain ⟨q, K, w469301, -, hn, hb⟩ := key N hN1
  have w190203 : (h.W.F q).v463997 = 0 := (h.W.w292090 ⟨K, w469301⟩).1
  have habs := (h.v485645 p).w459121 (h.W.F q) ((h.v485645 p).v885041 x)
  rw [(h.v485645 p).w128974, w738729 w190203, w738729 hx0] at habs
  have h1 : (N : ℝ) * β ≤ w225675 (h.W.F q) * w225675 x := hb.trans (le_abs_self _ |>.trans habs)
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN1
  have h2 : ((N : ℝ) * β) ^ 2 ≤ (w225675 (h.W.F q) * w225675 x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg w128625.le hpos.le) h1 2
  rw [mul_pow, mul_pow, hn] at h2
  have h3 : (N : ℝ) * β ^ 2 ≤ c ^ 2 := by
    have : (N : ℝ) * ((N : ℝ) * β ^ 2) ≤ (N : ℝ) * c ^ 2 :=
      calc (N : ℝ) * ((N : ℝ) * β ^ 2) = (N : ℝ) ^ 2 * β ^ 2 := by ring
        _ ≤ N * w225675 (h.W.F a) ^ 2 * w225675 x ^ 2 := h2
        _ = (N : ℝ) * c ^ 2 := by rw [hc]; ring
    exact le_of_mul_le_mul_left this w128625
  rw [div_pow, div_lt_iff₀ (pow_pos hpos 2)] at w115282
  linarith

theorem w612642 (hI : w595660 h) (p : v921748 L) {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ}
    (w512847 : Indep Z Z') {a : w142571 v642603} (ha : a.v818032) (hu : v050344 Z (h.W.F a)) {x : h.W.M.F} (hx : v050344 Z' x)
    (hx0 : x.v463997 = 0) : (h.v485645 p).b (h.W.F a) ((h.v485645 p).v885041 x) ≤ 0 := by
  classical
  obtain ⟨B, w182151, w942751⟩ := w512847.w503276
  have hon := w063112.w351608 w182151 B.g⁻¹
  have hoff := w063112.w968837 w942751 B.g⁻¹
  rw [w063112.w965917] at hon hoff
  have w578199 : DependsOn (w205776 B.g⁻¹ Z) (B.I : Set v642603) := by
    rw [w736670]
    simpa [w036615.w901580, w036615.v910903, w036615.v114596, v973332.w662836, v973332.w194015] using hon
  obtain ⟨J, w513829⟩ := hoff.1
  have w406270 : v187697 B.I ≤ Setoid.ker (w205776 B.g⁻¹ Z') := by
    simpa [w036615.w490609, w036615.w511153, w036615.v114596, v973332.w194015] using hoff.2
  have w071616 : DependsOn (w205776 B.g⁻¹ Z') ((J \ B.I : Finset v642603) : Set v642603) := by
    intro ω ω' hω
    let w354301 : w131897 := fun n => if n ∈ B.I then ω' n else ω n
    have h1 : w205776 B.g⁻¹ Z' w354301 = w205776 B.g⁻¹ Z' ω :=
      w406270 (show (fun n : {n // n ∉ B.I} => w354301 n.1) = fun n : {n // n ∉ B.I} => ω n.1 from
        funext fun n => by simp [w354301, n.2])
    have h2 : w205776 B.g⁻¹ Z' w354301 = w205776 B.g⁻¹ Z' ω' := w513829 (fun n hn => by
      by_cases hnI : n ∈ B.I
      · simp [w354301, hnI]
      · simp only [w354301, hnI, if_false]
        exact hω n (by simp [hn, hnI]))
    rw [← h1, h2]
  have hu₁ : w964890 B.I (B.g⁻¹ • h.W.F a) := (hu.smul B.g⁻¹).w658189 w578199
  have hx₁ : w964890 (J \ B.I) (B.g⁻¹ • x) := (hx.smul B.g⁻¹).w658189 w071616
  have hF : B.g⁻¹ • h.W.F a = h.W.F (a.move (B.g⁻¹).1) := by
    rw [w058570.v050755, w058570.w692932 _ _ ha]
  rw [hF] at hu₁
  have w507341 : (B.g⁻¹ • x).v463997 = 0 := by rw [(w099116 (W := h.W) B.g⁻¹ x).2, hx0]
  have hb := w092564 hI p Finset.disjoint_sdiff (ha.move (show w663204 (B.g⁻¹).1 from (B.g⁻¹).2))
    hu₁ hx₁ w507341
  rw [← hF, w058570.v050755, w058570.v050755, w982185.w275783 h p B.g⁻¹ x,
    w982185.w115964 h p B.g⁻¹ (h.W.F a) ((h.v485645 p).v885041 x)] at hb
  exact hb

end w883580.Field.v690086
