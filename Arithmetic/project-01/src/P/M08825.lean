import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem w004136 {L : Type} [Field L] {P : w478944} {U : ℝ} [NumberField L] (A : v886155 L P U) (c : L) :
    ∃ T : Finset L, T.card ≤ P.E ∧ ∀ x, A.B₁.eval x ≠ 0 → A.B₀.eval x / A.B₁.eval x = c → x ∈ T := by
  refine ⟨(A.B₀ - C c * A.B₁).roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_sub_le _ _).trans (max_le A.w157829 ((natDegree_C_mul_le _ _).trans A.w273849)))), fun x hx h => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (A.w113656 c), IsRoot, eval_sub, eval_mul, eval_C, ← h, div_mul_cancel₀ _ hx, sub_self]

private theorem v578396 {a b m M G U E E' h h' : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b) (hM : 2 ≤ M) (hU : 0 ≤ U)
    (hG : 2 * m + 1 ≤ G) (h₁ : |E - h| ≤ U) (h₂ : |E' - h'| ≤ U) (h₃ : b * (M - 1) * h' ≤ a * M * h + G * U) :
    E' ≤ a / b * (M / (M - 1)) * E + 2 * G * U := by
  have w064955 : 1 ≤ M - 1 := by linarith
  have d1 : 1 ≤ b * (M - 1) := by nlinarith
  have w400965 : 0 ≤ G * U := mul_nonneg (by linarith) hU
  have r : a / b * (M / (M - 1)) = a * M / (b * (M - 1)) := by field_simp
  have w575353 : 0 ≤ a * M / (b * (M - 1)) := by positivity
  have r2 : a * M / (b * (M - 1)) ≤ 2 * m := by
    rw [div_le_iff₀ (by linarith)]
    have : M ≤ 2 * (b * (M - 1)) := by nlinarith
    nlinarith
  have k : h' ≤ a * M / (b * (M - 1)) * h + G * U := by
    have : h' ≤ (a * M * h + G * U) / (b * (M - 1)) := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [add_div, ← div_mul_eq_mul_div] at this
    linarith [div_le_self w400965 d1]
  rw [r]
  have e₁ := (abs_le.1 h₁).1
  have e₂ := (abs_le.1 h₂).2
  nlinarith [mul_le_mul_of_nonneg_left (show h ≤ E + U by linarith) w575353, mul_le_mul_of_nonneg_right r2 hU,
    mul_le_mul_of_nonneg_right hG hU]

theorem v357555 : w050044 → w684856 → w171972 → w998768 → w930921 → w570065 → w926895 := by
  intro w605979 w552165 c2 w383179 w550517 w548892 K L _ _ _ _ S w385834 w131897 ⟨w112154, w046396, w573381⟩ ⟨c, _, hN⟩
  have w169351 := fun G : L[X][X] => w605979 L S.P.m S.P.m 0 0 G 0
  have w481299 : ∀ (G : L[X][X]) (z : L × L), ev (swap G) z.swap = ev G z := fun G => (w169351 G).2.2.2.2.2.2.1
  have c' := (w169351 w131897).2.2.2.2.2.2.2.2.2.1 _ c
  have hm := S.P.w078760
  have hM : 2 ≤ S.P.M := by have := S.P.hM; omega
  have hU : (0 : ℝ) ≤ S.U := le_trans (Nat.cast_nonneg _) S.hU
  have hs₀ : (1 : ℝ) ≤ S.P.s₀ := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => by have := S.P.hm; simp [h] at this
  obtain ⟨F, hF, cover, hfac⟩ := (w548892 L S.P.m w385834 w112154 w046396).1
  have hN' : 2 * S.P.m * (S.P.E * (3 * S.P.m ^ 3 * S.P.M)) ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have e₁ : 2 * S.P.m * (S.P.E * (3 * S.P.m ^ 3 * S.P.M)) = 6 * (S.P.m ^ 4 * S.P.M * S.P.E) := by ring
    have e₂ : 16 * S.P.m ^ 4 * S.P.M * S.P.E = 16 * (S.P.m ^ 4 * S.P.M * S.P.E) := by ring
    omega
  obtain ⟨O, hO, w619423⟩ : ∃ O ∈ F, S.P.E * (3 * S.P.m ^ 3 * S.P.M) <
      ((S.on w131897).filter fun x => ev O (S.v201174 (S.t x)) = 0).card := by
    by_contra hn
    push Not at hn
    have a := card_biUnion_le_card_mul F _ _ hn
    have b : S.on w131897 ⊆ F.biUnion fun O => (S.on w131897).filter fun x => ev O (S.v201174 (S.t x)) = 0 := fun x hx => by
      obtain ⟨O, hO, h⟩ := cover _ (w573381 x (mem_filter.1 hx).1).2
      exact mem_biUnion.2 ⟨O, hO, mem_filter.2 ⟨hx, h⟩⟩
    have := (card_le_card b).trans (a.trans (Nat.mul_le_mul_right _ hF))
    omega
  set X₁ := (S.on w131897).filter fun x => ev O (S.v201174 (S.t x)) = 0 with hX₁
  have w125775 : ∀ x ∈ X₁, x ∈ S.X := fun x hx => (mem_filter.1 (mem_filter.1 hx).1).1
  choose fb hfb w069623 using w004136 S.A
  have inj : Function.Injective S.v201174 := fun a b h => S.s.injective (congrArg Prod.fst h)
  set Z := (X₁.image S.t).image S.v201174 with w512847
  have hZc : 3 * S.P.m ^ 3 * S.P.M < Z.card := by
    rw [w512847, card_image_of_injective _ inj]
    have := card_le_mul_card_image (f := S.t) X₁ S.P.E fun b _ => by
      rw [← card_image_of_injective _ S.s.injective]
      refine le_trans (card_le_card fun z hz => ?_) (hfb (S.s b))
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have f := S.w117456 x (w125775 x (mem_filter.1 hx).1)
      exact w069623 _ _ f.1 (by rw [← f.2.1, (mem_filter.1 hx).2])
    exact Nat.lt_of_mul_lt_mul_left (w619423.trans_le this)
  have ht : ∀ (A : v886155 L S.P S.U) (s : K →+* L), A.w077896 s S.X S.t → ∀ x ∈ S.X, logHeight₁ (s (S.t x)) ≤ 2 * S.U := by
    intro A s f x hx
    obtain ⟨f₁, f₂, f₃⟩ := f x hx
    have a := (abs_le.1 (A.close (s (S.t x)))).1
    have b : A.hh (s (S.t x)) = S.P.E * A.hh (s x) := by rw [f₂, A.mul _ f₁]
    nlinarith [A.nonneg (s (S.t x))]
  have w435328 : ∀ z ∈ Z, ∃ x ∈ X₁, z = S.v201174 (S.t x) := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact ⟨x, hx, rfl⟩
  have w068361 : ∀ z ∈ Z, ev O z = 0 ∧ logHeight₁ z.1 ≤ 2 * S.U ∧ logHeight₁ z.2 ≤ 2 * S.U := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := w435328 z hz
    exact ⟨(mem_filter.1 hx).2, ht _ _ S.w117456 x (w125775 x hx), ht _ _ S.fits' x (w125775 x hx)⟩
  have w894543 : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have w491136 : 3 * S.P.m ^ 3 ≤ 3 * S.P.m ^ 3 * S.P.M := Nat.le_mul_of_pos_right _ (by omega)
  have o : w030724 S.P.m O := by
    refine (hfac O hO).2 Z (fun z hz => (w068361 z hz).1) (fun z hz z' hz' h => ?_) (fun z hz z' hz' h => ?_) (by omega)
    · obtain ⟨x, -, rfl⟩ := w435328 z hz
      obtain ⟨x', -, rfl⟩ := w435328 z' hz'
      rw [S.s.injective h]
    · obtain ⟨x, -, rfl⟩ := w435328 z hz
      obtain ⟨x', -, rfl⟩ := w435328 z' hz'
      rw [S.s'.injective h]
  have o' := (w169351 O).2.2.2.2.2.2.2.2.2.1 _ o
  obtain ⟨H, hH, pull⟩ := w550517 L S.P.m S.P.E O S.A.B₀ S.A.B₁ S.A'.B₀ S.A'.B₁ ⟨o.2.2.1, o.2.2.2.2⟩ S.A.w157829 S.A.w273849
    S.A'.w157829 S.A'.w273849
  have w269440 : w131897 ∣ H := by
    by_contra hn
    have := c2 L S.P.m _ _ w131897 H (X₁.image S.v201174) c hH hn fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have f := S.w117456 x (w125775 x hx)
      have f' := S.fits' x (w125775 x hx)
      refine ⟨(mem_filter.1 (mem_filter.1 hx).1).2, (pull _ _ f.1 f'.1).2 ?_⟩
      rw [← f.2.1, ← f'.2.1]
      exact (mem_filter.1 hx).2
    rw [card_image_of_injective _ inj] at this
    have e : S.P.m ^ 2 * (S.P.m * S.P.E + S.P.m * S.P.E) = S.P.E * (2 * S.P.m ^ 3) := by ring
    have : S.P.E * (2 * S.P.m ^ 3) ≤ S.P.E * (3 * S.P.m ^ 3 * S.P.M) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨E₁, e₁, k₁⟩ := w383179 L S.P.m S.P.M S.U O Z o hM S.hU w068361 hZc
  obtain ⟨E₂, e₂, k₂⟩ := w383179 L S.P.m S.P.M S.U (swap O) (Z.image Prod.swap) o' hM S.hU (fun z hz => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    exact ⟨(w481299 O u).trans (w068361 u hu).1, (w068361 u hu).2.2, (w068361 u hu).2.1⟩)
    (by rwa [card_image_of_injective _ Prod.swap_injective])
  rw [(w169351 O).2.2.2.2.2.2.2.1, (w169351 O).2.2.2.2.2.2.2.2.1] at k₂
  have a1 : (1 : ℝ) ≤ w166291 O := by exact_mod_cast o.2.1
  have am : (w166291 O : ℝ) ≤ S.P.m := by exact_mod_cast o.2.2.1
  have w747348 : (1 : ℝ) ≤ w901615 O := by exact_mod_cast o.2.2.2.1
  have w221899 : (w901615 O : ℝ) ≤ S.P.m := by exact_mod_cast o.2.2.2.2
  set w554734 := (E₁.image Prod.fst ∪ E₂.image Prod.snd).biUnion fb ∪ S.A.B₁.roots.toFinset with hBX
  refine ⟨w166291 O / w901615 O, ?_, (div_le_self (by linarith) w747348).trans am,
    (w554734.biUnion fun x => (w715738 w131897 x).image fun y => (x, y)) ∪
      S.A'.B₁.roots.toFinset.biUnion fun y => (w715738 (swap w131897) y).image fun x => (x, y), ?_, fun z hz hE => ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; nlinarith
  · have r₁ := (Multiset.toFinset_card_le _).trans ((card_roots' S.A.B₁).trans S.A.w273849)
    have r₂ := (Multiset.toFinset_card_le _).trans ((card_roots' S.A'.B₁).trans S.A'.w273849)
    have r₃ : (E₁.image Prod.fst ∪ E₂.image Prod.snd).card ≤ 3 * S.P.m ^ 3 * S.P.M + 3 * S.P.m ^ 3 * S.P.M :=
      (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans e₁) (card_image_le.trans e₂))
    have r₄ : w554734.card ≤ (3 * S.P.m ^ 3 * S.P.M + 3 * S.P.m ^ 3 * S.P.M) * S.P.E + S.P.E :=
      (card_union_le _ _).trans (Nat.add_le_add ((card_biUnion_le_card_mul _ _ _ fun a _ => hfb a).trans
        (Nat.mul_le_mul_right _ r₃)) r₁)
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((card_biUnion_le_card_mul _ _ S.P.m fun x _ => card_image_le.trans ((w552165 L _ _ x c).2.1.trans c.2.2.2.2)).trans
        (Nat.mul_le_mul_right _ r₄))
      ((card_biUnion_le_card_mul _ _ S.P.m fun y _ => card_image_le.trans ((w552165 L _ _ y c').2.1.trans c'.2.2.2.2)).trans
        (Nat.mul_le_mul_right _ r₂))).trans ?_)
    have : S.P.E * S.P.m ≤ S.P.E * S.P.m * (S.P.m ^ 3 * S.P.M) := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · obtain ⟨x, y⟩ := z
    rw [mem_union, not_or] at hE
    have hx : x ∉ w554734 := fun h => hE.1 (mem_biUnion.2 ⟨x, h, mem_image.2 ⟨y, ((w552165 L _ _ x c).2.2 y).2 hz, rfl⟩⟩)
    have hy : S.A'.B₁.eval y ≠ 0 := fun h => hE.2 (mem_biUnion.2 ⟨y, Multiset.mem_toFinset.2 ((mem_roots S.A'.w229978).2 h),
      mem_image.2 ⟨x, ((w552165 L _ _ y c').2.2 x).2 ((w481299 w131897 (x, y)).trans hz), rfl⟩⟩)
    rw [hBX, mem_union, not_or] at hx
    have hx₁ : S.A.B₁.eval x ≠ 0 := fun h => hx.2 (Multiset.mem_toFinset.2 ((mem_roots S.A.w229978).2 h))
    have hx₂ : S.A.B₀.eval x / S.A.B₁.eval x ∉ E₁.image Prod.fst ∪ E₂.image Prod.snd := fun h =>
      hx.1 (mem_biUnion.2 ⟨_, h, w069623 _ _ hx₁ rfl⟩)
    have on : ev O (S.A.B₀.eval x / S.A.B₁.eval x, S.A'.B₀.eval y / S.A'.B₁.eval y) = 0 := by
      refine (pull x y hx₁ hy).1 ?_
      obtain ⟨R, rfl⟩ := w269440
      unfold ev at hz ⊢
      rw [evalEval_mul, hz, zero_mul]
    have l₁ := k₁ _ on fun h => hx₂ (mem_union_left _ (mem_image.2 ⟨_, h, rfl⟩))
    have l₂ := k₂ _ ((w481299 O _).trans on) fun h => hx₂ (mem_union_right _ (mem_image.2 ⟨_, h, rfl⟩))
    have q₁ := S.A.close (S.A.B₀.eval x / S.A.B₁.eval x)
    have q₂ := S.A'.close (S.A'.B₀.eval y / S.A'.B₁.eval y)
    rw [S.A.mul _ hx₁] at q₁
    rw [S.A'.mul _ hy] at q₂
    have hG : (2 : ℝ) * S.P.m + 1 ≤ S.P.w950745 := by
      have a : S.P.m ≤ S.P.m ^ 4 := Nat.le_self_pow four_ne_zero _
      have b : 44 * S.P.m ^ 4 ≤ S.P.w950745 := Nat.le_mul_of_pos_right _ (by positivity)
      exact_mod_cast (by omega : 2 * S.P.m + 1 ≤ S.P.w950745)
    have w659517 : (S.P.w950745 : ℝ) = 44 * S.P.m ^ 4 * S.P.M ^ 2 := by unfold w478944.w950745; push_cast; ring
    have M2 : (2 : ℝ) ≤ S.P.M := by exact_mod_cast hM
    rw [← w659517] at l₁ l₂
    refine ⟨v578396 (by linarith) am w747348 M2 hU hG q₁ q₂ l₁, ?_⟩
    rw [inv_div]
    exact v578396 (by linarith) w221899 a1 M2 hU hG q₂ q₁ l₂

end w018216.v568754
