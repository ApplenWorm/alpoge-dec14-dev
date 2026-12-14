module
public import P.M38959

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

private theorem w324144 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w079567 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w324144 _

private theorem w694040 {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (hg : g ≤ g') (h : w027929 P g) :
    w027929 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

private theorem w645148 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g g' : ℕ}
    {H H' : ℝ} {f : K} (hg : g ≤ g') (hH : H ≤ H') (h : v208099 F t y g H f) : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := h
  exact ⟨A, B, hB, w694040 hg hA, w259668.trans hg, fun i j => (w318764 i j).trans hH,
    fun j => (w081617 j).trans hH, he⟩

private theorem w204109 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w592678 G) : w592678 G' := by
  intro F K _ _ _ _ P t y D g H hM hD hP0 hH
  have H0 : 0 ≤ H := (w079567 P).trans hH
  have w048693 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨h1, h2⟩ := hP F K P t y D g H hM hD hP0 hH
  refine ⟨h1.trans (by exact_mod_cast h g), fun a b ha hb => ?_⟩
  obtain ⟨r1, r2, w080042⟩ := h2 a b ha hb
  refine ⟨fun f hf => w645148 (h g) ?_ (r1 f hf), fun ha0 => ?_, fun w838079 => ?_⟩
  · exact mul_le_mul_of_nonneg_right w048693 (by linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((r2 ha0).trans (by exact_mod_cast h g))
    rcases hO with hO | hO
    · exact Or.inl hO
    · refine Or.inr (lt_of_le_of_lt ?_ hO)
      exact mul_le_mul_of_nonneg_right w048693
        (by have := w324144 (v080867 O t); have := w324144 (v080867 O y); linarith)
  · refine (Set.encard_le_encard fun O hO => ?_).trans ((w080042 w838079).trans (by exact_mod_cast h g))
    simp only [Set.mem_ofPred_eq] at hO ⊢
    refine lt_of_le_of_lt ?_ hO
    exact mul_le_mul_of_nonneg_right w048693 (by have := w324144 (v080867 O a); linarith)

private theorem w070438 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w828696 G) :
    w828696 G' := by
  intro k K _ _ _ _ P t y n hC hM hD
  obtain ⟨h1, h2⟩ := hP k K P t y n hC hM hD
  refine ⟨fun hp => (h1 hp).trans ?_, h2.trans (h n)⟩
  gcongr
  exact_mod_cast h n

private theorem w764530 {F : Type} [Field F] {w : AbsoluteValue F ℝ} {N N' : ℕ} {x : F} {B B' : ℝ} (hN : N ≤ N')
    (hB : B ≤ B') (hB0 : 0 ≤ B) (h : w326854 w N x B) : w326854 w N' x B' := by
  refine ⟨h.1.trans ?_, fun hw => (h.2 hw).trans hB⟩
  exact mul_le_mul (by exact_mod_cast hN) hB hB0 (Nat.cast_nonneg _)

private theorem w329576 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w431695 G) : w431695 G' := by
  intro F K _ _ _ _ 𝓑 P y g H hS
  have H0 : 0 ≤ H := (w079567 P).trans hS.height_le
  have w048693 : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  obtain ⟨Ξ, S, hcard, w943557, hSc, w137697⟩ := hP F K 𝓑 P y g H hS
  refine ⟨Ξ, S, hcard.trans (h g), fun u hu => ⟨(w943557 u hu).1, w645148 (h g)
    (mul_le_mul_of_nonneg_right w048693 (by linarith)) (w943557 u hu).2⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans (mul_le_mul_of_nonneg_right w048693 (by linarith))⟩, ?_⟩
  intro O H' hPl w573381 w
  obtain ⟨ha, hb⟩ := w137697 O H' hPl w573381 w
  refine ⟨fun ν hν hc => ?_, hb⟩
  obtain ⟨u, hu, hu'⟩ := ha ν hν hc
  refine ⟨u, hu, fun a => w764530 (h g) ?_ ?_ (hu' a)⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν (h g)) (AbsoluteValue.nonneg _ _)
  · exact mul_nonneg (pow_nonneg (by linarith) _) (AbsoluteValue.nonneg _ _)

private theorem w595176 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w110116 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w595176 _

private theorem w034251 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (hr : v208099 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w539986, hBc, he⟩ := hr
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w539986 i j).trans hH, fun j => (hBc j).trans hH, he⟩

private theorem w035817 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w108314 G) : w108314 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v w573381
  exact hP F K 𝓑 P₀ y g D₀ H q P z hS hPl hN hE v fun e he D h1 h2 => w573381 e he D h1 (h2.trans (h _))

private theorem w960961 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w392611 G) :
    w392611 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE e he D β
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, w110116 P₀]
  exact (hP F K 𝓑 P₀ y g H q P z hS hPl hN hE e he D β).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hH)

private theorem w480798 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w698932 G) :
    w698932 G' := by
  intro F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  have hH : 0 ≤ 1 + H := by linarith [hS.height_le, w110116 P₀]
  obtain ⟨Γ, hc, hR, hV⟩ := hP F K 𝓑 P₀ y g H q P z hS hPl hN hE
  refine ⟨Γ, hc.trans (h g), fun f hf => w034251 (hR f hf) (h g)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) hH), ?_⟩
  intro M _ _ _ x k D L S hM hx hD hL hT e he β
  exact S.mono _ _ _ _ _ le_rfl (h _) (hV M x k D L S hM hx ((h _).trans hD) hL hT e he β)

private theorem w036921 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem w457710 {F : Type} [Field F] [NumberField F] (P : F[X][X]) : 0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w036921 _

private theorem w073467 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w267643 G) : w267643 G' := by
  intro N Q err w768197 F K _ _ _ _ P₀ t y D g g' H A M φ _ _ _ _ _ P q Φ 𝒰 S T hM hD w795580 hH hq hcard w188411 h𝒰 hS hg'
    hQ hT
  obtain ⟨x, z, hx, hz, hu, w943557⟩ := hP N Q err w768197 F K P₀ t y D g g' H A M φ P q Φ 𝒰 S T hM hD w795580 hH hq hcard
    w188411 h𝒰 hS ((h g).trans hg') hQ (lt_of_le_of_lt (by exact_mod_cast h (g + N g')) hT)
  refine ⟨x, z, hx, hz, hu, fun Ξ w075152 w237933 => ?_⟩
  have hS' := w943557 Ξ w075152 w237933
  have hX : 0 ≤ 1 + H + ∑ i, (ht (v080867 (x i) t) + ht (v080867 (x i) y)) := by
    have h0 : 0 ≤ H := (w457710 P₀).trans hH
    have : 0 ≤ ∑ i, (ht (v080867 (x i) t) + ht (v080867 (x i) y)) :=
      Finset.sum_nonneg fun i _ => add_nonneg (w036921 _) (w036921 _)
    linarith
  have hle : (G g : ℝ) * (1 + H + ∑ i, (ht (v080867 (x i) t) + ht (v080867 (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) ≤
      (G' g : ℝ) * (1 + H + ∑ i, (ht (v080867 (x i) t) + ht (v080867 (x i) y))) / (g' + 1) +
      max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) := by
    gcongr
    exact_mod_cast h g
  exact fun a b ha hb hw => (hS' a b ha hb hw).trans hle

private theorem w084512 {G G' : ℕ → ℕ} (hpos : ∀ b, 0 < G b) (h : ∀ b, G b ≤ G' b)
    (hP : w054113 G) : w054113 G' := by
  intro F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hC hS ho hM hPl hE w557112 w637352 w775088
  obtain ⟨P', t', y', hm, hd, hh⟩ := hP F K 𝓑 y H B q M P j o a₀ a₁ x z hC hS ho hM hPl hE w557112 w637352 w775088
  refine ⟨P', t', y', hm, hd, ?_⟩
  by_cases hB : 0 ≤ 1 + B
  · exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) hB)
  · exfalso
    have h0 := w457710 P'
    have hg : (0 : ℝ) < G (w236986 F K) := by exact_mod_cast hpos _
    have : (G (w236986 F K) : ℝ) * (1 + B) < 0 := mul_neg_of_pos_of_neg hg (by linarith)
    linarith

private theorem w387608 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w807783 G) :
    w807783 G' := by
  intro F₀ F K _ _ _ _ _ _ _ P t y g hC hD hM
  obtain ⟨K₀, w674330, w399631, t₀, y₀, B, h1, h2, h3, hB, h5, w911673⟩ := hP F₀ F K P t y g hC hD hM
  exact ⟨K₀, w674330, w399631, t₀, y₀, B, h1, h2, h3, hB.trans (by exact_mod_cast h g), h5, w911673⟩

private theorem w043621 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs h
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr F| : ℤ) : ℝ) := Int.cast_le.mpr h1
  simpa [Int.cast_abs] using h2

private theorem w848029 {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (hN : ∀ g, N g ≤ N' g) (w032394 : ∀ g d L, 0 ≤ L → err g d L ≤ err' g d L) (hP : w302460 N Q err) :
    w302460 N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hcard hB F _ _ hQ z T hV hD
  have hD' : v527894 (N g) T := fun H hH w795580 => hD H hH (w795580.trans (hN g))
  obtain ⟨p, hp, hs⟩ := hP g Z σ ν ρ hcard hB F hQ z T hV hD'
  refine ⟨p, hp, fun a b ha hb => (hs a b ha hb).trans ?_⟩
  have := w032394 g (finrank ℚ F) _ (w043621 F)
  linarith

private theorem w479327 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w054166 G) : w054166 G' := by
  refine w848029 h (fun g d L hL => ?_) hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)

private theorem w822867 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w607234 G) :
    w607234 G' := by
  refine w848029 h (fun g d L _ => ?_) hP
  have : (G g : ℝ) ≤ G' g := by exact_mod_cast h g
  linarith

private theorem w426025 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w171614 G) :
    w171614 G' := by
  intro F _ _
  obtain ⟨h1, h2⟩ := hP F
  refine ⟨fun T H hT hH hx => (h1 T H hT hH hx).trans ?_, fun H => (h2 H).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (by linarith)
  · exact_mod_cast h _

private theorem w392457 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this
  linarith [Real.log_nonneg h]

private theorem w863676 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w669514 G) :
    w669514 G' := by
  intro F _ _ K _ _ hC hg w557215
  obtain ⟨P, t, y, hM, hD, hH⟩ := hP F K hC hg (lt_of_le_of_lt (by exact_mod_cast h _) w557215)
  refine ⟨P, t, y, hM, ⟨hD.1.trans (h _), fun i => (hD.2 i).trans (h _)⟩, hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h _) (w392457 F)

private theorem w077916 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w101778 G) :
    w101778 G' := by
  intro F _ _ K _ _ hC hg
  exact (hP F K hC hg).trans (by exact_mod_cast h _)

private theorem w390233 {G G' : ℕ → ℕ} (h : ∀ b, G b ≤ G' b) (hP : w174758 G) :
    w174758 G' := by
  intro n F _ _ K _ _ P t y h1 h2 h3 h4 h5
  exact (hP n F K P t y h1 h2 h3 h4 h5).trans (by exact_mod_cast h _)

public theorem w758736 : w264218 := by
  intro w482950 w477939 w403742 w707638 hKr w601432 w653367 w094850 w068489 w429428 w039027 hRE w875129 hSE w647901 w711065 w355375 w884985 hFE w550553 hBN w762939 w378007 w148780
    hAB w713626 w520568 w102697 w565702 w004449 w755951 w333706 w102958 w734784 w234328 w124448 w371207 w962639 hNF w690640 w867638 w928473 w739831 w939350 hNM w676101 hKW hUS w953646 w600352 G G' w513829
  obtain ⟨hG, w596238⟩ := w513829
  have w467924 : w444302 := w713626 w707638
  have w626674 : w015956 := w520568 w707638
  have w606282 : w661175 := w004449 w403742
  have w518315 : w544233 w110500 := w755951 hSE w875129
  obtain ⟨-, -, w452762, w755573, -, -, -, w825838, w083952, w001756, -⟩ := w482950 G hG
  obtain ⟨-, -, w227599, -, -, -, -, -, w480973, w514831, -⟩ := w482950 (w126701 G) w452762
  obtain ⟨-, -, -, w620440, -, -, -, w430557, w809609, -, -⟩ := w482950 (w126701 (w126701 G)) w227599
  have w318385 : Lift G G^[99 ^ 1] := by
    have h := w825838 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have w997614 : Lift G^[99 ^ 1] G^[99 ^ 2] := w825838 1 2 (by norm_num)
  have w205190 : Lift G^[99 ^ 2] G^[99 ^ 3] := w825838 2 3 (by norm_num)
  have w389279 : ∀ b, G^[99 ^ 1] b ≤ G^[99 ^ 2] b := fun b => w755573 _ _ b b (by norm_num) le_rfl
  have w033360 : ∀ b, G^[99 ^ 1] b ≤ w126701 G b := fun b => w083952 1 (by norm_num) b
  have w776407 : ∀ b, G^[99 ^ 2] b ≤ w126701 G b := fun b => w083952 2 (by norm_num) b
  have w633164 : ∀ b, G^[99 ^ 3] b ≤ w126701 G b := fun b => w083952 3 (by norm_num) b
  have w083905 : ∀ b, G b ≤ w126701 G b := fun b => by
    have h := w083952 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have w533791 : v383889 1 G (w126701 G) := by
    have h := w001756 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have w731086 : v383889 1 (w126701 G) (w126701 (w126701 G)) := by
    have h := w514831 1 0
    rwa [Nat.add_zero, Function.iterate_one] at h
  have w937472 : ∀ b, w126701 G b ≤ w126701 (w126701 G) b := fun b => by
    have h := w480973 0 (by norm_num) b
    rwa [pow_zero, Function.iterate_one] at h
  have w661557 : Lift (w126701 (w126701 G)) (w126701 (w126701 G))^[99 ^ 1] := by
    have h := w430557 0 1 (by norm_num)
    rwa [pow_zero, Function.iterate_one] at h
  have w115675 : Lift (w126701 (w126701 G))^[99 ^ 1] (w126701 (w126701 G))^[99 ^ 2] := w430557 1 2 (by norm_num)
  have w877203 : Lift (w126701 (w126701 G))^[99 ^ 2] (w126701 (w126701 G))^[99 ^ 3] := w430557 2 3 (by norm_num)
  have w853787 : ∀ b, w126701 (w126701 G) b ≤ (w126701 (w126701 G))^[99 ^ 1] b := fun b => by
    have h := w620440 1 (99 ^ 1) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have w105397 : ∀ b, w126701 (w126701 G) b ≤ (w126701 (w126701 G))^[99 ^ 2] b := fun b => by
    have h := w620440 1 (99 ^ 2) b b (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have w694113 : w126701^[3] G = w126701 (w126701 (w126701 G)) := rfl
  have w990918 : ∀ b, w126701 (w126701 (w126701 G)) b ≤ G' b := fun b => by
    have h := (w001756 3 2).2 b
    rw [w694113] at h
    exact h.trans (w596238 b)
  have w877741 : ∀ b, (w126701 (w126701 G))^[99 ^ 2] b ≤ G' b := fun b => (w809609 2 (by norm_num) b).trans (w990918 b)
  have w902964 : ∀ b, (w126701 (w126701 G))^[99 ^ 3] b ≤ G' b := fun b => (w809609 3 (by norm_num) b).trans (w990918 b)
  have w318711 : w592678 G^[99 ^ 1] := w333706 w403742 G _ w318385
  have w062401 : w686181 G^[99 ^ 1] := w102697 w707638 G _ w318385
  have w164007 : w359300 G^[99 ^ 1] := w962639 G _ w318385
  have w641894 : w171614 G^[99 ^ 1] := w234328 G _ w318385
  have w586627 : w828696 G^[99 ^ 1] := w124448 w039027 G _ w318385
  have w661040 : w807783 G^[99 ^ 1] := w371207 w403742 w094850 w068489 w429428 G _ w318385
  have w732586 : w054113 G^[99 ^ 1] := hNM w403742 w875129 w518315 G _ w318385
  have w526908 : w431695 G^[99 ^ 2] := w734784 w403742 w875129 _ _ w997614 w318711
  have w933934 : w655569 G^[99 ^ 2] := w690640 w403742 _ _ w997614 w318711
  have w170792 : w108314 G^[99 ^ 2] := hNF hKr hAB w875129 w762939 w403742 _ _ w997614 w318711 w164007
  have w637207 : w698932 G^[99 ^ 2] :=
    w928473 w647901 w711065 w606282 w355375 w884985 hFE w550553 hBN w762939 w707638 w467924 w626674 _ _ w997614 w318711 w062401
  have w742080 : w267643 G^[99 ^ 2] := w739831 w403742 w606282 w477939 _ _ w997614 w318711
  have w435048 : w592678 G^[99 ^ 2] := w204109 w389279 w318711
  have w124037 : w392611 G^[99 ^ 3] := w867638 w403742 _ _ w205190 w435048 w933934
  have w890447 : w462909 (w126701 G) := w565702 w482950 w707638 w467924 G _ w533791
  have w225483 : w592678 (w126701 G) := w204109 w033360 w318711
  have w416118 : w431695 (w126701 G) := w329576 w776407 w526908
  have w401098 : w108314 (w126701 G) := w035817 w776407 w170792
  have w527536 : w392611 (w126701 G) := w960961 w633164 w124037
  have w105130 : w698932 (w126701 G) := w480798 w776407 w637207
  have w647222 : w486920 (w126701 (w126701 G)) :=
    w939350 w482950 w403742 w647901 w606282 w762939 w875129 w378007 w148780 w707638 w467924 w477939 _ _ w731086 w225483 w416118 w401098 w527536 w105130 w890447
  have w251993 : w409717 (w126701 (w126701 G)) := w102958 w482950 hRE w039027 w875129 _ _ w731086 w225483
  have w952379 : w592678 (w126701 (w126701 G)) := w204109 w937472 w225483
  have w880246 : w431695 (w126701 (w126701 G)) := w329576 w937472 w416118
  have w426831 : w267643 (w126701 (w126701 G)) := w073467 (fun b => (w776407 b).trans (w937472 b)) w742080
  have w986481 : ∀ b, 0 < G^[99 ^ 1] b := fun b => by
    have h1 : G b ≤ G^[99 ^ 1] b := by
      have h := w755573 1 (99 ^ 1) b b (by norm_num) le_rfl
      rwa [Function.iterate_one] at h
    exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hG.2 b)) h1
  have w194817 : w054113 (w126701 (w126701 G)) :=
    w084512 w986481 (fun b => (w033360 b).trans (w937472 b)) w732586
  have w468998 : w011086 (w126701 (w126701 G))^[99 ^ 1] := hKW w403742 w875129 w647901 _ _ w661557 w952379 w251993 w426831 w647222 w194817
  have w380013 : w483801 (w126701 (w126701 G))^[99 ^ 1] := w676101 w403742 w875129 _ _ w661557 w952379 w251993 w880246 w426831
  have w751521 : ∀ b, G b ≤ (w126701 (w126701 G))^[99 ^ 1] b := fun b =>
    ((w083905 b).trans (w937472 b)).trans (w853787 b)
  have w654146 : ∀ b, G^[99 ^ 1] b ≤ (w126701 (w126701 G))^[99 ^ 1] b := fun b =>
    ((w033360 b).trans (w937472 b)).trans (w853787 b)
  constructor
  · intro w252588
    have US := hUS w601432 _ _ w115675 w380013 w468998 (w479327 w751521 w252588)
    exact w863676 w877741 US
  · intro w339720
    have w136747 := w953646 w403742 w601432 w653367 _ _ w115675 (w426025 w654146 w641894) (w387608 w654146 w661040) w380013 w468998
      (w822867 w751521 w339720)
    have w824129 : ∀ b, G^[99 ^ 1] b ≤ (w126701 (w126701 G))^[99 ^ 2] b := fun b =>
      ((w033360 b).trans (w937472 b)).trans (w105397 b)
    have w335341 := w600352 _ _ w877203 (w070438 w824129 w586627) w136747
    exact ⟨w077916 w877741 w136747, w390233 w902964 w335341⟩

end w387988.w897473
