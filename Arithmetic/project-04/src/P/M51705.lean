module
public import P.M79248
public import P.M45925

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230

namespace w753611
open w439130.v875870.w753611

section Sum
variable {F : Type} [Field F] [NumberField F]

open Classical in
def w030033 {ι : Type} (κ : ι → F) (φ : F) (c : w877358 F → ι) (T : Finset (w877358 F)) (x : T → ℝ) (R : ℕ+)
    (w : w877358 F) : ℝ :=
  w707301 κ φ c T (fun _ => 1) R w + if hw : w ∈ T then x ⟨w, hw⟩ else 0

theorem w151526 (hPL : w110534) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F) (hφ : φ ≠ 0)
    (c : w877358 F → ι) (T : Finset (w877358 F)) (x : T → ℝ) (R : ℕ+) :
    (w030033 κ φ c T x R).support.Finite ∧ ∑ᶠ w, w030033 κ φ c T x R w =
      (∑ᶠ w : w877358 F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (x w - w.1.w370835) -
        2 * finrank ℚ F * Real.log (R : ℕ) := by
  classical
  obtain ⟨hfin, hsum⟩ := w813755 hPL κ hκ φ hφ c T (fun _ => 1) (fun _ => one_ne_zero) R
  set X : w877358 F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have w558192 : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have w636690 : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (w558192 w (Finset.mem_coe.not.mp hT))
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (w558192 w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  have heq : w030033 κ φ c T x R = fun w => w707301 κ φ c T (fun _ => 1) R w + X w := by
    funext w
    simp only [w030033, hX]
  refine ⟨heq ▸ (hfin.union w636690).subset (Function.support_add _ _), ?_⟩
  rw [heq, finsum_add_distrib hfin w636690, hsum, hXs]
  simp only [w852230 hPL, Real.log_one, neg_zero, zero_sub, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

end Sum

private theorem w943780 {A C L L' J B B' c N : ℝ} (h : A - C * L + L' ≤ J + B) (hc : c ≤ N)
    (hB : 0 ≤ B') : A - N - B + (-C * L + L') ≤ J - c + B' := by
  linarith

private theorem w545893 {X J B B' c : ℝ} (h : X ≤ J - c + B) (hB : 0 ≤ B') :
    X - 0 - B + 0 ≤ J - c + B' := by
  linarith

private theorem w080255 {S A B C Y E₀ D w798693 : ℝ} (hS : S = A + B - C) (w246507 : S ≤ Y + (E₀ + D))
    (hE : E₀ + (D + C) ≤ w798693) : A + B ≤ Y + w798693 := by
  linarith

theorem w847411 (hPL : w110534) (w634891 : w945519) (w205450 : w893318)
    (hFE : w179014) (hCF : w127531) (w528673 : w682922) {G : ℕ → ℕ} (hG : w767388 G)
    (hS : v074912.v602443 G) (w282145 : w895891 G) (hBC : w096485 G) (w239323 : w676429 G)
    (w732912 : w460461 G) (w252779 : w071911 G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (w875129 : w493314 e err)
    {E : ℕ → ℕ → ℕ} {w075764 : ℕ → ℕ → ℝ → ℝ} (hE : ∀ g d, G (w470679 G e g d) ≤ E g d)
    (w686054 : ∀ g d (L : ℝ), 0 ≤ L → err (w486657 G g) d L +
      (d * G (w983284 G g) + 2 * d * Real.log (G (w983284 G g)).factorial) ≤ w075764 g d L) :
    w253412 E w075764 := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  have w926297 := w424165 hG
  obtain ⟨h1, w851069, hpos, w633365, hab, w441559, w989957⟩ := w169921 hG e g (finrank ℚ F)
  have w101753 := w926297 (w470679 G e g (finrank ℚ F))
  have w109029 := hE g (finrank ℚ F)
  have w417284 := w926297 (w983284 G g)
  have hgg := w926297 g
  have w865866 : G g ≤ w983284 G g :=
    (hG.1 (Nat.le_of_succ_le hgg)).trans ((hG.1 (hG.1 (Nat.le_of_succ_le hgg))).trans w851069)
  have hqs : q + s ≤ g := h𝒜.1
  have hU : ∀ i, ∃ x, x ∈ (𝒜.U i).1 := fun i => ⟨P.pt, hP i⟩
  obtain ⟨z, w138866, hgen⟩ := w282145 k V q s 𝒜 F P (hP 0)
  rcases hgen (w470679 G e g (finrank ℚ F)) (w666759 (by omega) h𝒜) with hx | hz
  · exact Or.inl (w211533 w109029 hx)
  have w931373 : ∀ b ≤ w470679 G e g (finrank ℚ F), w845992 b 𝒜.τ z := fun b hb =>
    w584223 hb hz
  rcases hBC g k V q s 𝒜 h𝒜 F P hP with hx | w113067
  · exact Or.inl (w211533 (by omega) hx)
  obtain ⟨w107538, w197245⟩ := (w634891 k V 𝒜.τ 𝒜.independent).2
  have hxc := w205476 𝒜 w107538
  have w996984 : ∀ b f, w854558 b 𝒜.τ f → w854558 b ((w300384 𝒜 w107538).x ∘ w247776 𝒜) f := by
    intro b f hf
    rw [hxc]
    exact hf
  have hxg : ∀ b, w845992 b 𝒜.τ z → w845992 b ((w300384 𝒜 w107538).x ∘ w247776 𝒜) z := by
    intro b hb
    rw [hxc]
    exact hb
  have hcomp : z.val ∘ (w300384 𝒜 w107538).x ∘ w247776 𝒜 = P.v080867 ∘ 𝒜.τ := by
    funext i
    rw [← w138866]
    exact congrArg z.val (congrFun hxc i)
  have hxe : ∀ b, w536890 b (z.val ∘ (w300384 𝒜 w107538).x ∘ w247776 𝒜) →
      w536890 b (P.v080867 ∘ 𝒜.τ) := by
    intro b hb
    rw [hcomp] at hb
    exact hb
  rcases w252779 (w983284 G g) (w300384 𝒜 w107538) (w247776 𝒜) (q + 1) s m 𝒜.t a σ
      (w413701 h𝒜 h1 w107538) (by omega) hA.1 (by omega)
      (fun i j => w996984 _ _ <| w968506 (by omega) (h𝒜.2 i j))
      (fun i => ⟨w049252 (hU i) (ha i).1,
        w996984 _ _ <| w968506 (by omega) (ha i).2⟩)
      (fun l => w996984 _ _ <| w968506 (by omega) (hσ l)) hA.2.1
      (w310948 hA)
      (fun i O hO l => w389056 hA 𝒜 (ha i).1 O hO l) F z
      (hxg _ (w931373 _ w989957)) with hx | w244452
  · exact Or.inl (w211533 (by omega) (hxe _ hx))
  rcases w875129 (w486657 G g) (w300384 𝒜 w107538) (w247776 𝒜)
      (w413701 h𝒜 (by omega) w107538) (w401419 𝒜 w107538 w197245) F z
      (hxg _ (w931373 _ w441559))
      with hx | hsum
  · exact Or.inl (w211533 (by omega) (hxe _ hx))
  right
  intro c T Y W w234395 h j hc hD
  rw [← w138866]
  have hb : ∀ (w : w877358 F) j, w.norm (z.val (𝒜.t (c w) j)) ≤
      w.bound (v038148 (w983284 G g)) := by
    intro w j
    rw [w138866]
    exact (w113067 w (c w) (hc w) j).trans (w311359 hPL w w865866)
  have w382856 : w845992 (G g) 𝒜.τ z := w931373 _ (by omega)
  have w336326 : ∀ i, z.val (κ i) ≠ 0 := fun i =>
    (v422543 hG hS 𝒜.independent w382856 (hκ i).2 (w049252 (hU i) (hκ i).1)).2.2.2
  have w018247 : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have w836293 : z.val φ ≠ 0 := (v422543 hG hS 𝒜.independent w382856 hφ w018247).2.2.2
  set x : T → ℝ := fun w => -(w234395 w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) with w099048
  obtain ⟨hfin, w654999⟩ := w151526 hPL (fun i => z.val (κ i)) w336326 (z.val φ) w836293 c T x
    (v038148 (G (w983284 G g)))
  have w947525 := hPL F
  have w823810 : ∀ (w : w877358 F) N, 0 ≤ Real.log (w.bound N) := fun w N =>
    Real.log_nonneg (w947525.2.1 w N 1).1
  have w462311 : ∀ (w : w877358 F) {ι : Type} (u : ι → F), w625083 w u ≤ w.w370835 := by
    intro w ι u
    unfold w625083
    split
    · exact le_rfl
    · exact (w947525.2.1 w 1 1).2.2.1
  have key := hsum (w030033 (fun i => z.val (κ i)) (z.val φ) c T x (v038148 (G (w983284 G g)))) hfin
    (fun w => by
      by_cases hw : w ∈ T
      · have w188873 := hD ⟨w, hw⟩
        obtain ⟨u, hu, w513829, hle⟩ := w731343 hPL w528673 hG hS w239323 𝒜 h𝒜 w107538 w197245 hK hφ (hκ (c w))
          (hU (c w)) w188873.1 w188873.2.1 w188873.2.2.1 w188873.2.2.2.1 w188873.2.2.2.2 z (w931373 _ w989957) w (hb w)
        refine ⟨u, fun i => w996984 _ _ <| w968506 (by omega) (hu i), w513829, ?_⟩
        simp only [w030033, w707301, hw, ↓reduceDIte, ↓reduceIte, mul_one, w099048]
        exact w943780 hle (w462311 w _) (w823810 w _)
      · obtain ⟨u, hu, w513829, hle⟩ := w453219 w205450 hFE hCF hG hS w732912 𝒜 h𝒜 w107538 w197245 hK hφ
          (hκ (c w)) (hU (c w)) z (w931373 _ w989957) w (hb w)
        refine ⟨u, fun i => w996984 _ _ <| w968506 (by omega) (hu i), w513829, ?_⟩
        simp only [w030033, w707301, hw, ↓reduceDIte, ↓reduceIte, mul_one]
        exact w545893 hle (w823810 w _))
  have w152520 : 0 ≤ logHeight (z.val ∘ (w300384 𝒜 w107538).x) := by
    refine w439130.v875870.w753611.v831672 hPL _ 0 ?_
    change z.val ((w300384 𝒜 w107538).x 0) = 1
    rw [(w300384 𝒜 w107538).x_zero]
    simp only [w439130.V.v294081.val]
    split
    · exact map_one z.φ
    · exact absurd (one_mem _) ‹_›
  have w671499 := w153746 w152520 hpos hab (w244452 c hb) key
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have w473343 := w686054 g (finrank ℚ F) _ hL
  have hR : (((v038148 (G (w983284 G g)) : ℕ+) : ℕ) : ℝ) = ((G (w983284 G g)).factorial : ℝ) :=
    rfl
  rw [hR] at w654999
  exact w080255 w654999 w671499 w473343

end w753611

theorem w193378 : w753611 := by
  intro hPL w634891 w205450 hFE hCF w528673 G G' hL hS w282145 hBC w239323 w732912 w252779
  exact ⟨fun w875129 => w753611.w847411 hPL w634891 w205450 hFE hCF w528673 hL.1 hS w282145 hBC w239323 w732912 w252779
      w875129 (fun g d => (w439130.v875870.w753611.w418859 hL g d).1)
      (fun g d L w262360 => (w439130.v875870.w753611.w418859 hL g d).2 L w262360),
    fun w875129 => w753611.w847411 hPL w634891 w205450 hFE hCF w528673 hL.1 hS w282145 hBC w239323 w732912 w252779
      w875129 (fun g d => (w439130.v875870.w753611.w098487 hL g d).1)
      (fun g d L w262360 => (w439130.v875870.w753611.w098487 hL g d).2 L w262360)⟩

end w439130.v875870.w604267
