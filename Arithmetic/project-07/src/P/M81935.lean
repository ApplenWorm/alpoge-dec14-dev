module
public import P.M72369
public import P.M35996
public import P.M51805
public import P.M16771
public import P.M13607

@[expose] public section

noncomputable section
namespace w439130.V.w214750
open w439130.V.w618655 w439130.v262029.w374723.w374404

private theorem w444236 {G G₁ H G' : ℕ → ℕ} (hA : w199544 G G₁ H G') {i b x : ℕ} (hx : x ≤ G^[i] b)
    (hi : i ≤ 99) : x ≤ H b ∧ x ≤ H^[99] b ∧ x ≤ G' b := by
  have h₁ : x ≤ H b := (hA.1.le hx hi).trans (hA.2.1 b)
  have h₂ : x ≤ H^[99] b :=
    h₁.trans (by simpa using hA.2.2.1.w324033 (i := 1) (j := 99) (by norm_num) (le_refl b))
  exact ⟨h₁, h₂, h₂.trans (hA.2.2.2 b)⟩

private theorem w664454 {G G₁ H G' : ℕ → ℕ} (hA : w199544 G G₁ H G') {X : w289150} {g : ℕ} {J : ℝ}
    (hd : X.w262278 G' g J) {i x : ℕ} (hx : x ≤ G^[i] g) (hi : i ≤ 99) : (x : ℝ) ≤ J := by
  obtain ⟨-, -, g', hg', w472424, -⟩ := hd
  have h₁ : x ≤ H^[99] g := (w444236 hA hx hi).2.1
  have h₂ : H^[99] g ≤ H^[99] g' := hA.2.2.1.w324033 le_rfl hg'
  exact (Nat.cast_le.mpr (h₁.trans (h₂.trans (hA.2.2.2 g')))).trans w472424.1

private theorem w938279 (X : w289150) {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (w573381 : X.w026923 g v) :
    r ≤ X.s := by
  classical
  have w354342 := (w439130.V.w564828.v786994.w889213 w439130.V.w850248.w122785).1
  have w637352 : w439130.V.w850248.w101243 X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have w477261 : ∀ a, v a ∈ Submodule.span X.K ((Finset.univ.image X.D : Finset _) : Set _) := by
    intro a
    rw [w354342 X.K X.κ X.s X.T X.D X.basis w637352 (v a) (w573381.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span_aux' v w573381.2.1 _ (by rintro _ ⟨a, rfl⟩; exact w477261 a)
  simp only [Fintype.card_fin, Finset.coe_sort_coe, Fintype.card_coe] at h
  exact h.trans (Finset.card_image_le.trans (by simp))

private theorem w169921 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    8 * (g + 1) ^ 2 ≤ G^[3] g ∧ 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g ∧ G (8 * (g + 1) ^ 2) ≤ G^[4] g ∧
      (8 * (g + 1) ^ 2 + 1) * G (G (8 * (g + 1) ^ 2)) ≤ G^[6] g := by
  have a₁ : g + 1 ≤ G^[1] g := by simpa using hG.v269580 g
  have a₂ : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
  have a₃ : 8 * (g + 1) ^ 2 ≤ G^[3] g := by
    rw [sq]; exact hG.v904578 a₂ (hG.v904578 a₁ a₁)
  have a₄ : 8 * (g + 1) ^ 2 + 1 ≤ G^[4] g :=
    hG.v707039 a₃ (le_trans (by norm_num) (hG.up a₂ (by norm_num)))
  have a₅ : G (8 * (g + 1) ^ 2) ≤ G^[4] g := hG.v073861 a₃
  have a₆ : G (G (8 * (g + 1) ^ 2)) ≤ G^[5] g := hG.v073861 a₅
  exact ⟨a₃, a₄, a₅, hG.v904578 (hG.up a₄ (by norm_num)) a₆⟩

private theorem w814699 (g : ℕ) {J : ℝ} (w513829 : 0 ≤ J) :
    (2 * g + 5) * (J / ((8 * (g + 1) ^ 2 : ℕ) + 1)) ≤ J / (g + 1) := by
  have hp : (0 : ℝ) < (8 * (g + 1) ^ 2 : ℕ) + 1 := by positivity
  have hq : (0 : ℝ) < g + 1 := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ hp hq]
  have h : ((2 * g + 5) * (g + 1) : ℝ) ≤ (8 * (g + 1) ^ 2 : ℕ) + 1 := by
    push_cast; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h w513829]

theorem w597073 : w910214 := by
  intro mono n G G₁ H G' hA values w768470 w979580 w926195 space step below X E Φ r g v J hr w845670 hΦ w573381
  have hG : w767388 G := hA.1.1
  have hH : w767388 H := hA.2.2.1
  have hGG' : ∀ i ≤ 99, ∀ b, G^[i] b ≤ G' b := fun i hi b => (w444236 hA le_rfl hi).2.2
  have w513829 : 0 ≤ J := by
    obtain ⟨-, -, g', -, w472424, -⟩ := w845670
    exact w289150.w119990 X w472424
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
  · exact below X E Φ r g v J hlt
      (mono G G' X g g 0 J hG le_rfl le_rfl (fun b _ => hGG' 3 (by norm_num) b) w845670) hΦ w573381
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨b₃, b₄, w758661, b₆⟩ := w169921 hG g
  set g₂ := 8 * (g + 1) ^ 2 with hg₂
  set g₃ := G g₂ with hg₃
  have w531772 : g ≤ g₂ := by rw [hg₂]; nlinarith
  have w358239 : g₂ ≤ g₃ := (hG.v269580 g₂).le
  have w101225 : g ≤ g₃ := w531772.trans w358239
  have w976116 : X.w131981 g₂ (G g₂) J :=
    w289150.w534579 X mono values hG (k := 3) w531772 b₃ (fun b _ => hGG' _ (by norm_num) b) w845670
  have w437821 : X.w131981 g₃ (G g₃) J :=
    w289150.w534579 X mono values hG (k := 4) w101225 w758661 (fun b _ => hGG' _ (by norm_num) b) w845670
  have w741631 : X.w262278 H g₃ J := by
    refine mono H G' X g g₃ 1 J hH w101225 (by simpa using (w444236 hA w758661 (by norm_num)).1) ?_ w845670
    intro b _
    exact (hH.w324033 (i := 1 + 3) (j := 99) (by norm_num) le_rfl).trans (hA.2.2.2 b)
  have w400569 : X.w262278 G g₃ J :=
    mono G G' X g g₃ 4 J hG w101225 w758661 (fun b _ => hGG' _ (by norm_num) b) w845670
  have w840286 : r ≤ g := by
    have h := w845670.1.card_le
    have := w938279 X w573381.1
    omega
  set u := J / ((g₂ : ℝ) + 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hp₂ : (0 : ℝ) < (g₂ : ℝ) + 1 := by positivity
  have w690464 : (G g₃ : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ hp₂, mul_comm]
    exact_mod_cast w664454 hA w845670 b₆ (by norm_num)
  have w648310 : (2 * g + 5) * u ≤ J / (g + 1) := w814699 g w513829
  have w853844 : J / ((g₃ : ℝ) + 1) ≤ u :=
    div_le_div_of_nonneg_left w513829 hp₂ (by exact_mod_cast Nat.succ_le_succ w358239)
  have hint : X.w465757 (G g₂) v := by
    refine w926195 X E Φ r g₂ v J w976116 (w289150.w129896 X hΦ w531772) (w289150.w607068 X w573381 w531772) ?_
    intro Φ' w763155 hsub
    rcases w768470 X E Φ' r g₃ v (-2 * u) J w437821 w763155 (w289150.w522612 X w573381.1 w101225) with w365541 | hbasis
    · exfalso
      have hΛ : -(g₃ * J) ≤ -2 * u := by
        have h₁ : u ≤ J := div_le_self w513829 (by linarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)])
        have h₂ : (2 : ℝ) ≤ g₃ := by exact_mod_cast le_trans (by omega) (hG.w188650 g₂)
        nlinarith
      obtain ⟨X', w062325, r', g₁, v', hr', hg₁, w444377, w876295, hv', hex⟩ :=
        step X E Φ' r g₃ v (-2 * u) J w741631 w763155 (w289150.w607068 X w573381 w101225) hΛ w365541
      have h₁ := below X' E w062325 r' g₁ v' J hr' w444377 w876295 hv'
      have h₂ := w979580 X E Φ Φ' r g₃ v J w437821 (w289150.w129896 X hΦ w101225) w763155 hsub
        (w289150.w522612 X w573381.1 w101225)
      have h₃ : ((g : ℝ) + 1) * (-2 * u) ≤ min (-2 * u) (r * (-2 * u)) := by
        have hr' : (r : ℝ) ≤ g := by exact_mod_cast w840286
        exact le_min (by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) (by nlinarith)
      have h₄ : J / ((g₁ : ℝ) + 1) ≤ J / ((g₃ : ℝ) + 1) :=
        div_le_div_of_nonneg_left w513829 (by positivity) (by exact_mod_cast Nat.succ_le_succ hg₁)
      nlinarith
    · exact w289150.w675670 X hbasis (by linarith)
  have h := space X E Φ r g₃ v J w400569 (w289150.w129896 X hΦ w101225) (w289150.w522612 X w573381.1 w101225) hint
  have h' : J / ((g₃ : ℝ) + 1) ≤ J / ((g : ℝ) + 1) :=
    div_le_div_of_nonneg_left w513829 (by positivity) (by exact_mod_cast Nat.succ_le_succ w101225)
  linarith

end w439130.V.w214750
