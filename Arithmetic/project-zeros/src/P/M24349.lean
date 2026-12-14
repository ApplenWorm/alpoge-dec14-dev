module

public import P.M91504
public import P.M99929
public import P.M01237
public import P.M13864
public import P.M49432
public import P.M86260
public import P.M09036
public import P.M40657
public import P.M42036
public import P.M11702
public import P.M79256
public import P.M98724

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w611853
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w867897

theorem w351671 (E : w541013 L) {n n' : E.w.W.M.F} (h : w560912.w880964 n n') {σ : Type} (s : Finset σ)
    (u : σ → E.w.W.M.F) (hu : ∀ i ∈ s, w560912.w746031 n n' (u i)) :
    w560912.w746031 n n' (w381257 s u) ∧ w530770 n (w381257 s u) = ∑ i ∈ s, w530770 n (u i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  have hl : ∀ i ∈ s.toList, w560912.w746031 n n' (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact ⟨h.w906249 0, by simp⟩
  | cons a l ih =>
    obtain ⟨hk, hip⟩ := ih fun i hi => hl i (by simp [hi])
    have ha := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.w867545 ha hk, by rw [h.w772878 ha hk, hip]⟩

theorem w920088 (k : ℕ) (E : w541013 L) (hE : E.v364617 (k + 8)) {m q : ℕ} [NeZero q] {a : w354910 L}
    (ha : E.w323743 m a q) {X : w131897 → w778835 E.w.D q} (hX : w369767 X) :
    w530770 (E.ℛ.w293067 a q X) (w851296 E.w.W X) ≤ w850857 m a + (E.Z ^ k)⁻¹ := by
  have hcR : k + 8 ≤ E.w229224 := hE.1
  have hT : w733139 E.w E.sc E.w229224 E.B m a := ⟨ha.1, ha.2.1, E.g, E.w654594, E.w989337, ha.2.2.2.1⟩
  have h1 := w920300.v476373.w727510 E.ℛ (by omega) (by omega) hT ha.2.2.2.2 hX
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w137398 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hE.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have he0 := E.sc.w126749
  have h3 : E.sc.e * E.sc.T ^ E.w229224 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h2 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT _
  have h5 : E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ 1 :=
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ k := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.w229224 := by gcongr
      _ ≤ 1 := h3
  have key : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact h5
  have := (abs_le.1 h1).2
  linarith

theorem w507177 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)) (w513829 : E.w295295 X) (x : ι) :
    ∃ n : E.w.W.M.F, v690086.w950391 E.w.tov166225 (w851296 E.w.W (X x)) ∧ v690086.w950391 E.w.tov166225 n ∧
      w560912.w880964 (w851296 E.w.W (X x)) n ∧ ∀ a : ι → w354910 L, (∀ z, E.w323743 m (a z) (q z)) →
        w560912.w746031 (w851296 E.w.W (X x)) n (E.w158919 a q X) ∧
        w530770 (w851296 E.w.W (X x)) (E.w158919 a q X) = w530770 (w851296 E.w.W (X x)) (E.ℛ.w293067 (a x) (q x) (X x)) := by
  set Z' : w131897 → ∀ z : {z // z ≠ x}, w778835 E.w.D (q z) := fun o z => X z o with hZ'
  have hP : w369767 (v908891 (X x) Z') :=
    w063112.w523873 w513829 (Equiv.piSplitAt x (fun z => w778835 E.w.D (q z)))
  have w598021 : ∀ z, w369767 (X z) := fun z => ((w357961.w080701.w834876 (E := X)).1 w513829).1 z
  have w820612 : Loc (X x) := (w598021 x).1
  have hF : v690086.w950391 E.w.tov166225 (w851296 E.w.W (X x)) := v690086.w690848 w820612
  obtain ⟨n, hn, ho, w012985, w257862⟩ := w920300.w379801.w763920 (h := E.w.tov166225) hP (1 : ℝ≥0)
  simp only [one_smul] at ho w012985 w257862
  have w418712 : w357961.w080701.Indep (X x) Z' := w357961.w080701.w369767.v255836 hP
  refine ⟨n, hF, hn, ho, fun a ha => ?_⟩
  have hT : ∀ z, w733139 E.w E.sc E.w229224 E.B m (a z) := fun z =>
    ⟨(ha z).1, (ha z).2.1, E.g, E.w654594, E.w989337, (ha z).2.2.2.1⟩
  have hfix : ∀ z, v050344 (X z) (E.ℛ.w293067 (a z) (q z) (X z)) := fun z =>
    E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (w598021 z)
  have hN : ∀ z, w521195 (E.ℛ.w293067 (a z) (q z) (X z)) := fun z =>
    E.ℛ.w252960 (X z) (hT z) (ha z).2.2.2.2 (w598021 z)
  have w421702 : ∀ z (hz : z ≠ x), v050344 Z' (E.ℛ.w293067 (a z) (q z) (X z)) := fun z hz =>
    (hfix z).mono (fun o o' h => congrFun h ⟨z, hz⟩)
  have hk : ∀ z, w560912.w746031 (w851296 E.w.W (X x)) n (E.ℛ.w293067 (a z) (q z) (X z)) := by
    intro z
    by_cases hz : z = x
    · subst hz; exact w012985 _ (hfix z)
    · exact w257862 _ (hN z) (w421702 z hz)
  have w046396 := w351671 E ho Finset.univ (fun z => E.ℛ.w293067 (a z) (q z) (X z)) (fun z _ => hk z)
  refine ⟨w046396.1, ?_⟩
  rw [show E.w158919 a q X = w381257 Finset.univ (fun z => E.ℛ.w293067 (a z) (q z) (X z)) from rfl, w046396.2]
  rw [Finset.sum_eq_single x]
  · intro z _ hz
    have h2 := w883580.Field.v690086.w061133.w833850 E.w.tov166225 w418712 (a := w851296 E.w.W (X x)) (a' := 0) (b := 0)
      (b' := E.ℛ.w293067 (a z) (q z) (X z)) ⟨w866599 w820612, hF.w252960⟩
      (w883580.Field.v690086.w061133.v643380 E.w.tov166225 (X x)) (w883580.Field.v690086.w061133.v643380 E.w.tov166225 Z')
      ⟨w421702 z hz, hN z⟩
    simpa using h2
  · intro h; exact absurd (Finset.mem_univ x) h

end w867897

open Classical in
theorem w550928 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r₁ F → E.v524605 m r₂ F' → E.w431501 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.v886155 m (r₁ + r₂) Q →
      E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, w668408 E.w E.sc m (q z)) → E.w295295 X → j₁ < E.w646443 → j₂ < E.w646443 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ w974855 w370372 : E.w.W.M.F,
      v690086.w950391 E.w.tov166225 (w851296 E.w.W (X x)) ∧ v690086.w950391 E.w.tov166225 w974855 ∧
      v690086.w950391 E.w.tov166225 (w851296 E.w.W (X y)) ∧ v690086.w950391 E.w.tov166225 w370372 ∧
      w560912.w880964 (w851296 E.w.W (X x)) w974855 ∧ w560912.w880964 (w851296 E.w.W (X y)) w370372 ∧
      w560912.w746031 (w851296 E.w.W (X x)) w974855 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X) ∧ w560912.w746031 (w851296 E.w.W (X x)) w974855 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X) ∧
      w560912.w746031 (w851296 E.w.W (X y)) w370372 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X) ∧ w560912.w746031 (w851296 E.w.W (X y)) w370372 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X) ∧
      w530770 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X) (w851296 E.w.W (X x)) ≤ w850857 m (E.v500975 (F (i + 1))) + (E.Z ^ k)⁻¹ ∧
      w530770 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X) (w851296 E.w.W (X y)) ≤ w850857 m (E.v500975 (F i)) + (E.Z ^ k)⁻¹ ∧
      w530770 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X) (w851296 E.w.W (X x)) ≤ w850857 m (E.v500975 (F' j)) + (E.Z ^ k)⁻¹ ∧
      w530770 (E.w158919 (v776592 (fun z => E.v500975 (F' (t z).2)) x y) q X) (w851296 E.w.W (X y)) ≤ w850857 m (E.v500975 (F' (j + 1))) + (E.Z ^ k)⁻¹ := by

  intro κ k
  refine ⟨k + 8, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _hι hm1 w677183 hmn _hr hF hF' w941841 hxy htx w722735 hle w431513
    w697621 w975235 w173280 w649023 w682874 w223311 w513829 w643734 w878637 w731880 w074118 w959373
  have w962590 : ∀ z, E.w323743 m (E.v500975 (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, w677183, w481474.w680212 E (fun τ j => hF.2.2 _ (hle z).1 τ j), w223311 z⟩
  have w551162 : ∀ z, E.w323743 m (v776592 (fun z => E.v500975 (F' (t z).2)) x y z) (q z) := by
    intro z
    have hG : ∀ w, E.w323743 m (E.v500975 (F' (t w).2)) (q z) := fun w =>
      ⟨hm1, hmn, w677183, w481474.w680212 E (fun τ j => hF'.2.2 _ (hle w).2 τ j), w223311 z⟩
    unfold v776592
    split_ifs <;> exact hG _
  have w815779 : ∀ z, w369767 (X z) := fun z => ((w357961.w080701.w834876 (E := X)).1 w513829).1 z
  obtain ⟨w974855, hpX, w755849, w375411, hX⟩ := w867897.w507177 E m q X w513829 x
  obtain ⟨w370372, w395747, w981415, w937838, hY⟩ := w867897.w507177 E m q X w513829 y
  obtain ⟨w345530, w504774⟩ := hX _ w962590
  obtain ⟨w027831, w128824⟩ := hX _ w551162
  obtain ⟨w195777, w248099⟩ := hY _ w962590
  obtain ⟨w740946, w664824⟩ := hY _ w551162
  refine ⟨w974855, w370372, hpX, w755849, w395747, w981415, w375411, w937838, w345530, w027831, w195777, w740946, ?_, ?_, ?_, ?_⟩
  · rw [w903466.w044525, w504774, w903466.w044525]
    have := w867897.w920088 k E hE (w962590 x) (w815779 x)
    simpa [htx] using this
  · rw [w903466.w044525, w248099, w903466.w044525]
    have := w867897.w920088 k E hE (w962590 y) (w815779 y)
    simpa [w722735] using this
  · rw [w903466.w044525, w128824, w903466.w044525]
    have := w867897.w920088 k E hE (w551162 x) (w815779 x)
    simpa [v776592, w722735] using this
  · rw [w903466.w044525, w664824, w903466.w044525]
    have := w867897.w920088 k E hE (w551162 y) (w815779 y)
    simpa [v776592, Ne.symm hxy, htx] using this

end w920300.w541013.w611853

end
