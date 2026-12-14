module

public import P.M91504
public import P.M69489
public import P.M97240
public import P.M75424
public import P.M37888
public import P.M46242
public import P.M94378
public import P.M74183
public import P.M26091
public import P.M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w295242
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w443230 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → w354910 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (D : ∀ i, w131897 → w778835 E.w.D (E.P ^ r))
      (H : ∀ i, w131897 → w778835 E.w.D (E.w430760 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.w323743 m (b i) (q i)) → (∀ i, E.w323743 m (c i) (q i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      w530770 (E.S.v040221 (E.w158919 b q X)) (E.S.v040221 (E.w158919 c q X)) ≤
        w530770 (E.S.v040221 (E.w158919 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ w851296 E.w.W (fun ω (i : ι) => D i ω))) (E.S.v040221 (E.w158919 c q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w593656.w138516 (L := L) κ (2 * k + 2 * κ + 4)
  obtain ⟨c₂, h₂⟩ := w025866.w984719 (L := L) κ (k + κ + 2)
  obtain ⟨c₃, h₃⟩ := w920300.w541013.w696611 (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc w910240 htop hU
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r b q X D H hι hr hb w910240 htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b q X D H hι hr hb w910240 htop hU
  have w513829 : w369767 (fun ω (i : ι) => X i ω) :=
    (show w369767 (v908891 (fun ω (i : ι) => X i ω) (v908891 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω)))
      from hU).v206528
  have w598021 : ∀ i, w369767 (X i) := fun i => ((w357961.w080701.w834876 (E := X)).1 w513829).1 i
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m c q X hι hc w598021
  have w577631 : ∀ {a : w354910 L} {qq : ℕ}, E.w323743 m a qq → w733139 E.w E.sc E.w229224 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.w654594, E.w989337, hf.2.2.2.1⟩
  haveI := E.w.toExt.w175832
  have w418712 : w357961.w080701.Indep (fun ω (i : ι) => X i ω) (fun ω (i : ι) => D i ω) :=
    (w357961.w080701.w369767.v255836 hU).mono (w357961.w080701.w063112.w656511 _)
      (w357961.w080701.w063112.w918754 _ _)
  have hfy : w357961.w080701.v050344 (fun ω (i : ι) => X i ω) (E.w158919 b q X) :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (w577631 (hb i)) (hb i).2.2.2.2 (w598021 i)).mono (fun o o' h => congrFun h i)
  have hfx : w357961.w080701.v050344 (fun ω (i : ι) => X i ω) (E.w158919 c q X) :=
    w883580.Field.v690086.w993584.w223619.w615203 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (w577631 (hc i)) (hc i).2.2.2.2 (w598021 i)).mono (fun o o' h => congrFun h i)
  have hy0 : w530770 (E.w158919 b q X) (w851296 E.w.W (fun ω (i : ι) => D i ω)) = 0 := (w075432 w418712 hfy).2
  have hx0 : w530770 (E.w158919 c q X) (w851296 E.w.W (fun ω (i : ι) => D i ω)) = 0 := (w075432 w418712 hfx).2
  set y := E.w158919 b q X with w198322
  set x := E.w158919 c q X with w099048
  set F := w851296 E.w.W (fun ω (i : ι) => D i ω) with w517647
  have w896916 := w920300.w379801.w704844.w224839 E.S y F
  have w886000 := w920300.w379801.w704844.w224839 E.S F x
  rw [hy0] at w896916
  rw [w044525 F x, hx0] at w886000
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := w019127.ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have w441559 : (E.Z ^ (2 * k + 2 * κ + 4))⁻¹ = e ^ 2 := by
    rw [he, show 2 * k + 2 * κ + 4 = (k + κ + 2) * 2 by ring, pow_mul, inv_pow]
  rw [w441559] at e₁
  rw [← he] at e₂
  have hd : dist (E.S.v040221 (y ⊞₂ F)) (E.S.v040221 y ⊞₂ E.S.v040221 F) ≤ 2 * e := by
    have h0 : 0 ≤ dist (E.S.v040221 (y ⊞₂ F)) (E.S.v040221 y ⊞₂ E.S.v040221 F) := dist_nonneg
    nlinarith
  have hF0 : 0 ≤ w530770 (E.S.v040221 F) (E.S.v040221 x) := by
    nlinarith [sq_nonneg (dist (E.S.v040221 (F ⊞₂ x)) (E.S.v040221 F ⊞₂ E.S.v040221 x))]
  have w800729 : dist (E.S.v040221 (y ⊞₂ F))
      (E.S.v040221 (E.w158919 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤ e :=
    (w920300.w379801.w704844.w167573 E.S _ _).trans e₂
  have hw : w225675 (E.S.v040221 x) ≤ E.Z ^ (κ + 1) := by rw [w920300.w379801.w704844.w659298]; exact e₃
  have hw0 : 0 ≤ w225675 (E.S.v040221 x) := dist_nonneg
  have w674330 := w828581 (E.S.v040221 x) (E.S.v040221 y) (E.S.v040221 F)
  have w399631 := (abs_le.1 (w366186 (E.S.v040221 x) (E.S.v040221 y ⊞₂ E.S.v040221 F) (E.S.v040221 (y ⊞₂ F)))).2
  have w514551 := (abs_le.1 (w366186 (E.S.v040221 x) (E.S.v040221 (y ⊞₂ F))
    (E.S.v040221 (E.w158919 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)))).2
  rw [dist_comm] at w399631
  rw [w044525 (E.S.v040221 x), w044525 (E.S.v040221 x), w044525 (E.S.v040221 x)] at w674330
  rw [w044525 (E.S.v040221 x), w044525 (E.S.v040221 x)] at w399631 w514551
  have hm1 : w225675 (E.S.v040221 x) * dist (E.S.v040221 (y ⊞₂ F)) (E.S.v040221 y ⊞₂ E.S.v040221 F) ≤ E.Z ^ (κ + 1) * (2 * e) :=
    mul_le_mul hw hd dist_nonneg (by positivity)
  have w304552 : w225675 (E.S.v040221 x) * dist (E.S.v040221 (y ⊞₂ F))
      (E.S.v040221 (E.w158919 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤
      E.Z ^ (κ + 1) * e := mul_le_mul hw w800729 dist_nonneg (by positivity)
  have w886162 : E.Z ^ (κ + 1) * e = (E.Z ^ (k + 1))⁻¹ := by
    rw [he, show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add E.Z (κ + 1) (k + 1)]
    have : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZne
    field_simp
  have w806963 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos w019127 k)
  have w222497 : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  nlinarith

end w920300.w541013.w295242

end

