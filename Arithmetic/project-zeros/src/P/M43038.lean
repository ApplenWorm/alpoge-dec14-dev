module
public import P.M58192
public import P.M42036
public import P.M93060
public import P.M19347
public import P.M50574

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w387129

theorem w872657 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (t : Finset σ)
    (f : σ → X) (z : X) : ∑ q ∈ t, w530770 (f q) z ≤ w530770 (w381257 t f) z := by
  have key : ∀ l : List σ, (l.map fun q => w530770 (f q) z).sum ≤ w530770 ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := w828581 z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [w044525 z (f q), w044525 z, w044525 z] at h
      linarith
  have e : ∑ q ∈ t, w530770 (f q) z = (t.toList.map fun q => w530770 (f q) z).sum := by
    exact (Finset.sum_map_toList t _).symm
  rw [e]
  exact key t.toList

theorem w673995 (E : w541013 L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ}
    [∀ i, NeZero (q i)] (X : ∀ i, w131897 → w778835 E.w.D (q i)) (h : E.w295295 X) (i : ν) : w369767 (X i) :=
  w357961.w080701.w369767.comp h (f := fun x : (∀ j, w778835 E.w.D (q j)) => x i)
    (w357961.w080701.w904530 (Pi.evalAddMonoidHom (fun j => w778835 E.w.D (q j)) i) (Function.surjective_eval i))

theorem w748420 (E : w541013 L) (k κ : ℕ) (hE : E.v364617 (k + 2 * κ + 2)) :
    E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ 1 := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have he0 := E.sc.w126749
  have hZT : E.Z ≤ E.sc.T := by
    have h1 : E.Z ≤ E.Z ^ (k + 2 * κ + 2) := le_self_pow₀ (by linarith) (by omega)
    exact le_trans h1 hE.2.1
  have h1 : E.Z ^ (k + 2 * κ) ≤ E.sc.T ^ (k + 2 * κ) := pow_le_pow_left₀ (by linarith) hZT _
  have h2 : E.sc.T ^ (k + 2 * κ + 2) ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ (by linarith) hE.1
  have h3 : E.sc.e * E.sc.T ^ E.w229224 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 2 * κ) := by gcongr
    _ = E.sc.e * E.sc.T ^ (k + 2 * κ + 2) := by ring
    _ ≤ E.sc.e * E.sc.T ^ E.w229224 := by gcongr
    _ ≤ 1 := h3

theorem w042788 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → w354910 L)
      (b : ι' → w354910 L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (Y : ∀ j, w131897 → w778835 E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      (∀ j, E.w323743 m (b j) (q' j)) → E.w295295 X → E.w295295 Y →
      -(E.Z ^ k)⁻¹ ≤ w530770 (E.w158919 a q X) (E.w158919 b q' Y) := by
  intro κ k
  refine ⟨k + 2 * κ + 2, ?_⟩
  intro E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa w172889 hX hY
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have hg : ∀ i j, -(E.sc.e * E.sc.T ^ 2) ≤ w530770 (E.ℛ.w293067 (a i) (q i) (X i)) (E.ℛ.w293067 (b j) (q' j) (Y j)) := by
    intro i j
    have w630299 : w733139 E.w E.sc E.w229224 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.w654594, E.w989337, (hFa i).2.2.2.1⟩
    have w802162 : w733139 E.w E.sc E.w229224 E.B m (b j) :=
      ⟨(w172889 j).1, (w172889 j).2.1, E.g, E.w654594, E.w989337, (w172889 j).2.2.2.1⟩
    exact w920300.v476373.w389633 E.ℛ hc1 w630299 w802162 (hFa i).2.2.2.2 (w172889 j).2.2.2.2
      (w673995 E X hX i) (w673995 E Y hY j)
  have w908846 : ∀ i, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      w530770 (E.ℛ.w293067 (a i) (q i) (X i)) (E.w158919 b q' Y) := by
    intro i
    have h := w872657 Finset.univ (fun j => E.ℛ.w293067 (b j) (q' j) (Y j)) (E.ℛ.w293067 (a i) (q i) (X i))
    have hs : ∑ _j : ι', -(E.sc.e * E.sc.T ^ 2) ≤
        ∑ j : ι', w530770 (E.ℛ.w293067 (b j) (q' j) (Y j)) (E.ℛ.w293067 (a i) (q i) (X i)) :=
      Finset.sum_le_sum fun j _ => by rw [w044525]; exact hg i j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [w044525]
    show _ ≤ w530770 (w381257 Finset.univ fun j => E.ℛ.w293067 (b j) (q' j) (Y j)) _
    linarith
  have w264725 : -((Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
      w530770 (E.w158919 a q X) (E.w158919 b q' Y) := by
    have h := w872657 Finset.univ (fun i => E.ℛ.w293067 (a i) (q i) (X i)) (E.w158919 b q' Y)
    have hs : ∑ _i : ι, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        ∑ i : ι, w530770 (E.ℛ.w293067 (a i) (q i) (X i)) (E.w158919 b q' Y) :=
      Finset.sum_le_sum fun i _ => w908846 i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    show _ ≤ w530770 (w381257 Finset.univ fun i => E.ℛ.w293067 (a i) (q i) (X i)) _
    linarith
  have w740289 := w748420 E k κ hE
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.w126749; positivity
  have w806963 : 0 < E.Z ^ k := by positivity
  have hcc : (Fintype.card ι : ℝ) * (Fintype.card ι' : ℝ) ≤ E.Z ^ κ * E.Z ^ κ :=
    mul_le_mul hι hι' (by positivity) (by positivity)
  have w036682 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcc hε0
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right w740289 w806963.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

theorem w125329 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → w354910 L)
      (b : ι' → w354910 L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (Y : ∀ j, w131897 → w778835 E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      (∀ j, E.w323743 m (b j) (q' j)) → E.w295295 X → E.w295295 Y →
      -(E.Z ^ k)⁻¹ ≤ w530770 (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 (E.w158919 b q' Y)) := by
  intro κ k
  obtain ⟨c, h⟩ := w042788 (L := L) κ k
  refine ⟨c, fun E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa w172889 hX hY => ?_⟩
  have h1 := h E hE m a b q q' X Y hι hι' hFa w172889 hX hY
  have h2 := w883580.Field.w507421.w191662 E.S.res (E.w158919 a q X) (E.w158919 b q' Y)
  exact le_trans h1 h2

theorem w623510 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem w124423 {X : Type*} [MetricSpace X] [w903466 X] {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    w530770 x y - δ * (w225675 x + 2 * w225675 y + δ) ≤ w530770 x y' := by
  have hn : |w225675 y - w225675 y'| ≤ δ := by
    unfold w225675; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ w225675 x := dist_nonneg
  have hy : 0 ≤ w225675 y := dist_nonneg
  have h1 := w623510 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := w623510 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ w225675 x + w225675 y := by
    unfold w225675; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (w225675 x + w225675 y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold w530770
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold w225675 at e1 e2 ⊢
  nlinarith [e1, e2]

end w387129

end w920300.w541013

end
