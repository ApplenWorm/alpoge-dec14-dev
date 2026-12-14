module
public import P.M19417
public import P.M50171
public import P.M88361
public import P.M92858

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
variable [w439130.w181769.v080436]
open w903466
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : w439130.w181769.v037641 s n C₀ p)
  {T : v298554 W n s.lam (w439130.w181769.v066965 s)} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (w131897 → ZMod q) → W.M.F} (hS : w681938 T j δ yo)
  (hP : w949109 T s j δ q' yo)
  (w104601 : ∀ Y : w131897 → ZMod q', w369767 Y →
    ∃ E : w131897 → ZMod (p ^ n), w369767 E ∧ v780494 (fun ω => E ω ≠ w398963 _ (w136914 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP w104601
theorem _root_.w439130.w181769.w178891 {Δ : Type} {X₁ : w131897 → ZMod q} {A : w131897 → Δ} {Z : w131897 → ℤ} (hX : w369767 X₁) (hi : Indep X₁ A)
    (w512847 : w704569 Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (w125084 : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : w131897 → ZMod q) (E : w131897 → ZMod (p ^ n)), w369767 X ∧ w369767 E ∧ Indep X (v908891 E A) ∧ Indep E (v908891 X₁ A) ∧
      dist (yo (v156606 X₁ fun ω => p * Z ω) ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j (v156606 E Z))
        (yo X ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j (v156606 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j E) (yo X ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j E) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := w264918 (ZMod q') (hX.1.v908891 hi.2.1)
  obtain ⟨E₀, w636585, w734719⟩ := w104601 Y hY
  obtain ⟨E, hE, w680519, w045724⟩ := w477446 (V := w398963 (p ^ n) (w136914 Y)) iY (by w539688) w636585
  have hat := w045724.trans w734719
  have w396554 : Indep X₁ (v908891 (v908891 E Y) A) := (w680519.v084743 hi).2
  obtain ⟨w275999, iX⟩ := w447101 (V := fun ω => -(p * w136914 Y ω)) hX w396554 (by w539688)
  set X := v156606 X₁ fun ω => -(p * w136914 Y ω) with w836095
  have w450925 : Indep Y A := w667195 iY (w240671 _ _)
  have w001700 : Indep E (v908891 X₁ A) := w838602 w680519 (w918754 _ _)
  obtain ⟨w747335, -⟩ := w447101 hY w450925 w512847
  obtain ⟨w928012, -⟩ := w447101 hE (w667195 w001700 (w240671 _ _)) w512847
  have wrap := (w401992 hY (w667195 w450925 w512847) hm).trans w125084
  obtain ⟨w407511, w886459⟩ := h.v467792 4
  obtain ⟨-, w624511⟩ := h.v467792 3
  have w242566 : w704569 (v156606 Y Z) (v908891 (v908891 E Y) A) := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq] at e
    simp only [v156606, e.1.2, w512847 ω ω' e.2]
  have w071976 : w648824 s (v156606 E Z) (w136914 (v156606 Y Z)) := by
    refine ⟨w928012, (w268309 hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [w398963, not_not] at h₁ h₂ ⊢
    rw [h₂, v156606, h₁, Int.cast_add]
  have w913945 := hP X (v156606 Y Z) (v156606 E Z) (w291054 w275999 w747335 (w667195 iX w242566)) w071976
  have w547837 := hP X Y E (w291054 w275999 hY (w667195 iX (by w539688))) ⟨hE, hat.trans (by linarith)⟩
  have back : (v156606 X fun ω => p * w136914 Y ω) = X₁ := funext fun ω => by simp [w836095, v156606]
  rw [back] at w547837
  refine ⟨X, E, w275999, hE, w667195 iX (by w539688), w001700, ?_, w547837⟩
  have u₁ := (w447101 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [w512847 ω ω' e]).1
  have w188269 := (w447101 (V := fun ω => p * w136914 (v156606 Y Z) ω) w275999 iX fun ω ω' e => by
    simp only [w136914, w242566 ω ω' e]).1
  have up := w305471 h.w179413 hq hS.eqv hS.up u₁ w188269 ((w344807 fun ω w713276 hw => w713276 (by
    simp only [v156606, w836095] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.w241360 h.w892923.2
  have := w834225 (yo (v156606 X₁ fun ω => p * Z ω)) (yo (v156606 X fun ω => p * w136914 (v156606 Y Z) ω))
    (w999028 (w439130.w181769.v066965 s) s.lam • T.G j (v156606 E Z))
  linarith [dist_triangle (yo (v156606 X₁ fun ω => p * Z ω) ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j (v156606 E Z))
    (yo (v156606 X fun ω => p * w136914 (v156606 Y Z) ω) ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j (v156606 E Z))
    (yo X ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j (v156606 E Z))]
include hj
theorem _root_.w439130.w181769.w570740 {m : ℝ} (w125084 : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : w131897 → ZMod q} {V : w131897 → ℤ} (hX : w369767 X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (v156606 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have w118882 : w704569 (fun ω => V ω / p) V := by w539688
  obtain ⟨X, E, -, w087680, -, w680519, d₁, d₀⟩ := w439130.w181769.w178891 h hq hS hP w104601 hX hi w118882 small w125084
  have w118672 : T.G j (v156606 E fun ω => V ω / p) = T.G j E := by
    refine T.w145197 j hj.le _ _ (w447101 w087680 (w667195 w680519 (w240671 _ _)) w118882).1 w087680 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [v156606] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [w118672, div] at d₁
  have w228972 := T.w907751 j hj.le
  have cancel := (w408906 w680519 ((w228972.w252960 E w087680).smul (w999028 (w439130.w181769.v066965 s) s.lam)) (w630077 w228972.eqv w087680 (w656511 _) _)
    ((hS.eqv.v062926 (w447101 hX hi (w656511 V)).1).mono (by w539688)) ((hS.eqv.v062926 hX).mono (w918754 _ _))).1
  rw [← cancel, w661912 _ (yo (v156606 X₁ V)), w661912 _ (yo X₁)]
  linarith [dist_triangle_right (yo (v156606 X₁ V) ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j E) (yo X₁ ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j E)
    (yo X ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j E)]
theorem _root_.w439130.w181769.w864302 (w125084 : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : w131897 → ZMod q} {E' : w131897 → ZMod (p ^ n)}
    (hu : w369767 (v908891 X₁ E')) : dist (yo (v156606 X₁ fun ω => -(p * w136914 E' ω)) ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j E')
      (yo X₁ ⊞₂ w999028 (w439130.w181769.v066965 s) s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨hX, w143549, hi⟩ := w250976.1 hu
  have w118882 : w704569 (fun ω => -w136914 E' ω) E' := by w539688
  obtain ⟨X, E, w275999, w087680, iX, w680519, d₁, d₀⟩ := w439130.w181769.w178891 h hq hS hP w104601 hX hi w118882
    (m := (p : ℝ) ^ n) (fun ω => by simpa using w564940 E' ω) w125084
  simp only [mul_neg] at d₁
  set R := w999028 (w439130.w181769.v066965 s) s.lam
  have w228972 := T.w907751 j hj.le
  have w537415 : Indep E E' := w667195 w680519 (w240671 _ _)
  obtain ⟨uD, w951392⟩ := w447101 w087680 w537415 w118882
  have w043592 : ∀ {L}, w369767 L → w521195 (R • T.G j L) := fun hL => (w228972.w252960 _ hL).smul R
  have w605166 : ∀ {L}, w369767 L → v050344 L (R • T.G j L) := fun hL => w630077 w228972.eqv hL (w656511 _) R
  have flat : R • T.G j (v156606 E fun ω => -w136914 E' ω) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ R • T.G j E' := by
    have := T.w375785 j hj.le _ _ (w291054 uD w143549 w951392)
    rw [show (fun ω => v156606 E (fun ω => -w136914 E' ω) ω + E' ω) = E from funext fun ω => by simp [v156606, w009770]] at this
    rw [← w658576, ← w658576, this]
  have move : ∀ {X₂ : w131897 → ZMod q}, w369767 X₂ → Indep E (v908891 X₂ E') →
      (yo X₂ ⊞₂ R • T.G j (v156606 E fun ω => -w136914 E' ω)) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') ∧
      (yo X₂ ⊞₂ R • T.G j E) ⊞₂ R • T.G j E' = R • T.G j E ⊞₂ (yo X₂ ⊞₂ R • T.G j E') := fun {X₂} w188269 i₂ => by
    have w971534 := (hS.eqv.v062926 w188269).mono (w918754 X₂ E')
    have fb := (w605166 w143549).mono (w240671 X₂ E')
    have i₃ := (w447101 w087680 i₂ (w161581 w118882 (w240671 _ _))).2
    constructor
    · rw [w661912 (yo X₂), ← (w408906 i₃ (w043592 uD) (w605166 uD) w971534 fb).2, w867783 i₃ (w043592 uD) (w605166 uD) w971534 fb, flat,
        w867783 i₂ (w043592 w087680) (w605166 w087680) w971534 fb]
    · rw [w661912 (yo X₂), ← (w408906 i₂ (w043592 w087680) (w605166 w087680) w971534 fb).2]
  have u₁ := (w447101 (V := fun ω => -(p * w136914 E' ω)) hX hi (by w539688)).1
  have i₁ : Indep E (v908891 (v156606 X₁ fun ω => -(p * w136914 E' ω)) E') := w667195 w680519 (by w539688)
  have w512198 : Indep E (v908891 X E') := (iX.v084743 w537415).2
  have e₁ := (w834225 _ _ (R • T.G j E')).trans d₁
  have e₀ := (w834225 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move w275999 w512198).1] at e₁
  rw [(move hX w680519).2, (move w275999 w512198).2] at e₀
  have fb := (w605166 w143549).mono (w240671 X₁ E')
  rw [← (w408906 w680519 (w043592 w087680) (w605166 w087680) (w005887 ((hS.eqv.v062926 u₁).mono (by w539688)) fb)
    (w005887 ((hS.eqv.v062926 hX).mono (w918754 _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end w357961.w080701.w181844
