module

public import P.M19417

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w181844
open w903466

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : v037641 s n C₀ p) {T : v298554 W n s.lam s.v066965} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q]
  [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (w131897 → ZMod q) → W.M.F}
  (hS : w681938 T j δ yo) (hP : w949109 T s j δ q' yo)
  (w104601 : ∀ Y : w131897 → ZMod q', w369767 Y →
    ∃ E : w131897 → ZMod (p ^ n), w369767 E ∧ v780494 (fun ω => E ω ≠ w398963 _ (w136914 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)

omit [NeZero p] in
private theorem w842547 {Γ Δ : Type} {Z : w131897 → Γ} {Z' : w131897 → Δ} (hi : Indep Z Z') {x y y' : W.M.F}
    (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y) (hy' : v050344 Z' y') :
    (y ⊞₂ x) ⊞₂ y' = y ⊞₂ (x ⊞₂ y') := by
  rw [w661912 y x, ← (w408906 hi hN hx hy hy').2, w867783 hi hN hx hy hy']

include h hq hS hP w104601
theorem w178891 {Δ : Type} {X₁ : w131897 → ZMod q} {A : w131897 → Δ} {Z : w131897 → ℤ} (hX : w369767 X₁)
    (hi : Indep X₁ A) (w512847 : w704569 Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m)
    (w125084 : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : w131897 → ZMod q) (E : w131897 → ZMod (p ^ n)), w369767 X ∧ w369767 E ∧ Indep X (v908891 E A) ∧
      Indep E (v908891 X₁ A) ∧
      dist (yo (v156606 X₁ fun ω => p * Z ω) ⊞₂ w999028 s.v066965 s.lam • T.G j (v156606 E Z))
        (yo X ⊞₂ w999028 s.v066965 s.lam • T.G j (v156606 E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ w999028 s.v066965 s.lam • T.G j E) (yo X ⊞₂ w999028 s.v066965 s.lam • T.G j E) ≤ δ := by
  obtain ⟨⟨s0, w407511⟩, ⟨-, w886459⟩, ⟨-, w624511⟩⟩ := And.intro (h.v467792 4) (And.intro (h.v467792 3) (h.v467792 2))
  obtain ⟨Y, w292639, iY⟩ := w264918 (ZMod q') (hi.1.v908891 hi.2.1)
  obtain ⟨E₀, w472889, w636585⟩ := w104601 Y w292639
  obtain ⟨E, w087680, w041805, hE⟩ := w477446 iY (V := w398963 (p ^ n) (w136914 Y)) (by w539688) w472889
  have w450925 : Indep Y A := w838602 (w667195 w041805 (w240671 X₁ A)) (w240671 E Y)
  have w001700 : Indep E (v908891 X₁ A) := w838602 w041805 (w918754 E Y)
  have w387513 : w704569 (v156606 Y Z) (v908891 (v908891 E Y) A) := fun ω ω' e => by
    have e1 : Y ω = Y ω' := congrArg (fun x => x.1.2) e
    simp only [v156606, e1, w512847 ω ω' (congrArg Prod.snd e)]
  set X := v156606 X₁ fun ω => -(p * w136914 Y ω) with hX'
  obtain ⟨w275999, iX⟩ := w447101 (V := fun ω => -(p * w136914 Y ω)) hX
    (w257808 (w667195 w041805 (w810160 (w240671 _ _) (w918754 _ _))) hi.symm) (by w539688)
  have wrap := w401992 w292639 (w667195 w450925 w512847) hm
  have w740315 : w648824 s (v156606 E Z) (w136914 (v156606 Y Z)) := by
    refine ⟨(w447101 w087680 (w667195 w001700 (w240671 X₁ A)) w512847).1,
      (w268309 (hE.trans w636585) wrap fun ω hB hC => ?_).trans (by linarith)⟩
    simp only [not_not] at hB hC ⊢
    rw [show v156606 E Z ω = E ω + (Z ω : ZMod (p ^ n)) from rfl, hB,
      show w398963 (p ^ n) (w136914 (v156606 Y Z)) ω = ((w136914 (v156606 Y Z) ω : ℤ) : ZMod (p ^ n)) from rfl, hC]
    simp [w398963]
  have u1 := (w447101 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [w512847 ω ω' e]).1
  have w780697 := (w447101 (V := fun ω => p * w136914 (v156606 Y Z) ω) w275999 (w667195 iX w387513)
    fun ω ω' e => by simp only [w136914, e]).1
  have w962180 := w305471 h.w179413 hq hS.eqv hS.up u1 w780697 <| (w344807 fun ω w713276 hC => w713276 (by
    simp only [v156606]; rw [hC]; push_cast; ring)).trans (wrap.trans (by linarith))
  refine ⟨X, E, w275999, w087680, w667195 iX (w810160 (w161581 (w918754 E Y) (w918754 _ A))
    (w240671 _ A)), w001700, ((dist_triangle _ _ _).trans
    (add_le_add ((w834225 _ _ _).trans w962180)
    (hP X _ _ (w291054 w275999 (w447101 w292639 w450925 w512847).1 (w667195 iX w387513)) w740315))).trans ?_, ?_⟩
  · linarith [h.w241360 h.w892923.2]
  · have k := hP X Y E (w291054 w275999 w292639 (w667195 iX (w161581 (w240671 E Y)
      (w918754 _ A)))) ⟨w087680, (hE.trans w636585).trans (by linarith)⟩
    rwa [show (v156606 X fun ω => p * w136914 Y ω) = X₁ by
      funext ω; simp only [hX', v156606]; push_cast; ring] at k

include hj
theorem w570740 {m : ℝ} (w125084 : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : w131897 → ZMod q} {V : w131897 → ℤ}
    (hX : w369767 X₁) (hi : Indep X₁ V) (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) :
    dist (yo (v156606 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : ∀ ω, (p : ℤ) ∣ V ω := fun ω => (dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1
  obtain ⟨X, E, w275999, w087680, -, w680519, h1, h2⟩ := w178891 h hq hS hP w104601 (Z := fun ω => V ω / p) hX hi
    (fun ω ω' e => by simp only [e])
    (fun ω => le_trans (by exact_mod_cast Int.abs_ediv_le_abs _ _) (hV ω).2) w125084
  have w143549 := (w447101 (V := fun ω => V ω / p) w087680 (w667195 w680519 (w240671 X₁ V))
    fun ω ω' e => by simp only [e]).1
  have w659517 : T.G j (v156606 E fun ω => V ω / p) = T.G j E := T.w145197 j hj.le _ _ w143549 w087680 fun ω => by
    obtain ⟨k, hk⟩ := (hV ω).1
    refine ⟨(k : ZMod (p ^ n)), ?_⟩
    rw [show v156606 E (fun ω => V ω / p) ω - E ω = ((V ω / p : ℤ) : ZMod (p ^ n)) by simp [v156606], hk,
      show (p : ℤ) ^ (j + 1) * k = p * (p ^ j * k) by ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]
    push_cast
    ring
  rw [congrArg (v156606 X₁) (funext fun ω => Int.mul_ediv_cancel' (hp ω)), w659517] at h1
  have w228972 := T.w907751 j hj.le
  rw [← (w408906 w680519 ((w228972.w252960 E w087680).smul _) (w630077 w228972.eqv w087680 (w656511 _) _)
    ((hS.eqv.v062926 (w447101 hX hi (w656511 V)).1).mono (by w539688))
    ((hS.eqv.v062926 hX).mono (w918754 _ _))).1, w661912 _ (yo (v156606 X₁ V)), w661912 _ (yo X₁)]
  exact ((dist_triangle_right _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

theorem w864302 (w125084 : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : w131897 → ZMod q}
    {E' : w131897 → ZMod (p ^ n)} (hu : w369767 (v908891 X₁ E')) :
    dist (yo (v156606 X₁ fun ω => -(p * w136914 E' ω)) ⊞₂ w999028 s.v066965 s.lam • T.G j E')
      (yo X₁ ⊞₂ w999028 s.v066965 s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨w587721, w143549, w396554⟩ := w250976.1 hu
  obtain ⟨X, E, w275999, w087680, iX, w680519, h1, h2⟩ := w178891 h hq hS hP w104601 (Z := fun ω => -w136914 E' ω) w587721
    w396554 (by w539688) (fun ω => by simpa using w564940 E' ω) w125084
  simp only [mul_neg] at h1
  set D := v156606 E fun ω => -w136914 E' ω with hD
  have w228972 := T.w907751 j hj.le
  have w951392 := w447101 (V := fun ω => -w136914 E' ω) w087680 w680519 (by w539688)
  have w453176 : Indep D (v908891 X E') :=
    w257808 (w667195 iX (by rw [hD]; w539688)) (w667195 w951392.2 (w240671 _ _)).symm
  have w098130 : Indep E (v908891 X E') :=
    w257808 (w667195 iX (by w539688)) (w667195 w680519 (w240671 X₁ E')).symm
  have w652317 := (w228972.w252960 E w087680).smul (w999028 s.v066965 s.lam)
  have w354734 := (w228972.w252960 D w951392.1).smul (w999028 s.v066965 s.lam)
  have w864189 := w630077 w228972.eqv w087680 (w656511 _) (w999028 s.v066965 s.lam)
  have w900527 := w630077 w228972.eqv w951392.1 (w656511 _) (w999028 s.v066965 s.lam)
  have f1 := (w630077 w228972.eqv w143549 (w656511 _) (w999028 s.v066965 s.lam)).mono (w240671 X₁ E')
  have f2 := (w630077 w228972.eqv w143549 (w656511 _) (w999028 s.v066965 s.lam)).mono (w240671 X E')
  have fa := (hS.eqv.v062926 (w447101 (V := fun ω => -(p * w136914 E' ω)) w587721 w396554 (by w539688)).1).mono
    (by w539688 : w704569 (v156606 X₁ fun ω => -(p * w136914 E' ω)) (v908891 X₁ E'))
  have fb := (hS.eqv.v062926 w275999).mono (w918754 X E')
  have w249014 := (hS.eqv.v062926 w587721).mono (w918754 X₁ E')
  have fl : w999028 s.v066965 s.lam • T.G j D ⊞₂ w999028 s.v066965 s.lam • T.G j E' =
      w999028 s.v066965 s.lam • T.G j E ⊞₂ w999028 s.v066965 s.lam • T.G j E' := by
    rw [← w658576, ← w658576,
      ← T.w375785 j hj.le D E' (w291054 w951392.1 w143549 (w667195 w951392.2 (w240671 _ _)))]
    congr 3
    funext ω
    simp [hD, v156606, w009770]
  have w456038 := w834225 (yo (v156606 X₁ fun ω => -(p * w136914 E' ω)) ⊞₂ w999028 s.v066965 s.lam • T.G j D)
    (yo X ⊞₂ w999028 s.v066965 s.lam • T.G j D) (w999028 s.v066965 s.lam • T.G j E')
  rw [w842547 w951392.2 w354734 w900527 fa f1, w842547 w453176 w354734 w900527 fb f2, fl] at w456038
  have w475049 := w834225 (yo X₁ ⊞₂ w999028 s.v066965 s.lam • T.G j E)
    (yo X ⊞₂ w999028 s.v066965 s.lam • T.G j E) (w999028 s.v066965 s.lam • T.G j E')
  rw [w842547 w680519 w652317 w864189 w249014 f1, w842547 w098130 w652317 w864189 fb f2] at w475049
  rw [← (w408906 w680519 w652317 w864189 (w005887 fa f1) (w005887 w249014 f1)).1, w867783 w680519 w652317 w864189 fa f1,
    w867783 w680519 w652317 w864189 w249014 f1]
  exact ((dist_triangle_right _ _ _).trans (add_le_add (w456038.trans h1) (w475049.trans h2))).trans
    (by linarith)

end w357961.w080701.w181844
