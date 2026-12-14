module

public import P.M48366
public import P.M08298
public import P.M15472
public import P.M73642
public import P.M30703
public import P.M85948
import P.M80661
import P.M26407
import P.M62551
import P.M88747
import P.M30734
import P.M50030
import P.M31879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w185988

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w403318 {T v N : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (w961853 : 0 ≤ v) (w595136 : 0 ≤ N)
    (hN : N ^ 2 ≤ T ^ (1 / 1000 : ℝ) + 1 / T)
    (w573381 : v ^ 2 ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) * (v + T ^ (-((1 / 3 : ℝ) ^ 2))) +
      N * T ^ (-((1 / 3 : ℝ) ^ 2))) :
    v ≤ T ^ (-(1 / 20 : ℝ)) := by
  have w646359 : (19 : ℝ) ^ (100 : ℕ) ≤ T :=
    ((show (19 : ℝ) ^ (100 : ℕ) ≤ 10 ^ (200 : ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  have w164070 : (19 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : ((19 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) w646359 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  clear w646359
  have w347896 : T ^ (1 / 100 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2)) ≤ T ^ (-(1 / 20 : ℝ)) := by
    rw [← Real.rpow_add w404670]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w616068 : T ^ (1 / 100 : ℝ) * (T ^ (1 / 1000 : ℝ) * T ^ (-((1 / 3 : ℝ) ^ 2))) ≤
      (T ^ (-(1 / 20 : ℝ))) ^ 2 := by
    rw [show (T ^ (-(1 / 20 : ℝ))) ^ 2 = T ^ (-(1 / 10 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num]
    rw [← Real.rpow_add w404670, ← Real.rpow_add w404670]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  set e := T ^ (-((1 / 3 : ℝ) ^ 2)) with he
  set t := T ^ (-(1 / 20 : ℝ)) with ht
  set P := T ^ (1 / 1000 : ℝ) with hP
  set κ := T ^ (1 / 100 : ℝ) with hκ
  have he0 : 0 ≤ e := by positivity
  have w846707 : 0 ≤ t := by positivity
  have hP1 : 1 ≤ P := Real.one_le_rpow w857782 (by norm_num)
  have he1 : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w836543 : 1 / T ≤ 1 := by rw [div_le_one w404670]; exact w857782
  have w003307 : N ≤ P + 1 := by nlinarith
  have w276073 : 0 ≤ P * e := by positivity
  have w813063 : 19 * e ≤ t := le_trans (mul_le_mul_of_nonneg_right w164070 he0) w347896
  have w911673 : 19 * (P * e) ≤ t ^ 2 := le_trans (mul_le_mul_of_nonneg_right w164070 w276073) w616068
  have hNe : N * e ≤ (P + 1) * e := mul_le_mul_of_nonneg_right w003307 he0
  have hee : e * e ≤ P * e := mul_le_mul_of_nonneg_right (he1.trans hP1) he0
  have w717936 : e ≤ P * e := le_mul_of_one_le_left he0 hP1
  have w000881 : e * v ≤ t / 19 * v := mul_le_mul_of_nonneg_right (by linarith) w961853
  have hv' : v ^ 2 ≤ t / 19 * v + 3 * t ^ 2 / 19 := by nlinarith
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < (v - t) * (v + 18 * t / 19) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem w784891 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q']
    [NeZero Q] [NeZero Q₂] {b : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, w841544 sc → θ ≤ 1 → (∀ m μ, b m μ ≤ θ) → q' ∣ q →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.w514595 sc Q b) → Nonempty (w.w514595 sc Q₂ b) → (∃ ζ' : w551197 w sc q' b, w464626 ζ') →
    ∀ {w154145 : w551197 w sc q b}, w464626 w154145 → ∀ X : w131897 → ZMod q, w369767 X →
      w225675 ((w145985 θ w154145.tow889322).Y X) ≤ sc.T ^ (-(1 / 20 : ℝ)) := by
  refine ⟨4, ?_⟩
  intro w sc q q' Q Q₂ _ _ _ _ b θ hT hθ w900736 _hdvd hq' hQ w869645 hQ₂ w435889 ⟨J⟩ ⟨J₂⟩ ⟨ζ', hζ'⟩ w154145 w543378 X hX
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he0 : 0 ≤ v670591 sc 2 := Real.rpow_nonneg (by linarith) _
  obtain ⟨X', w827978⟩ := w920300.w541013.w200861.w009327 (Θ := ZMod q') X hX
  have w466215 : w369767 (v908891 X X') := w827978
  obtain ⟨Z, w512847⟩ : ∃ Z : w131897 → ZMod q, Z = fun o => X o - (((X' o).val : ℕ) : ZMod q) := ⟨_, rfl⟩
  have w133081 : w369767 (v908891 Z X') := by
    convert w369767.w153800 w466215 (fun d : ZMod q' => -(((d.val : ℕ)) : ZMod q)) using 2
    rw [w512847]
    funext o
    simp [sub_eq_add_neg]
  have w336062 : w369767 Z := w133081.v206528
  have w244651 : w369767 X' := w133081.snd
  have w686274 : w357961.w080701.Indep Z X' := w133081.v255836
  have w154342 : w357961.w080701.Indep X X' := w466215.v255836
  have hXZ : (fun o => Z o + (((X' o).val : ℕ) : ZMod q)) = X := by
    funext o
    simp [w512847]
  have w800729 : v156606 Z ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ X') = X := by
    funext o
    simp [v156606, w512847]
  have w402867 : (q' : ℝ) ≤ q :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)).trans hq'
  have w071167 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ w857782)).trans hQ
  have w944487 : (0 : ℝ) < q' := Nat.cast_pos.2 (NeZero.pos q')
  have hH : H X' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [w244651.H, ZMod.card]
    exact (Real.log_le_log w944487 (w402867.trans w071167)).trans w869645
  have hκ : ∀ d : ZMod q', |(((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) d : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro d
    have hd : (d.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans hq'
  have hfX : v050344 X (w154145.Y X) := w154145.fix X hX
  have w085801 : v050344 Z (w154145.Y Z) := w154145.fix Z w336062
  have w026812 : v050344 X' (θ • w851296 w.A.tow058570 X') := (w140289 X').1.smul θ _ (w866599 w244651.1)
  have hfst : ∀ {Γ Δ : Type} (E : w131897 → Γ) (E' : w131897 → Δ), w704569 E (v908891 E E') :=
    fun E E' ω ω' h => congrArg Prod.fst h
  have hsnd : ∀ {Γ Δ : Type} (E : w131897 → Γ) (E' : w131897 → Δ), w704569 E' (v908891 E E') :=
    fun E E' ω ω' h => congrArg Prod.snd h
  have w891232 : w406324 (w154145.Y X ⊞₂ θ • w851296 w.A.tow058570 X') :=
    v050344.w982659 ((w140289 (v908891 X X')).1.box _ (hfX.mono (hfst X X')) _ (w026812.mono (hsnd X X'))) w466215.1
  have w903783 : w406324 (w154145.Y Z ⊞₂ θ • w851296 w.A.tow058570 X') :=
    v050344.w982659 ((w140289 (v908891 Z X')).1.box _ (w085801.mono (hfst Z X')) _ (w026812.mono (hsnd Z X'))) w133081.1
  have h1 := w293269 (ζ := w154145) (θ := θ) w900736 hθ hQ w869645 hT J hQ₂ w435889 J₂ w543378 w244651.1 w244651 hH w336062 w686274
    (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) hκ
  rw [w800729] at h1
  have w562137 : v036057 w.A.tow058570 θ (w154145.Y X ⊞₂ θ • w851296 w.A.tow058570 X') =
      v036057 w.A.tow058570 θ (w154145.Y X) := by
    rw [w661912, w051627 w244651 w154342.symm hfX le_rfl, tsub_self, w903466.v720974, w661912, w903466.w360789]
  have w230147 : v036057 w.A.tow058570 θ (w154145.Y Z ⊞₂ θ • w851296 w.A.tow058570 X') =
      v036057 w.A.tow058570 θ (w154145.Y Z) := by
    rw [w661912, w051627 w244651 w686274.symm w085801 le_rfl, tsub_self, w903466.v720974, w661912, w903466.w360789]
  have w110546 : dist (v036057 w.A.tow058570 θ (w154145.Y X)) (v036057 w.A.tow058570 θ (w154145.Y Z)) ≤ v670591 sc 2 := by
    have h := w538842 w891232 w903783 θ
    rw [w562137, w230147] at h
    exact h.trans h1
  have hfu : v050344 Z (v036057 w.A.tow058570 θ (w154145.Y Z)) := w250583 w336062.1 w085801 θ
  have hcell := w686576 (ζ := w154145) (ζ' := ζ') hq' hQ w869645 hT J w543378 hζ' w133081
  rw [hXZ] at hcell
  have hind : w530770 (ζ'.Y X' ⊞₂ w851296 w.A.tow058570 Z) (v036057 w.A.tow058570 θ (w154145.Y Z)) =
      w530770 (w851296 w.A.tow058570 Z) (v036057 w.A.tow058570 θ (w154145.Y Z)) :=
    w368836.w627729 w686274.symm (w755866 w.A.prod (ζ'.mean X' w244651)) (ζ'.fix X' w244651)
      (w866599 w336062.1) hfu
  have w046396 := w828581 (v036057 w.A.tow058570 θ (w154145.Y Z)) (w154145.Y X) (w851296 w.A.tow058570 Z)
  rw [w044525 _ (w154145.Y X), w044525 _ (w851296 w.A.tow058570 Z), w044525 _ (w154145.Y X ⊞₂ _)] at w046396
  have w423175 := w097848 (w154145.Y X ⊞₂ w851296 w.A.tow058570 Z) (ζ'.Y X' ⊞₂ w851296 w.A.tow058570 Z)
    (v036057 w.A.tow058570 θ (w154145.Y Z)) 0
  rw [w087532, w087532] at w423175
  have w948946 : 0 ≤ dist (v036057 w.A.tow058570 θ (w154145.Y Z)) 0 := dist_nonneg
  have w304552 := mul_le_mul_of_nonneg_right hcell w948946
  have h2 : w530770 (w154145.Y X) (v036057 w.A.tow058570 θ (w154145.Y Z)) ≤
      v670591 sc 2 * dist (v036057 w.A.tow058570 θ (w154145.Y Z)) 0 := by
    linarith
  obtain ⟨B, hB⟩ := w368836.w763413 hX
  have hfw : v050344 X (v036057 w.A.tow058570 θ (w154145.Y X)) := w250583 hX.1 hfX θ
  have w607536 : w406324 (v036057 w.A.tow058570 θ (w154145.Y X)) := v050344.w982659 hfw hX.1
  have hpc := w304560 (w140289 X).1 (w140289 X).2 (w154145.Y X ⊞₂ θ • B.v480196 w.A.tow058570)
  have w503105 : w530770 (w154145.Y X ⊞₂ θ • B.v480196 w.A.tow058570) (v036057 w.A.tow058570 θ (w154145.Y X)) =
      w225675 (v036057 w.A.tow058570 θ (w154145.Y X)) ^ 2 := by
    rw [w705388 hB hfX θ]
    exact hpc.2.1
  have w825371 : B.v480196 w.A.tow058570 ⊞₂ B.top w.A.tow058570 = 0 := by
    rw [w661912]
    exact w036615.w224517 B
  have hp : w478944 (B.v480196 w.A.tow058570) (B.top w.A.tow058570) (w154145.Y X) := by
    have h := w352282.w044284 (W := w.A.tow058570) (w352282.w576648 hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (w478944.w920465 w825371 hp 0 θ).2
  rw [zero_add, w903466.v720974, w903466.w360789] at hsplit
  have w936847 : 0 ≤ w530770 (w851296 w.A.tow058570 X) (v036057 w.A.tow058570 θ (w154145.Y X)) :=
    w398690 w236607 w291415 hX w607536
  have h3 : w225675 (v036057 w.A.tow058570 θ (w154145.Y X)) ^ 2 ≤ w530770 (w154145.Y X) (v036057 w.A.tow058570 θ (w154145.Y X)) := by
    have hb := w828581 (v036057 w.A.tow058570 θ (w154145.Y X)) (w154145.Y X ⊞₂ θ • B.v480196 w.A.tow058570)
      (θ • B.top w.A.tow058570)
    rw [hsplit, w044525 _ (w154145.Y X ⊞₂ θ • B.v480196 w.A.tow058570), w503105, w044525 _ (θ • B.top w.A.tow058570),
      w126598, w036615.Is.top (W := w.A.tow058570) hB, w044525 _ (w154145.Y X)] at hb
    nlinarith [mul_nonneg θ.coe_nonneg w936847]
  have hq3 := w097848 (w154145.Y X) 0 (v036057 w.A.tow058570 θ (w154145.Y X)) (v036057 w.A.tow058570 θ (w154145.Y Z))
  rw [w468558, w468558] at hq3
  have w631905 : dist (v036057 w.A.tow058570 θ (w154145.Y Z)) 0 ≤
      dist (v036057 w.A.tow058570 θ (w154145.Y X)) (v036057 w.A.tow058570 θ (w154145.Y Z)) +
        dist (v036057 w.A.tow058570 θ (w154145.Y X)) 0 := by
    linarith [dist_triangle (v036057 w.A.tow058570 θ (w154145.Y Z)) (v036057 w.A.tow058570 θ (w154145.Y X)) 0,
      dist_comm (v036057 w.A.tow058570 θ (w154145.Y Z)) (v036057 w.A.tow058570 θ (w154145.Y X))]
  have w595136 : 0 ≤ dist (w154145.Y X) 0 := dist_nonneg
  have hw0 : 0 ≤ dist (v036057 w.A.tow058570 θ (w154145.Y X)) 0 := dist_nonneg
  have w078760 := mul_le_mul_of_nonneg_left w110546 w595136
  have w220255 := mul_le_mul_of_nonneg_left (add_le_add_left w110546 (dist (v036057 w.A.tow058570 θ (w154145.Y X)) 0)) he0
  have w390114 := mul_le_mul_of_nonneg_left w631905 he0
  have w573381 : w225675 (v036057 w.A.tow058570 θ (w154145.Y X)) ^ 2 ≤
      v670591 sc 2 * (w225675 (v036057 w.A.tow058570 θ (w154145.Y X)) + v670591 sc 2) + w225675 (w154145.Y X) * v670591 sc 2 := by
    show dist _ 0 ^ 2 ≤ v670591 sc 2 * (dist _ 0 + v670591 sc 2) + dist (w154145.Y X) 0 * v670591 sc 2
    change w225675 _ ^ 2 ≤ _ at h3
    change dist _ 0 ^ 2 ≤ _ at h3
    linarith
  obtain ⟨Y₀, w896554⟩ := w920300.w541013.w200861.w009327 (Θ := ZMod Q) X hX
  have hg := (w920300.w648824.w740293.w741716 J (w369767.snd (w896554 : w369767 (v908891 X Y₀)))).trans hT.2.1
  have hN : w225675 (w154145.Y X) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) + 1 / sc.T := by
    have := (abs_le.1 (w543378.w803044 X hX)).2
    linarith
  exact w403318 hT.1 (w603083 _) (w603083 _) hN w573381

end w920300.w648824.w185988
