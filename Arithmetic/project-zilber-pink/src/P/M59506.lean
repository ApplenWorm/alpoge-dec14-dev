import P.M31104

set_option autoImplicit false

noncomputable section
namespace w056784.P
open w810138 w228282 Matrix Complex MvPolynomial
open w299695 (w524132 E w731930 Le)
open w228282.w642562 (w870640 ht w022064 w958879 v019152)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] w299695.E
variable {g r M R : ℕ}

theorem w289478 (G : w486896) (l : w326116) {𝔲 : Sub r} (D : v974137 g r M 𝔲) {p : w300491 (g + r)} (hp : p ∈ w982834 g r) {n N : ℕ}
    (h : D.w632472 (D.v657442 p) n) (hn : n ≤ N) : ∃ 𝔥, w228282.w668408 𝔥 (w228578 (0 : w300491 (0 + 0)) p) ∧ w117227 𝔥 N ∧
      ∀ T ∈ w982834 g r, w228282.w668408 𝔥 (w228578 (0 : w300491 (0 + 0)) T) → T ∈ D.v657442 p := by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : w300491 (g + r) → w300491 (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ w643958 : Lie (g' + r'),
        (∀ T, w228282.w668408 w643958 (β T) ↔ w228282.w668408 𝔥 T) ∧ ∀ N, w117227 𝔥 N → w117227 w643958 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = w573246 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [w573246]
  obtain ⟨𝔥, T₀, w560602, w531508, w142267⟩ := h
  obtain ⟨γ, w747348, T, w583709, rfl⟩ := w142267.le (w884074 _ (w529582 _ hp))
  obtain ⟨𝔨, w462446⟩ := w648601 G γ 𝔥
  obtain ⟨w810668, -, w623347⟩ := w120770 G l (w822929 l w747348) w462446
  obtain ⟨-, w355749, w331617, -⟩ := w623347 T w583709.1
  obtain ⟨w643958, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (w228578 0) (fun T i j => by simp [e, w228578]) 𝔨
  replace w355749 := w355749 (w560602.w784722.1 w583709)
  refine ⟨w643958, (c1 _).2 w355749, c2 _ (w622667 (w810668 _ w531508) hn), fun T' _ h => ?_⟩
  obtain ⟨T', w915672, rfl⟩ := w331617.ge (w355749.w784722.2 ((c1 _).1 h))
  exact w142267.ge ⟨γ, w747348, T', w560602.w898133 (w560602.w784722.1 w583709) ▸ w915672, rfl⟩

theorem w788870 (l : w326116) {𝔲 : Sub r} {D : v974137 g r M 𝔲} (al : D.w851393) {p : w300491 (g + r)} (hp : p ∈ w982834 g r) :
    D.w293545 (D.v657442 p) < (g + r) ^ 2 + 1 := by
  obtain ⟨𝔭, a, b⟩ := (l.w556812 g r).2.1
  have c := w177861 (show w240665 𝔲 p ≤ 𝔭 from fun A h =>
    (a A).2 ((((l.w556812 g r).2.2 p hp).2.2.2.2.2 𝔲 D.symm).1.2.1 A h)) p
  have d := v974137.w090634 l al hp
  rw [(b p hp).2.2, mul_add, mul_one, ← sq] at c
  have := Nat.le_self_pow two_ne_zero (g + r)
  omega

theorem solve {n C Y U X N : ℝ} {c : ℕ} (c0 : 0 < c) (n1 : 1 ≤ n) (C0 : 0 ≤ C) (w314287 : 0 ≤ N) (w279962 : 0 ≤ Y) (hN : N ≤ Y ^ c)
    (h : n ≤ C * N ^ (1 / ((2 * c : ℕ) : ℝ))) (hY : Y ≤ n * (U * X)) : n ≤ C ^ 2 * (U * X) := by
  have z0 : 0 ≤ N ^ (1 / ((2 * c : ℕ) : ℝ)) := Real.rpow_nonneg w314287 _
  have w617143 : (N ^ (1 / ((2 * c : ℕ) : ℝ))) ^ 2 ≤ Y := (pow_le_pow_iff_left₀ (by positivity) w279962 c0.ne').1 (by
    rwa [← pow_mul, one_div, Real.rpow_inv_natCast_pow w314287 (by omega)])
  refine le_of_mul_le_mul_left ?_ (show 0 < n by linarith)
  nlinarith [pow_le_pow_left₀ (by linarith) h 2, mul_le_mul_of_nonneg_left (w617143.trans hY) (sq_nonneg C)]

theorem w576003 (H : w947202) : w385805 := by
  intro w113447 iso w535350 w695730 w593147 w365333 w896067 w158018 g M lv r 𝔲 D R w104601 μ hμ 𝒢 h𝒢 a d t ar p hp w916867 w887069
  classical
  have cl : ∀ s, w576900 g r M s := fun s => by
    induction s with
    | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ s ih => exact v791119 H w113447 iso w535350 w365333 w896067 w158018 lv ih
  obtain ⟨w641148, w202300⟩ := w208754 lv w104601.1
  have w038555 := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  have al := H.alg g M lv r 𝔲 D
  obtain ⟨a1, a2, t0⟩ := w273801 H.h0 ar
  obtain ⟨w617143, -⟩ := v485831 H.h0 (n := 2 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((2 * M ^ 2 : ℕ) : ℂ)) = w882505 M by rw [w882505]; push_cast; rfl] at w617143
  obtain ⟨k, _, w456038, w475049⟩ := a1.elim w617143
  have := w642562.w842983 k w916867
  have fin := (w642562.w295469 k _ (w642562.w471619 k (w022064 (D.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (w642562.w773707 k (w022064 (D.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : v593690 (Sum.elim a (w022064 (D.θ p))) (n * (d * (2 * M ^ 2))) := ⟨_, this, (w642562.w518627
    (fun L c => (H.G.f.w464591 L c).1) k w916867 hn.ge).trans (Nat.mul_le_mul_left n w456038), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (w475049 (.inl i)), w642562.w471619 k _ i]⟩
  have hb := cl _ 𝔲 D R w104601 μ hμ 𝒢 h𝒢 a _ t p hp t0 a2 dg w887069 (w788870 H.l al hp.1)
  obtain ⟨U, hU⟩ : ∃ U, U = E 45 (E (600 * ((g + r) ^ 2 + 1)) R) := ⟨_, rfl⟩
  have lR := w299695.w633640 (600 * ((g + r) ^ 2 + 1)) R
  have w425992 : ∀ {x}, x ≤ E 45 R → x ≤ U := fun h => (h.trans (w299695.w689939 45 lR)).trans_eq hU.symm
  have w175992 := w425992 (w299695.w633640 45 R)
  have w395157 := w641148.mono w175992
  have w780697 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) w395157
  have mU : ((2 * M ^ 2 : ℕ) : ℝ) ≤ U :=
    Nat.cast_le.2 (w425992 (w299695.up (w299695.w938564 w641148 (Le.mono (j := 3) (Le.mul Le.v952775 (Le.pow (Le.v570375 w202300) Le.v952775))))))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * (2 * M ^ 2)) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w353704 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have w468464 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have w590009 : ((n * (d * (2 * M ^ 2)) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have w916073 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * (2 * M ^ 2)))]
  have w824680 : Y ≤ n * (U * (d + t + 2)) := by
    have w747348 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right w747348 (show 0 ≤ t + 2 by linarith)]
  have w040329 : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ w982834 g r, (w022064 (D.θ p') = fun i => σ (w022064 (D.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.w632472 (D.v657442 p') N := fun σ p' m e => by
    have w := w857491 w395157 w916073 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (show E (600 * ((g + r) ^ 2 + 1)) R ≤ U from (w299695.w633640 45 _).trans_eq hU.symm)
    have w247127 := w857491 (y := Y) (e := 1) w395157 w916073 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) w395157)
    obtain ⟨N, w747348, w583709⟩ := w593147 g M w038555 r 𝔲 D R w104601 p' m _ _ (w786984 H.h0 (U := U)
      ((dg.map σ).v376620 le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (w085725 H.h0 σ _).trans_le ((hb i).trans w)) (by positivity) (by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact w425992 (w299695.up (w299695.w938564 w641148 (Le.mono (j := 1) (Le.mul (Le.v570375 w104601.2.1) (Le.v570375 w104601.2.1)))))))
    refine ⟨N, w747348.trans ?_, w583709⟩
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (v952775 w395157 w916073 ?_) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (w425992 le_rfl))
    generalize (U * Y) ^ U = W at w247127 ⊢
    have w187560 : W ≤ U * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right w780697 (show 0 ≤ U * W by linarith)]
  have ch : ∀ ξ ∈ w642562.w773707 k (w022064 (D.θ p)), ∃ p', w022064 (D.θ p') = ξ ∧ D.w293545 (D.v657442 p') = D.w293545 (D.v657442 p) ∧
      p' ∈ v996760 (w982834 g r) D.θ 𝒢 a ∧ ¬ D.v383889 (v996760 (w982834 g r) D.θ 𝒢 a) p' ∧
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.w632472 (D.v657442 p') N := by
    rintro _ ⟨σ, x, rfl⟩
    have s2 : σ (w882505 M) = w882505 M := x _ (w475049 (.inr ()))
    obtain ⟨p', c, -⟩ := al.1.w670872 σ s2 p hp.1
    obtain ⟨w630743, w367541, w030712, w437510⟩ := w677173 H.G al h𝒢 (fun i => x _ (w475049 (.inl i))) s2 c hp w887069
    exact ⟨p', w437510, w630743, w367541, w030712, w040329 σ p' w367541.1 w437510⟩
  choose! f f1 f2 w207706 w816711 w337210 using ch
  have c0 : 0 < E 1 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (w395157.E 1)) (lt_of_lt_of_le (by norm_num) w395157)
  have c1 : 2 * (E 1 U * U) ≤ E 2 U :=
    w299695.v791119 w395157 (Le.mono (j := 2) (Le.mul Le.v952775 (Le.mul (Le.v570375 le_rfl) (Le.v570375 (w299695.w633640 1 U)))))
  have w253539 : 1 ≤ Y ^ (E 1 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ E 30 (E 2 U) * (⌊Y ^ (E 1 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 1 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := w695730 g M w038555 r 𝔲 D _ (w084988 w104601 (w299695.w718892 2 w175992)) 0 0 _ _ (Nat.zero_le _) (Nat.zero_le _) (by omega) c1
      (w731071 _ _ h𝒢 (w299695.w718892 2 w175992) (a := a) (K := ⊤) fun _ => trivial) 0 ⟨isSymm_zero, Subsingleton.elim (α := w300491 0) _ _,
        (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ (D.w293545 (D.v657442 p))
      ⌊Y ^ (E 1 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, w747348, w583709⟩ := w337210 ξ x
        exact ⟨w207706 ξ x, f2 ξ x, w289478 H.G H.l D (w207706 ξ x).1 w583709 (Nat.le_floor w747348)⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨w005195, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((w175206 e).symm.trans
          (f1 w005195 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x w005195 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 w005195 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact w816711 ξ (fin.mem_toFinset.1 x) j
  have w333840 := solve c0 w353704 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key w824680
  obtain ⟨N, w747348, w583709⟩ := w040329 (RingEquiv.refl ℂ) p hp.1 rfl
  have w626083 := w395157.E 33
  have c2 : ((E 30 (E 2 U) : ℕ) : ℝ) * U ≤ E 33 U := by
    rw [w299695.w579519]
    exact_mod_cast w299695.v791119 w395157 (Le.mono (j := 1) (Le.mul (Le.v570375 le_rfl) (Le.v570375 (w299695.w633640 32 U))))
  have w915672 : Y ≤ (E 33 U * (d + t + 2)) ^ 2 := (w824680.trans (mul_le_mul_of_nonneg_right w333840 (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (w351694 w626083 w468464 ?_).trans (pow_le_pow_right₀ (by linarith) ?_), w583709⟩
  · refine ((w747348.trans (pow_le_pow_left₀ (by linarith) w915672 _)).trans ((pow_mul _ _ _).ge.trans
      (w857491 w626083 w468464 (by positivity) le_rfl (w299695.up c1)))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) w626083)
  · simp only [hU, w299695.w579519]
    exact w299695.w848451 (by omega) R

end w056784.P
