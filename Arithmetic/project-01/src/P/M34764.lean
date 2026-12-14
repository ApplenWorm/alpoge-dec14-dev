import P.M60607
import P.M86570
import P.M55648

namespace w595962.v240081

open w242173.K w123946 Matrix w807688 CategoryTheory AlgebraicGeometry w544855

namespace w166705

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {m g k : ℕ} {c : w874488 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))} (Z : w890608 c u k)

def v724479 (c : w874488 A.X (Fin m)) : w123946.v209447 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem w787948 (a : V (Fin g)) : ∃ i, Z.form i a ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.w817967 a
  exact ⟨j, hj.ne_zero⟩

theorem w445166 {σ : RingAut ℂ} {x x' : V (Fin g)} (h : Z.w492574 σ x x') :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, σ (Z.form i x) = w * Z.form i x' := by
  have hx : (v724479 c).w588642 (w756521 (σ : ℂ →+* ℂ) ≫ (Z.cover x).v207258) fun i => σ (Z.form i x) :=
    w123946.v209447.w588642.map (v724479 c) (σ : ℂ →+* ℂ) (Z.w817967 x)
  rw [← h] at hx
  obtain ⟨w, hw⟩ := (w123946.v209447.w588642.smul (v724479 c) (Z.w817967 x')).1 hx
  exact ⟨w, w.ne_zero, fun i => congrFun hw i⟩

theorem w685925 {σ : w807688.v050344 (e '' K)} {x x' : V (Fin g)} {w : ℂ} (w₀ : w ≠ 0)
    (h : ∀ i, σ.1 (Z.form i x) = w * Z.form i x') : Z.w492574 σ.1 x x' := by
  have fix : (σ.1 : ℂ →+* ℂ).comp (e.comp (algebraMap K w340002)) = e.comp (algebraMap K w340002) :=
    RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
  set Q := w300491.map A (σ.1 : ℂ →+* ℂ) fix (Z.cover x)
  have hQ : Q.v207258 = w756521 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover x).v207258 := rfl
  have h₁ : (v724479 c).w588642 Q.v207258 fun i => σ.1 (Z.form i x) :=
    hQ ▸ w123946.v209447.w588642.map (v724479 c) (σ.1 : ℂ →+* ℂ) (Z.w817967 x)
  have h₂ : (v724479 c).w588642 Q.v207258 (Z.form · x') :=
    (w123946.v209447.w588642.smul (v724479 c) h₁).2 ⟨(Units.mk0 w w₀)⁻¹, funext fun i => by
      simp [h i, Units.smul_def, w₀]⟩
  have e₁ : Q.hom = (Z.cover x').hom := w123946.v209447.w588642.ext (v724479 c) h₂ (Z.w817967 x')
  show (Z.cover x').v207258 = _
  rw [← hQ]
  exact (congrArg (fun P => P.left) e₁).symm

theorem w233674 (s : ℝ) : ex ((((2 ^ 2 : ℕ) : ℝ) : ℂ) * (s : ℂ)) = ex (s : ℂ) ^ 4 := by
  simp only [ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem w772980 {Ω : Matrix (Fin g) (Fin g) ℂ} {d d' : ℝ} {F G : V (Fin g) → ℂ} (hF : w750543 Ω d F) (hG : w750543 Ω d' G) :
    w750543 Ω (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e']
  simp only [ex, Complex.ofReal_add, add_mul, mul_add, Complex.exp_add]
  ring

theorem w074048 {Ω : Matrix (Fin g) (Fin g) ℂ} {d : ℝ} {F : V (Fin g) → ℂ} (hF : w750543 Ω d F) :
    w750543 Ω d fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  have hc (x : Fin g → ℝ) : w040329 (-x) = -w040329 x := funext fun i => by simp [w040329]
  have hp (a : V (Fin g)) : w443008 Ω (-a) = -w443008 Ω a := by simp [w443008, hc, mulVec_neg]; abel
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  show F (-a) = _
  rw [e, hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

theorem w945164 (i : Fin 4 → Fin m) : w750543 Z.Ω ((2 ^ 2 : ℕ) : ℝ) (Z.v586606 i) := by
  have h := w772980 (w772980 (Z.w357069 (i 0)) (w074048 (Z.w357069 (i 1))))
    (w772980 (Z.w357069 (i 2)) (w074048 (Z.w357069 (i 3))))
  convert h using 1 <;> first | rfl | norm_num

theorem w634722 {b : V (Fin g)} (hb : Z.cover b = 0) (i : Fin 4 → Fin m) :
    v159054 ((2 ^ 2 : ℕ) : ℝ) b (Z.v586606 i) = Z.v586606 i := by
  obtain ⟨χ, hχ⟩ := Z.periodic b hb
  obtain ⟨χ', hχ'⟩ := Z.periodic (-b) (by rw [map_neg, hb, neg_zero])
  have plus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (x + b) = χ * Z.form j x := by
    simpa [v159054] using congrFun (hχ j) x
  have minus (j x) : ex ((sym b x : ℝ) : ℂ) * Z.form j (-(x + b)) = χ' * Z.form j (-x) := by
    have := congrFun (hχ' j) (-x)
    simp only [v159054, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
    rw [show sym (-b) (-x) = sym b x by simp [sym], show -x + -b = -(x + b) by abel] at this
    exact this
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := w787948 Z 0
    have h₁ := plus j (-b)
    have h₂ := congrFun (hχ' j) 0
    simp only [v159054, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul, zero_add, neg_add_cancel] at h₁ h₂
    have s₀ : sym b (-b) = 0 := by simp [sym, dotProduct_comm]
    have s₁ : sym (-b) 0 = 0 := by simp [sym]
    rw [s₀, Complex.ofReal_zero] at h₁
    rw [s₁, Complex.ofReal_zero] at h₂
    simp only [ex, mul_zero, Complex.exp_zero, one_mul] at h₁ h₂
    have : (χ * χ') * Z.form j 0 = 1 * Z.form j 0 := by rw [one_mul]; nth_rw 2 [h₁]; rw [h₂]; ring
    exact mul_right_cancel₀ hj this
  funext x
  simp only [v159054, w890608.v586606]
  rw [w233674]
  have e₁ := plus (i 0) x
  have e₂ := minus (i 1) x
  have e₃ := plus (i 2) x
  have e₄ := minus (i 3) x
  calc ex ((sym b x : ℝ) : ℂ) ^ 4 * (Z.form (i 0) (x + b) * Z.form (i 1) (-(x + b)) *
        (Z.form (i 2) (x + b) * Z.form (i 3) (-(x + b))))
      = (ex ((sym b x : ℝ) : ℂ) * Z.form (i 0) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 1) (-(x + b))) *
        ((ex ((sym b x : ℝ) : ℂ) * Z.form (i 2) (x + b)) * (ex ((sym b x : ℝ) : ℂ) * Z.form (i 3) (-(x + b)))) := by
        ring
    _ = (χ * χ') ^ 2 * (Z.form (i 0) x * Z.form (i 1) (-x) * (Z.form (i 2) x * Z.form (i 3) (-x))) := by
        rw [e₁, e₂, e₃, e₄]; ring
    _ = _ := by rw [one, one_pow, one_mul]

theorem w613592 {X : w544855 g k (w807688.v050344 (e '' K))} (hX : Z.w408901 X) (i : Fin 4 → Fin m) :
    w463289 X.Ω X.lattice (2 ^ 2) (Z.v586606 i) := by
  refine ⟨by rw [hX.period]; exact_mod_cast w945164 Z i, fun l hl => ?_⟩
  have : v382633 l ∈ X.v610481 := (w544855.w030019 (X := X)).2 ⟨l, hl, rfl⟩
  exact_mod_cast w634722 Z ((hX.periods _).1 this) i

theorem w581096 (a : V (Fin g)) : ∃ i, Z.v586606 i a ≠ 0 := by
  obtain ⟨j, hj⟩ := w787948 Z a
  obtain ⟨j', hj'⟩ := w787948 Z (-a)
  exact ⟨![j, j', j, j'], by simp [w890608.v586606, hj, hj']⟩

theorem w116119 {ι : Type} {s t x y : ι → ℂ} {κ : ℂ} (w568087 : κ ≠ 0) (hx : ∃ i, x i ≠ 0)
    (hy : ∃ j, y j ≠ 0) (h : ∀ i j i' j', s i * t j * (s i' * t j') = κ * (x i * y j * (x i' * y j'))) :
    ∃ w : ℂ, w ≠ 0 ∧ ∀ i, s i = w * x i := by
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, w095346⟩ := hy
  have st : s i₀ * t j₀ ≠ 0 := fun z => by
    have := h i₀ j₀ i₀ j₀
    rw [z, zero_mul, eq_comm] at this
    exact mul_ne_zero w568087 (mul_ne_zero (mul_ne_zero hi₀ w095346) (mul_ne_zero hi₀ w095346)) this
  have t₀ : t j₀ ≠ 0 := right_ne_zero_of_mul st
  have s₀ : s i₀ ≠ 0 := left_ne_zero_of_mul st
  refine ⟨κ * (x i₀ * y j₀ * y j₀) / (s i₀ * t j₀ * t j₀),
    div_ne_zero (mul_ne_zero w568087 (mul_ne_zero (mul_ne_zero hi₀ w095346) w095346)) (mul_ne_zero st t₀), fun i => ?_⟩
  have := h i j₀ i₀ j₀
  field_simp
  linear_combination this

theorem w783129 (b : w811617 (Fin g)) : v382633 (-b) = -v382633 b := by ext <;> simp [v382633]

theorem w505834 {X : w544855 g k (w807688.v050344 (e '' K))} (hX : Z.w408901 X) (σ : w807688.v050344 (e '' K))
    {a a' : w811617 (Fin g)} (h : X.action σ a = a') :
    ∃ w : ℂ, ∀ i, σ.1 (Z.v586606 i (v382633 a)) = w * Z.v586606 i (v382633 a') := by
  have h₁ := (hX.action σ a a').1 h
  have h₂ := (hX.action σ (-a) (-a')).1 (by rw [QuotientAddGroup.mk_neg, map_neg, h, QuotientAddGroup.mk_neg])
  rw [w783129, w783129] at h₂
  obtain ⟨w, -, hw⟩ := w445166 Z h₁
  obtain ⟨w', -, hw'⟩ := w445166 Z h₂
  refine ⟨w ^ 2 * w' ^ 2, fun i => ?_⟩
  simp only [w890608.v586606, map_mul, hw, hw']
  ring

theorem v262091 {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {q : ℕ} {F : V (Fin g) → ℂ}
    (h : w463289 X.Ω X.lattice q F) : w884518 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : w811617 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ w829584 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • w502884 l = v382633 (2 • k • m) := by
    ext <;> simp [v382633, w502884, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem w990904 {X : w544855 g k (w807688.v050344 (e '' K))} (hX : Z.w408901 X) (σ : w807688.v050344 (e '' K)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ i, w276763 σ.1 (X.action σ) (Z.v586606 i) (d • Z.v586606 i) := by
  have key (i : Fin 4 → Fin m) : ∃ F', w463289 X.Ω X.lattice (2 ^ 2) F' ∧
      w276763 σ.1 (X.action σ) (Z.v586606 i) F' :=
    w863404 σ two_ne_zero even_two (w613592 Z hX i)
  choose P' hP' w242070 using key
  have cross (x : V (Fin g)) (hx : IsRat x) (i i' : Fin 4 → Fin m) :
      P' i x * Z.v586606 i' x = P' i' x * Z.v586606 i x := by
    obtain ⟨a', rfl⟩ := w840024 hx
    obtain ⟨n, n₀, hn⟩ := X.w385762 a'
    obtain ⟨a, ha, hd⟩ := w351678 (X := X) σ (n := 2 * n) (by positivity) a'
    have act : X.action σ a = a' := by
      simpa [w492574] using w544855.w492574.v873494 (X := X) (by positivity) (one_dvd _) ha
    obtain ⟨w, hw⟩ := w505834 Z hX σ act
    rw [← w134051 (hP' i) (w242070 i) n₀ (hd n hn) ha, ← w134051 (hP' i') (w242070 i') n₀ (hd n hn) ha,
      hw, hw]
    ring
  obtain ⟨d, hd⟩ := w884518.v403105 X.w499241 (mul_ne_zero two_ne_zero X.ne_zero)
    (fun i => v262091 (w613592 Z hX i)) (fun i => v262091 (hP' i)) (w581096 Z) cross
  refine ⟨d, fun d₀ => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := w581096 Z 0
    have z := w862436 (hP' i) (w242070 i) (a := 0) (a' := 0) (by simp)
    rw [w487470, hd, d₀, zero_smul] at z
    exact hi (z.1 rfl)
  · have := w242070 i
    rwa [hd, Pi.smul_apply] at this

theorem w513342 {X : w544855 g k (w807688.v050344 (e '' K))} (hX : Z.w408901 X) {σ : w807688.v050344 (e '' K)}
    {a a' : V (Fin g)} (h : X.w581457 σ a a') : Z.w492574 σ.1 a a' := by
  obtain ⟨d, d₀, hd⟩ := w990904 Z hX σ
  obtain ⟨κ, w568087, hκ⟩ := h 2 two_ne_zero even_two
  have e₁ (i : Fin 4 → Fin m) : σ.1 (Z.v586606 i a) = κ * d * Z.v586606 i a' := by
    rw [hκ _ _ (w613592 Z hX i)
      ((w168773 X.Ω X.lattice (2 ^ 2)).smul_mem d (w613592 Z hX i)) (hd i), Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  obtain ⟨w, w₀, hw⟩ := w116119 (s := fun j => σ.1 (Z.form j a)) (t := fun j => σ.1 (Z.form j (-a)))
    (x := (Z.form · a')) (y := (Z.form · (-a'))) (mul_ne_zero w568087 d₀) (w787948 Z a')
    (w787948 Z (-a')) fun i j i' j' => by
      simpa [w890608.v586606, map_mul] using e₁ ![i, j, i', j']
  exact w685925 Z w₀ hw

end w166705

open w166705 in
theorem w486675 : w397907 → w024326 → w436331 → w166705 := by
  intro _ hex w916552 K _ A e m c U t u _ k Z X hX
  refine ⟨⟨two_ne_zero, even_two, w613592 Z hX, ⊤, by simp, fun σ _ => w990904 Z hX σ⟩,
    w581096 Z, fun σ a a' => ⟨w513342 Z hX, fun h => ?_⟩⟩
  obtain ⟨a'', h''⟩ := hex _ _ _ X σ a
  refine ((w916552 _ _ _ X σ).1 a a'' a a' h'' (by simp)).2 ?_
  rw [hX.periods, map_sub, sub_eq_zero]
  exact w300491.ext (h.trans (w513342 Z hX h'').symm)

end w595962.v240081
