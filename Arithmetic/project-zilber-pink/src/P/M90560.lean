import P.M61038
import P.M86607
import P.M88154
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150 Over)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L M N d : ℕ} {r : w682062 e.toLoc} {𝔞 : w691908 r N}
  {P P' Q Q' Q₁ Q₂ : w300491 e} {γ : w473129 D.n}
variable (e) in
structure w659710 : Prop extends w484388 e where
  w603763 : w473265 e
  w292812 : w491688 (rfl : w899183 = w386815 (w185926 := _) (Sₜ := _) _) e
  w293067 : ∀ r N (𝔞 : w691908 (e := e) r N), ∃ d i I π, w583508 (d := d) 𝔞 i I π
theorem w855462 (k : w386815 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) w484388) (w292812 : w899183) (w756910 : w732125) (w520074 : w059330) (den : w522381) : w386815 (w185926 := (w399838.Y.v836415 10)) (Sₜ := w399838.Y.w632472.top) fun e => w473265 e → w659710 e := w581521.w380013.X.w386815.up (
  (k.v873474 (w386815.v873474 w292812 ((w561659 w756910).v873474 ((w468030 w520074).v873474 (w468030 (den 0)))))).mono
  fun {_ _ p _} e ⟨κ, u, ⟨_, w756910⟩, ⟨_, w520074⟩, _, den⟩ w603763 => ⟨κ, w603763, u, fun r N 𝔞 => by
    obtain ⟨j, pl, -⟩ := den r ⊤ N _ _ _ _ _ _ 𝔞.ok
    obtain ⟨-, mem, -, w520074⟩ := w520074 r
    obtain ⟨u, π, hu, hπ, pd, ex, sep⟩ := w520074 (2 * j) j le_rfl
    have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast v387606.one_lt)
    refine ⟨2 * j, r.ι.codRestrict _ (mem _), _, π, rfl, pd, ?_, sep, fun t ev ⟨t1, t2, w823203, w748634⟩ => ?_,
      fun L c a ha a' ha' _ f f' k k' _ _ l ⟨_, _, F⟩ ⟨_, _, F'⟩ => w756910 r w603763 L c a ha a' ha' N _ f f' _ k k' j _ l
        ((κ.w113447 κ.pS).w123412 (κ.w348426 r N 𝔞).1).up (by rintro _ (rfl | rfl); exacts [⟨F.1, F.2.1⟩, ⟨F'.1, F'.2.1⟩]) pl le_rfl _ u π rfl hu hπ⟩
    · obtain ⟨t, h⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (2 * j).succ_pos
      have q := congrArg e.v.ν h
      rw [map_pow, e.v.hp.2] at q
      have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) (2 * j).succ_ne_zero).1 (q ▸ p1)
      exact ⟨⟨t, (e.w285451 t).2 l.le⟩, ex _ l (q ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos fun z => v387606.ne_zero
        (Nat.cast_eq_zero.1 (h.symm.trans (by rw [z]; exact zero_pow (2 * j).succ_ne_zero)))) l (Nat.lt_succ_self _))⟩
    have x : ev ⟨r.ι (X 0), mem _ _⟩ = t := (congrArg ev (Subtype.ext r.w857491.2.2.symm)).trans (w748634 (r.w857491.2.2 ▸ mem _ _))
    refine ⟨(w382937 _ _).2 ?_, RingHom.ext fun c => w823203 c _, fun s => ?_⟩
    · have : π * ⟨r.ι (X 0), mem _ _⟩ ^ j = p := Subtype.ext (by
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hπ, ← r.w857491.2.2, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
        rfl)
      have := congrArg (fun z => e.v.ν (ev z).1) this
      simp only [map_mul, map_pow, x, map_natCast, MulMemClass.coe_mul, SubmonoidClass.coe_pow] at this
      refine lt_of_mul_lt_mul_right (a := e.v.ν t.1 ^ j) ?_ (pow_nonneg (e.v.ν.nonneg _) j)
      rw [this, one_mul]
      exact (e.v.hp.2.trans_lt t2).trans_le (pow_le_pow_of_le_one (e.v.ν.nonneg _) t1.le (by omega))
    · obtain ⟨g, h⟩ := w868890 s
      have := congrArg (ev.comp (r.ι.codRestrict _ (mem _))) h
      rw [map_sub, map_mul] at this
      exact (congrArg (_ - ·) (w823203 _ _).symm).trans this ▸ Ideal.mul_mem_right _ _ (x.symm ▸ (w382937 _ _).2 t1 : ev _ ∈ _)⟩)
variable {a a' b a₁ a₂ : w289150 e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W} {x₁ : a₁.R →+* e.W} {x₂ : a₂.R →+* e.W}
namespace w659710
open w581521.w380013.X.w384498
variable (κ : w659710 e) (cp : L.Coprime p)
include κ
theorem w734073 (s : 𝔞.v155653 a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : w940399 D D 1 α) (o : Over a' b η g α) (m : Q'.a ∈ w784683 D p 3)
    (v : Q'.y = v159054 α Q.y ∧ Q'.a = w342685 p α * Q.a ∧ Q'.E * v083616 α = Q.E) : 𝔞.v155653 a b x (x'.comp η) P Q' :=
  κ.w183905 (θ := 1) s s.1 hb (Nat.coprime_one_left p) (by simp) w150567 h w320527 o s.2.2.1 m w828371
    ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩
theorem w834372 (s : 𝔞.v155653 a a' x x' P Q) (hb : b ∈ e.𝒜 _) {η g α} (h : w940399 D D 1 α) (o : Over a b η g α) (m : P'.a ∈ w784683 D p 3)
    (v : P'.y = v159054 α P.y ∧ P'.a = w342685 p α * P.a ∧ P'.E * v083616 α = P.E) : 𝔞.v155653 b a' (x.comp η) x' P' Q :=
  κ.w183905 (θ := 1) s hb s.2.1 (Nat.coprime_one_left p) (by simp) h w150567 o w320527 m s.2.2.2.1 ⟨v.1, v.2.1.trans (mul_one _).symm, v.2.2⟩ w828371
theorem w768088 (ha : a ∈ e.𝒜 _) {f k f' k'} (T : w854281 a r P 𝔞.h 𝔞.G f k) (T' : w854281 a r P 𝔞.h 𝔞.G f' k')
    (h : constantCoeff.comp f' = constantCoeff.comp f) : f' = f ∧ k' = k := by
  obtain ⟨F, E, o, t⟩ := T
  obtain ⟨F', E', o', t'⟩ := T'
  obtain rfl := w918133 κ.v371353 (dvd_mul_right 3 L) o (h ▸ o')
  exact Prod.mk.inj ((κ.w668957 ha (κ.w348426 r N 𝔞).1.wn.1 (w926592 F constantCoeff (w824616 r))).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨F', h, Matrix.map_injective (f := e.W.subtype) Subtype.val_injective ((IsUnit.of_mul_eq_one _ (κ.w763547 (κ.w348426 r N 𝔞).2.1.1).1).mul_left_cancel
      (Matrix.map_injective (f := e.K.subtype) Subtype.val_injective (v745273 o (t'.symm.trans t))))⟩ ⟨F, rfl, rfl⟩)
include cp
theorem v758432 (s : 𝔞.v155653 a a' x x' P Q) (t : Eq Q Q') (m : Q'.a ∈ w784683 D p 3) (hb : b ∈ e.𝒜 _) {z E} (o : b.w662836 z Q'.y E) :
    ∃ z₀, z = e.ι.comp z₀ ∧ 𝔞.v155653 a b x z₀ P Q' := by
  obtain ⟨γ, u, v⟩ := w782293 κ.v371353 t s.2.2.2.1 m
  obtain ⟨_, o'⟩ := (w871327 s).2
  obtain ⟨c, h, c', h', η, g, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, q, rfl⟩ := w511153 cp s.2.1 hb u o' (v.1 ▸ o)
  obtain ⟨w, rfl⟩ := κ.w503832 h s.2.1 v₀ q
  obtain rfl : w.comp η = x' := w462661 q
  exact ⟨_, rfl, κ.w734073 (κ.w734073 (κ.w896976 κ.w292812 cp h v₀ o₂ s) h' w150567 v₂ s.2.2.2.1 triv) hb (w316940 u) v₁ m v⟩
theorem pre (s₁ : 𝔞.v155653 a a₁ x x₁ P Q₁) (s₂ : 𝔞.v155653 a a₂ x x₂ P Q₂) {i I π} (R : w583508 (d := d) 𝔞 i I π) : ∃ f₁ k₁ z₁ Y₁ f₂ k₂ z₂ Y₂,
    w810378 𝔞 Q₁ a₁ x₁ i I π f₁ k₁ z₁ Y₁ ∧ w810378 𝔞 Q₂ a₂ x₂ i I π f₂ k₂ z₂ Y₂ ∧ ∀ t ev, r.w820043 d t ev → ∃ γ ∈ D.w499190 3,
      w929197 (3 * L) (w342685 p (w430843 γ)) (Q₂.a * Q₁.a⁻¹) ∧ ∃ y E E', a₁.w662836 (ev.comp z₁) y E ∧ a₂.w662836 (ev.comp z₂) (v159054 (w430843 γ) y) E' ∧
        E' * v083616 (w430843 γ) = ((Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev).map e.w.V.subtype * E := by
  obtain ⟨ha, h₁, w717005, m₁, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, W₁⟩, l₁⟩ := s₁
  obtain ⟨-, h₂, -, m₂, f', k', f₂, k₂, q, rfl, T', ⟨F₂, W₂⟩, l₂⟩ := s₂
  obtain ⟨rfl, rfl⟩ := κ.w768088 ha T T' q
  obtain ⟨z₁, Y₁, n₁, t₁, ψ₁, -⟩ := R.w756910 L cp a ha a₁ h₁ _ _ _ _ _ _ _ l₁ T.1 F₁
  obtain ⟨z₂, Y₂, n₂, t₂, ψ₂, -⟩ := R.w756910 L cp a ha a₂ h₂ _ _ _ _ _ _ _ l₂ T.1 F₂
  obtain ⟨A₁, B₁, -⟩ := w838122.1 F₁
  obtain ⟨A₂, B₂, -⟩ := w838122.1 F₂
  refine ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, ⟨rfl, A₁, B₁, W₁, n₁, t₁⟩, ⟨rfl, A₂, B₂, W₂, n₂, t₂⟩, fun t ev v => ?_⟩
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.w919447 ha T.1 hs
  have U₁ := w939312 (κ.w609755 h₁ R.pd n₁ t₁).1 (w179757 (w860305 A₁) i)
  have U₂ := w939312 (κ.w609755 h₂ R.pd n₂ t₂).1 (w179757 (w860305 A₂) i)
  have w370917 := w520097 κ.v371353 w717005
  have ψ := κ.w603763.w317477 L cp a ha _ _ _ (w318654 r) N _ _ a₁ h₁ a₂ h₂ _ (w459576 m₁ w370917) _ (w459576 m₂ w370917) _ _ _ _ fr u
    (w179757 (w939312 U₂ (w860305 U₁)) (r.A d).subtype).1.1 ψ₁ (by
      rwa [← Matrix.map_mul, mul_assoc k₁⁻¹, Matrix.map_mul (L := k₁⁻¹), ← mul_assoc Y₁, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ (w433939 U₁), mul_assoc, ← Matrix.map_mul, ← mul_assoc k₂⁻¹])
  rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc Q₂.a, w282462 κ.v371353 w370917.1, mul_one, ← R.hi] at ψ
  have := w440814 ev (w093955 (j := i.comp C) (r.A d).subtype Subtype.val_injective (w724033 r.w318654.1 ψ))
  obtain ⟨α, y, h, c, E, E', o, o', w⟩ := κ.w603763.w884758 L cp a₁ h₁ a₂ h₂ _ _ _ _ _ ((R.ev t ev v).2.1 ▸ this)
  obtain ⟨γ, g, rfl⟩ := w728312 h (Nat.coprime_one_left p) three_pos (w915672 κ.v371353) (w890820 h c (w459576 m₂ (w520097 κ.v371353 m₁)))
  exact ⟨γ, g, c, y, E, E', o, o', (one_smul ℂ _).symm.trans w⟩
theorem w350720 {x₁ x₂ : a'.R →+* e.W} (s₁ : 𝔞.v155653 a a' x x₁ P Q₁) (s₂ : 𝔞.v155653 a a' x x₂ P Q₂)
    (m : v974137 (maximalIdeal _) (e.ι.comp x₁) (e.ι.comp x₂)) (c : w929197 (3 * L) Q₁.a Q₂.a) : ∃ k ∈ w784683 D p (3 * L), Eq Q₁ (Q₂.v475459 k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.w293067 r N 𝔞
  obtain ⟨f₁, k₁, z₁, Y₁, f₂, k₂, z₂, Y₂, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  have m₁ := s₁.2.2.2.1
  have m₂ := s₂.2.2.2.1
  have ha := s₁.2.1
  have h : ∀ t ev, r.w820043 d t ev → ev.comp z₁ = ev.comp z₂ ∧ (Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹).map ev = 1 := fun t ev v => by
    obtain ⟨γ, u, q, y, E, E', o, o', w⟩ := h t ev v
    obtain ⟨δ, u', s⟩ := w728312 (w316940 u) (Nat.coprime_one_left p) (w399798 ((w915672 κ.v371353).mul_left cp)) ((w915672 κ.v371353).mul_left cp)
      ⟨(w031279 u).1, w206640.2 fun l => (w206640.1 q l).trans (w282462 κ.v371353 m₁.1 ▸ (w206640.1 c l).symm.w040872 (w238908 (norm_nonneg _))
        (norm_nonneg _) (w367226 m₂) (w396064.1 m₁.2.2 l)), (w031279 u).2.2⟩
    rw [s] at o' w
    have o' := w753157 u' o'
    have z := w118672 o o' (w141780 (w988352 (R.w962180 H₁ v)) (w141780 m (R.w962180 H₂ v)))
    rw [← z] at o'
    rw [w918133 κ.v371353 (dvd_mul_right 3 L) o o'] at w
    exact ⟨z, Matrix.map_injective (f := e.w.V.subtype) Subtype.val_injective ((v745273 o (w.symm.trans (Matrix.one_mul E).symm)).trans
      (Matrix.map_one _ rfl rfl).symm)⟩
  obtain rfl : z₁ = z₂ := RingHom.ext fun s => sub_eq_zero.1 (R.sep _ fun t ev v =>
    (map_sub ev _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun (h t ev v).1 s)))
  have g : Y₂ * k₂⁻¹.map i * (Y₁ * k₁⁻¹.map i)⁻¹ = 1 := Matrix.ext fun s s' => sub_eq_zero.1 (R.sep _ fun t ev v => (map_sub ev _ _).trans
    (sub_eq_zero.2 (congrFun₂ ((h t ev v).2.trans (Matrix.map_one _ (map_zero ev) (map_one ev)).symm) s s')))
  obtain ⟨rfl, A₁, B₁, ⟨E₁, o₁, w₁⟩, n₁, t₁⟩ := H₁
  obtain ⟨rfl, A₂, B₂, ⟨E₂, o₂, w₂⟩, n₂, t₂⟩ := H₂
  have n := w141780 n₁ (w988352 n₂)
  obtain ⟨Y, t⟩ := κ.w649965 ha R.pd n
  obtain rfl := κ.w869118 ha R.pd n₁ (κ.w230370 ha R.pd n t n₂ t₂) t₁
  have u₁ := w179757 (w860305 A₁) i
  have g : k₂⁻¹.map i = Y * k₁⁻¹.map i := (κ.w609755 ha R.pd n₂ t₂).1.1.1.mul_left_cancel (by
    rw [← nonsing_inv_mul_cancel_right _ (Y₂ * _) (w433939 (w939312 (κ.w609755 ha R.pd n₁ t₁).1 u₁)), g, one_mul, mul_assoc])
  obtain ⟨q, rfl⟩ := κ.w199536 ha R.pd n t (w304167 (w384863 (v165967 B₁ (w433939 A₁)) i) (w433939 u₁).isRegular (g ▸ w384863 (v165967 B₂ (w433939 A₂)) i))
  have ii : Function.Injective i := .of_comp (f := (r.A d).subtype) (R.hi ▸ κ.w800453 r : Function.Injective ((r.A d).subtype.comp i))
  obtain rfl : f₁ = f₂ := RingHom.ext fun s => ii (DFunLike.congr_fun q s)
  obtain rfl : k₂ = k₁ := inv_inj (Matrix.map_injective ii (g.trans (one_mul _))) (w433939 A₂)
  obtain ⟨γ, u, y, w⟩ := (w660725 o₁).1 o₂
  have w731638 := w459576 (w031279 (p := p) (w912113 (dvd_mul_right 3 L) u)) m₁
  exact ⟨_, (w531663 κ.v371353 w731638 m₂).1 (w206640.2 fun l => one_mul Q₂.a ▸ (w206640.1 (w031279 u).2.1 l).w040872 (w206640.1 c l) (norm_nonneg _)
    (w719297 _) (w367226 m₂)), w007758 u ⟨y, (mul_assoc _ _ _).symm.trans (by rw [w282462 κ.v371353 m₂.1, one_mul]),
      show Q₂.E * _ = _ by rw [w₂, w₁, Matrix.mul_assoc, w]⟩⟩
theorem w421743 (s₁ : 𝔞.v155653 a a₁ x x₁ P Q₁) (s₂ : 𝔞.v155653 a a₂ x x₂ P Q₂) : ∃ k ∈ w784683 D p (3 * L), Eq Q₁ (Q₂.v475459 k) := by
  obtain ⟨d, i, I, π, R⟩ := κ.w293067 r N 𝔞
  obtain ⟨_, _, _, _, _, _, _, _, H₁, H₂, h⟩ := κ.pre cp s₁ s₂ R
  obtain ⟨t, ev, v⟩ := R.ex
  obtain ⟨γ, u, q, y, E, E', o, o', -⟩ := h t ev v
  obtain ⟨_, o₁⟩ := (w871327 s₁).2
  have c1 := Nat.coprime_one_left p
  have m₁ := s₁.2.2.2.1
  obtain ⟨z, ⟨⟨_, w⟩, n⟩, -⟩ := w739387 o' (w972745 ((e.w883369.w719260 L 0 cp).2.2 1 c1 _ _ _ (w316940 u) (by
    rw [one_pow, mul_one]; exact w679049 o₁ o (R.w962180 H₁ v))))
  have t := w747903 (P := Q₁) (w316940 u) c1
  obtain ⟨z, rfl, s⟩ := κ.v758432 cp s₁ t (w459576 (w031279 u) m₁) s₂.2.1 w
  obtain ⟨k, m, g⟩ := κ.w350720 cp s s₂ (w141780 n (w988352 (R.w962180 H₂ v))) (w206640.2 fun l => by
    have := (w206640.1 q l).w040872 (w238908 (a := Q₁.a) (norm_nonneg _)) (norm_nonneg _) (w719297 _) (w367226 m₁)
    rwa [mul_assoc, w994853 κ.v371353 m₁.1, mul_one] at this)
  exact ⟨k, m, v475396 t g⟩
omit cp
theorem w967084 (exs : w491688 (rfl : w008462 = w386815 (w185926 := _) (Sₜ := _) _) e) (c : M.Coprime p) (f : w196953 P 𝔞.h 𝔞.b) (h : 𝔞.w588642 M P Q) (m : P.a ∈ w784683 D p 3)
    (m' : Q.a ∈ w784683 D p 3) {a a' : w289150 e.w 𝒞 e.s (3 * M ^ 2)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {x E x' E'} (o : a.w662836 x P.y E)
    (o' : a'.w662836 x' Q.y E') : ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.v155653 a a' x₀ x₀' P Q := by
  obtain ⟨P', Q', b, b', z, z', u, v, s⟩ := h
  have cp := c.pow_left 2
  obtain ⟨γ, g, u⟩ := w782293 κ.v371353 u m s.2.2.1
  obtain ⟨_, o₁⟩ := (w871327 s).1
  obtain ⟨c₁, h, c', h', η, g₀, η₂, g₂, η₁, g₁, w, _, v₀, v₂, v₁, o₂, rfl, q⟩ := w511153 cp ha s.1 g o (u.1 ▸ o₁)
  obtain ⟨w, -, rfl, -⟩ := κ.w187917 f (κ.w348426 r N 𝔞).2.1 m c h o₂
  obtain rfl : (w.comp η₂).comp η₁ = z := w462661 q
  obtain ⟨a₂, x₂, Q₂, s₂⟩ := exs r κ.w603763 N 𝔞 P f m M c c₁ h w _ o₂
  obtain ⟨k, mk, t⟩ := κ.w421743 cp s (κ.w834372 (κ.w834372 s₂ h' w150567 v₂ m triv) s.1 (w316940 g) v₁ s.2.2.1 u)
  obtain ⟨z₀, rfl, s₃⟩ := κ.v758432 cp (κ.w404108 (κ.w834372 s₂ ha w150567 v₀ m triv) mk) (w237871 (v475396 v t)) m' ha' o'
  exact ⟨_, _, rfl, rfl, s₃⟩
end w659710
theorem w906493 (k : w386815 (w185926 := (w399838.Y.v836415 10)) (Sₜ := w399838.Y.w632472.top) fun e => w473265 e → w659710 e) (exs : w008462) : w454640 := w581521.w380013.w672527.up ( (k.v873474 exs).mono
  fun _ ⟨κ, u⟩ _ w603763 _ _ _ _ _ c f h m m' _ ha _ ha' _ _ _ _ => (κ w603763).w967084 u c f h m m' ha ha')
end w581521.w380013.X
