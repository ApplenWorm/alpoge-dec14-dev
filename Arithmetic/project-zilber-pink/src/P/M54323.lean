import P.M11872
import P.M93594
import P.M42851

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.T
open Matrix w581521.w380013 w581521.w380013.w559729 w990750 K A MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150)
open w692049 (v080436 w042895 w277309)

variable {D : w063846} {C : D.v410370} {p d M M' B : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q Q' : w300491 e} {y y' : w295602 D.n ℝ} {F F' : w387038 e}
  {a a' k k' : w427199 D.n (w119390 p)} {α : w427199 D.n ℚ} {c c' : w289150 e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : w427199 e.s.N ℂ}
  {j Y : w427199 e.s.N e.w.V} {Z : w295602 e.s.N e.w.V} {z : w295602 e.s.N ℂ}
theorem w048594 {i : ℕ} (u : w940399 D D (d * p ^ i) α) (cd : d.Coprime p) (m : w342685 p α ∈ w784683 D p 3) : w940399 D D (p ^ i) α := by
  have k : ∀ α : w427199 D.n ℚ, (∃ A, w277309 A = ((d * p ^ i : ℕ) : ℚ) • α) → (∀ q, w153377 q 1 (w342685 p α)) → ∃ A, w277309 A = ((p ^ i : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ t => w912447.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · have e' : (p ^ i : ℕ) * α a b = Rat.divInt (A a b) d := by
          rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast left_ne_zero_of_mul u.1.ne'), mul_comm, Int.cast_natCast, ← mul_assoc,
            ← Nat.cast_mul]
          exact (congrFun₂ e a b).symm
        exact pl.ne_one (Nat.eq_one_of_dvd_coprimes cd (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
      · exact w454609 (q := ⟨⟨l, pl⟩, z⟩) (t _ a b) (by simpa only [Rat.den_natCast, one_mul] using ld.trans (Rat.mul_den_dvd _ _))
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := w991203.1 u
  exact w991203.2 ⟨pow_pos v387606.pos i, h1, h2, h3, k α h4 fun _ => w367226 m, k _ h5 fun q => w803080 (p := p) u ▸ w396064.1 m.2.2 q⟩
theorem w986572 (l : 3 ∣ M) (m : a ∈ w784683 D p M) : a ∈ w784683 D p 3 := ⟨m.1, w218201 l m.2.1, m.2.2⟩
theorem w810182 {v : w692049.w793557 p} {n : ℕ} {f γ} (l : 3 ∣ M) (u : w042895 C v M n f) (g : γ ∈ D.w499190 M) (m : y ∈ D.X) (i) :
    f (v089970 γ y) / C.θ 3 (v089970 γ y) i ^ n = f y / C.θ 3 y i ^ n := by
  obtain ⟨s, s0, t⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y m _ (w149260 γ y ▸ (w316940 g).2.1.2 y m)).2 ⟨γ, w912113 l g, rfl⟩
  rw [u.2.2 γ g y m s t, t, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
section
variable (h3 : 3 < p)
include h3
theorem w531663 (u : a ∈ w784683 D p M) (u' : a' ∈ w784683 D p M) (m : k ∈ w784683 D p 3) (m' : k' ∈ w784683 D p 3) {b} (i : b ∈ w784683 D p 3)
    (t : w929197 M (b * (a * k)) (a' * k')) : w929197 M b (k' * k⁻¹) := by
  have := w003214 (w396064.1 m.2.2) (w917721 (w125699 (w769196 (fun _ => w367226 i) (w003214 (fun _ => w367226 m) u.2.1)))
    (w917721 t (w003214 (fun _ => w367226 m') u'.2.1)))
  rwa [one_mul, one_mul, mul_assoc, w282462 h3 m.1, mul_one] at this
theorem w976964 (L : v080436 p M) (r : w765278 M k P y F) : w765278 M k P y' F' ↔ ∃ γ ∈ D.w499190 M, y' = v089970 γ y ∧ F' * v083616 (w430843 γ) = F := by
  obtain ⟨m, a, u, w⟩ := r
  refine ⟨fun ⟨_, a', u', w'⟩ => ?_, fun ⟨γ, g, s, t⟩ => ?_⟩
  · obtain ⟨d, cd, α, hk, t1, (t2 : a' * k = _ * (a * k)), w823203⟩ := v475396 (w237871 w) w'
    have i := w566326 h3 (w459576 (w986572 L.2.1 u) m) (t2 ▸ w459576 (w986572 L.2.1 u') m)
    obtain ⟨γ, g, rfl⟩ := w728312 hk cd L.1 L.2.2 ⟨i.1, w282462 h3 m.1 ▸ w531663 h3 u u' m m i (t2 ▸ w608540), i.2.2⟩
    exact ⟨γ, g, t1.trans (w149260 _ _), w823203⟩
  · have i := w558873 h3 (w859955 (w912113 L.2.1 g))
    exact ⟨m, _, w459576 ⟨i.1, w977139 g v387606, i.2.2⟩ u, v475396 w (w782293 (w912113 L.2.1 g) s (mul_assoc _ _ _) t)⟩
theorem w140803 (L : v080436 p M) (r : w765278 M k P y F) (s : v035323 P Q) (m0 : 0 < M') (w871141 : M'.Coprime p) (l : M ∣ 3 * M') :
    ∃ y' F', w765278 M k Q y' F' ∧ w933418.w467740 e.w C (3 * M') 0 y' y := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨Q', -, t, -, i, -⟩ := w178935 h3 s
  obtain ⟨γ, g, sp, cg⟩ := w694001 h3 (w178935 h3 s) (w623584 t) (w623584 w) i (w459576 (w986572 L.2.1 u) m) M' m0 w871141
  have i' := w459576 (w459576 (w558873 h3 (w859955 g)) i) (w520097 h3 m)
  have q : w342685 p (w430843 γ) * Q'.a * k⁻¹ * k = w342685 p (w430843 γ) * Q'.a := by rw [mul_assoc, w994853 h3 m.1, mul_one]
  have v := w494901 Q' (Nat.coprime_one_left p) (w316940 g)
  rw [← q, w149260] at v
  exact ⟨_, _, ⟨m, _, ⟨i'.1, w282462 h3 m.1 ▸ w531663 h3 w932978 u m m i' (by rw [one_mul, q]; exact w218201 l cg), i'.2.2⟩,
    v475396 t v⟩, sp⟩
theorem w178100 (L : v080436 p M) (r : w765278 M k P y F) (s : v035323 P Q) : ∃ y' F', w765278 M k Q y' F' :=
  (w140803 h3 L r s L.1 L.2.2 (dvd_mul_left _ _)).imp fun _ a => a.imp fun _ a => a.1
theorem w648059 {i : ℕ} (l : 3 ∣ M) (r : w765278 M k P y F) (v : w737117 (p ^ i) P Q) (r' : w765278 M k' Q y' F') :
    ∃ α ∈ w357067 D i M (k' * k⁻¹), y' = v159054 α y ∧ F' * v083616 α = F := by
  obtain ⟨m, a, u, w⟩ := r
  obtain ⟨m', a', u', d', c', β', w303567, (t1 : y' = _), (t2 : a' * k' = _), (w823203 : F' * _ = _)⟩ := r'
  obtain ⟨d, c, β, w456038, (s1 : _ = v159054 β y), (s2 : _ = _ * (a * k)), (w624511 : _ = F)⟩ := w237871 w
  obtain ⟨α, w475049, r1, r2, w080042⟩ := v
  have q : w342685 p (β' * α * β) * (a * k) = a' * k' := by rw [t2, r2, s2, w439922, w439922, mul_assoc, mul_assoc]
  have i := w566326 h3 (w459576 (w986572 l u) m) (q ▸ w459576 (w986572 l u') m')
  exact ⟨β' * α * β, ⟨w048594 (mul_right_comm d' _ d ▸ w138600 (w138600 w303567 w475049) w456038) (c'.mul_left c) i, w531663 h3 u u' m m' i (q ▸ w608540)⟩,
    by rw [w354353, w354353, t1, r1, s1], by rw [w728465, w728465, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w823203, w080042, w624511]⟩
theorem w083970 (l : 3 ∣ M) (r : w765278 M k P y F) (u : w588642 P c x h) : ∃ F₀, c.w662836 x y F₀ ∧ F = h * F₀ := by
  obtain ⟨m, a, v, w⟩ := r
  obtain ⟨y₀, a₀, F₀, w', v', o⟩ := w506488 u
  obtain ⟨γ, g, rfl, t⟩ := (w976964 h3 (k := 1) ⟨three_pos, dvd_rfl, w915672 h3⟩ ⟨w932978, _, w459576 (w986572 l v) m, by rwa [mul_one]⟩).1
    ⟨w932978, _, v', by rw [mul_one]; exact w'⟩
  exact ⟨_, w570223 g o, by rw [← t, Matrix.mul_assoc]⟩
end

variable (e) in
abbrev w340883 (Z : w295602 e.s.N e.w.V) : w295602 e.s.N ℂ := e.w.V.subtype ∘ Z
theorem w568379 {s : w681938} {F : w196953 s D} {z} : v071449 s (ex s.H (-z) * F) 0 y ↔ v071449 s F z y := by rw [v071449, neg_zero, w161820.w287139, Matrix.one_mul, v071449]
theorem w892966 (lx : w314186) {s : w681938} {F : w196953 s D} {q : w427199 s.s.N ℂ} (h : v071449 s F 0 y) (a : Lie.v298013 s.H.L q) (f : w925180 s.H s.μ q) :
    v071449 s (q * F) 0 y := (lx D _ _ _ h).2.1 q a f
theorem w138891 (lx : w314186) {s : w681938} {F F' : w196953 s D} (h : v071449 s F 0 y) (h' : v071449 s F' 0 y) : ∃ q : w427199 s.s.N ℂ, w925180 s.H s.μ q ∧ F' = q * F :=
  ((lx D _ _ _ h).2.2.1 F' h').imp fun _ a => a.2
theorem w296492 (o : c.w662836 x y F) : v071449 e.tow681938 F 0 y :=
  ⟨w073508 (w238020 o), by rw [neg_zero, w161820.w287139, Matrix.one_mul]; exact (c.fr _ _ _ o).2.1⟩
theorem w012341 (lx : w314186) (u : w588642 P c x h) (q : g * h = κ) (t : Lie.v298013 e.H.L κ) : v071449 e.tow681938 (g * P.E) 0 P.y ↔ w925180 e.H e.μ κ := by
  obtain ⟨y, a, F, w, -, o⟩ := w506488 u
  refine ⟨fun s => ?_, fun f => ?_⟩
  · obtain ⟨d, -, α, hk, (rfl : y = _), -, (r : h * F * _ = _)⟩ := w
    obtain ⟨κ', f, v⟩ := w138891 lx (F' := κ * F) (w296492 o) ((lx D _ _ _ s).2.2.2.1 d α _ hk (by
      rw [← q, ← r, Matrix.mul_assoc g, Matrix.mul_assoc g]))
    rwa [w458016 o v]
  · obtain ⟨d, -, α, hk, (s : _ = v159054 α y), -, (r : _ = h * F)⟩ := w237871 w
    exact s ▸ (lx D _ _ _ (w892966 lx (w296492 o) t f)).2.2.2.1 d α _ hk (by rw [Matrix.mul_assoc, r, ← q, Matrix.mul_assoc])
theorem w265174 : w925180 e.H e.μ (w321856 e j) ↔ w925180 e.H e.μ j := ⟨fun f a b l => Subtype.ext (f a b l), fun f => w384863 f _⟩
theorem w444468 (B : ℕ) : e.v.ν ((p : e.w.V) ^ B : e.w.V) = (p : ℝ)⁻¹ ^ B := (map_pow e.v.ν _ B).trans (congrArg (· ^ B) v176317)
theorem w354424 (s : w943200 e B z) : ∃ Z, z = w340883 e ((p : e.w.V) ^ B • Z) ∧ ad e.H.L _ Z ^ 3 = 0 := by
  choose Z w512847 using fun i => (v456779 (e := e.toLoc) (t := ⟨z i, (e.w285451 _).2 ((s.2 i).trans (pow_le_one₀ (by positivity)
    (v527400 (e := e.toLoc)).le))⟩)).2 ((s.2 i).trans (w444468 B).ge)
  obtain rfl : z = w340883 e ((p : e.w.V) ^ B • Z) := funext fun i => congrArg Subtype.val (w512847 i)
  have := Matrix.map_injective Subtype.val_injective (((w093170 e.w.V.subtype).symm.trans s.1).trans (map_zero (w321856 e)).symm)
  rw [L.w758509, smul_pow] at this
  exact ⟨Z, rfl, (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ v918797))⟩
theorem w145191 (t : ad e.H.L _ Z ^ 3 = 0) : w943200 e B (w340883 e ((p : e.w.V) ^ B • Z)) :=
  ⟨(w093170 _).trans ((congrArg (w321856 e) (w777485 t _)).trans (map_zero _)), fun i => (v456779.1 (dvd_mul_right _ (Z i))).trans_eq (w444468 B)⟩
theorem w500106 {R σ : Type} [CommRing R] (ψ : R →+* MvPowerSeries σ e.w.V) (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) :
    w237649 (ev.toRingHom.comp ψ) (constantCoeff.comp ψ) := fun f => (e.w.V.valuation_lt_one_iff _).1 (w355225 ev (ψ f))
variable (e) in
structure w457959 : Prop extends w199358 e where
  lx : w314186
  w962180 : ∀ {P Q : w300491 e}, w625294 P Q → w625294 Q P ∧ ∀ c x h c' x' h', w588642 P c x h → w588642 Q c' x' h' → IsUnit h → w925180 e.H e.μ (h⁻¹ * h') → w380013.Eq P Q
namespace w457959
variable (E : w457959 e)
include E
theorem w113447 : w161820 e.H e.μ e.w.V := (E.K ⊤).w113447 _ _ E.v.2 (Ideal.mem_span_singleton_self _)
theorem w165243 : w544874 p (Ideal.span {(p : e.w.V)}) p := w612098 v387606 E.v371353 E.v
theorem v387518 {x'} (u : w588642 P c x h) (v : w588642 P c' x' h') : ∃ j, w231902 e.H ⊤ j ∧ w925180 e.H e.μ j ∧ h = h' * w321856 e j := by
  obtain ⟨j, w630743, w367541, w030712⟩ := (E.hk P c _ _ u 1 w916645).2 _ _ _ ((w578897 P).symm ▸ v)
  obtain ⟨_, a, t⟩ := E.G
  obtain ⟨j, w271445, rfl⟩ := (w476069.w412881 (H := e.H) e.w.V.toSubring (a.two (R := e.w.V) (map_natCast e.ι _ ▸ t.map e.ι)) ⊤).ge w630743
  exact ⟨j, (E.v905798 e.ι w271445).1, w265174.1 w367541, w030712⟩
theorem w603763 (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : w231902 e.H ⊤ j) (u : w588642 Q c x (h * w321856 e j)) :
    v071449 e.tow681938 (h⁻¹ * Q.E) (w340883 e Z) Q.y ↔ w925180 e.H e.μ (ex e.H (-Z) * j) := by
  rw [← w568379, ← Matrix.mul_assoc, ← w265174]
  exact w012341 E.lx u (by
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i), map_mul]
    exact congrArg (· * _) (E.w113447.w477719 e.w.V.subtype (-Z)).symm) (w179757 (w939312 (w321692 (Λ := ⊤) E.w113447 (w089824 t) fun _ _ => trivial) a) _).1
theorem eq (n : w625294 P Q) (l : w925012 P h) (l' : w925012 Q h) : w380013.Eq P Q := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨-, c', x', j', a', f', u'⟩ := l'
  have t := a.1.map (w321856 e)
  refine (E.w962180 n).2 _ _ _ _ _ _ u u' (i.mul t) ?_
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i)]
  exact w318516 (v165967 (w384863 f _) ((isUnit_iff_isUnit_det _).1 t)) (w384863 f' _)
theorem w384715 (t : ad e.H.L _ Z ^ 3 = 0) (l : w925012 P h) (s : v010796 P h (w340883 e Z) Q) : w925012 Q (h * ex e.H (w340883 e Z)) := by
  obtain ⟨i, c, x, j, a, f, u⟩ := l
  obtain ⟨c', z, z', g, Y, v, v', y⟩ := w153213 s.1
  obtain ⟨r, r1, r2, w080042⟩ := E.v387518 v u
  have w := w939312 (w939312 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ r1) (w860305 (y.v905798 E.v (E.K ⊤) (v014755 v.1)).1)
  obtain rfl : g = h * w321856 e (j * r * Y⁻¹) := by
    rw [← (E.w844159 (k := g) (v014755 v.1) y).2, w080042, map_mul, map_mul, ← mul_assoc, ← mul_assoc]; rfl
  rw [← E.w113447.w477719]
  refine ⟨i.mul (w179757 (w321692 (Λ := ⊤) E.w113447 t fun _ _ => trivial) _).1.1, c', z', _,
    (w939312 (w321692 (Λ := ⊤) E.w113447 (w089824 t) fun _ _ => trivial) w).1, (E.w603763 t i w v').1 s.2, ?_⟩
  rwa [mul_assoc h, ← Matrix.map_mul, ← mul_assoc, mul_eq_one_comm.1 (w237472 E.w113447 t), one_mul]
theorem v584265 (t : ad e.H.L _ Z ^ 3 = 0) (l : w925012 P h) (s : v010796 P h (w340883 e Z) Q) (s' : v010796 P h (w340883 e Z) Q') : w380013.Eq Q Q' :=
  E.eq (E.trans (E.w962180 s.1).1 s'.1) (E.w384715 t l s) (E.w384715 t l s')
theorem mk' (t : ad e.H.L _ Z ^ 3 = 0) (i : IsUnit h) (a : w231902 e.H ⊤ j) (f : w925180 e.H e.μ j) (u : w588642 P c x (h * w321856 e j))
    (y : w568236 e.H (v157470 c) (Ideal.span {(p : e.w.V)}) x x' Y) (f' : w925180 e.H e.μ (ex e.H (-Z) * j * Y⁻¹)) :
    (∃ Q, v010796 P h (w340883 e Z) Q) ∧ ∀ Q, v010796 P h (w340883 e Z) Q → w588642 Q c x' (h * w321856 e (j * Y⁻¹)) := by
  have y : T e.toLoc (v157470 c) x x' Y := ⟨p, w820050 E.v371353, y⟩
  obtain ⟨Q, r, v⟩ := w496615 E.v371353 u (w078764.1 y.v269580) (h * w321856 e (j * Y⁻¹))
  have s : v010796 P h (w340883 e Z) Q := ⟨w041526 r (by rwa [map_mul, ← mul_assoc, (E.w844159 (v014755 u.1) y).1]) v y,
    (E.w603763 t i (w939312 a (w860305 (y.v905798 E.v (E.K ⊤) (v014755 u.1)).1)) v).2 (mul_assoc _ j _ ▸ f')⟩
  exact ⟨⟨Q, s⟩, fun Q' s' => w400288 v (E.v584265 t ⟨i, c, x, j, a.1, f, u⟩ s s')⟩
theorem w488423 (w432474 : w195365) {σ : Type} [Finite σ] {ψ : c.R →+* MvPowerSeries σ e.w.V} (L : v080436 p M) (u : w588642 P c (constantCoeff.comp ψ) h)
    {i f₀} (co : w933418.v209447 c i f₀) {n f} (w357546 : w042895 C e.v M n f) : ∃ G, ∀ (ev : MvPowerSeries σ e.w.V →ₐ[e.w.V] e.w.V) Q h' y F,
      v035323 P Q → w588642 Q c (ev.toRingHom.comp ψ) h' → w765278 M k Q y F → w933418.w151962 e.w C i y ∧ f y / C.θ 3 y i ^ n = (ev G).1 := by
  have h3 := E.v371353
  have c1 := Nat.coprime_one_left p
  have := Fintype.ofFinite σ
  by_cases r : ∃ y F, w765278 M k P y F
  swap
  · exact ⟨0, fun _ Q _ y F s _ v => (r (w178100 h3 L v (w178935 h3 s))).elim⟩
  obtain ⟨y₀, F₀, r⟩ := r
  obtain ⟨F₁, o, -⟩ := w083970 h3 L.2.1 r u
  obtain ⟨a, w845128, ξ, η, g, ⟨F₂, s⟩, hξ, v⟩ := e.w369873.w548916 1 M 1 y₀ c u.1 _ F₁ c1 L.2.2 (w089934 L.1) (w073508 (w238020 o)) ((w221738 y₀).symm ▸ o)
  have l : M ∣ 3 * M ^ 2 := ⟨3 * M, by ring⟩
  have O := E.w628036 w845128 u.1 (L.2.1.trans l) c1 w150567 v
  have w552650 : ∀ G : MvPowerSeries σ e.w.V, G ∈ (Ideal.span {(p : e.w.V)}).map MvPowerSeries.C ⊔ w442963.w165267 σ _ ↔
      G.constantCoeff ∈ Ideal.span {(p : e.w.V)} := fun G => by
    rw [← pow_one (_ ⊔ _), w442963.v998217]
    refine ⟨fun a => by simpa using a 0, fun a d => ?_⟩
    by_cases z : d = 0
    · simpa [z] using a
    · simp [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff d).1 z))]
  obtain ⟨χ, x1, rfl⟩ := lift ⟨v387606, h3⟩ (v014755 w845128) (v014755 u.1) O.ul (w442963.w469408 E.v.2) ((w552650 _).2 (by simp)) (MvPowerSeries.C.comp ξ) ψ
    fun r => (w552650 _).2 (by simp [show ξ (η r) = _ from DFunLike.congr_fun hξ r])
  have n0 : w237649 ξ (constantCoeff.comp χ) := w078764.1 (v864520 (w820050 h3).v269580 fun r => by simpa using (w552650 _).1 (x1 r))
  obtain ⟨i', f', w803227, -, fn⟩ := e.w369873.fn _ a w845128
  obtain ⟨w, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨m, b, r', hr⟩ := fn _ ((w432474 D C p e.v w (3 * M ^ 2) wt (mul_pos three_pos (pow_pos L.1 2)) (L.2.1.trans l)).2.2.2 e.w n f i' e.w285451
    ⟨w357546.1, w357546.2.1, fun γ g => w357546.2.2 γ (w912113 l g)⟩)
  refine ⟨(∑ l, b l • χ (r' l)) * χ (η (f₀ i')) ^ n, fun ev Q h' y F R v' r₁ => ?_⟩
  obtain ⟨y₂, F₃, r₂, sp⟩ := w140803 h3 L r R (pow_pos L.1 2) (L.2.2.pow_left 2) l
  obtain ⟨F₄, o₂, -⟩ := w083970 h3 L.2.1 r₂ v'
  obtain ⟨w850765, o₁, -⟩ := w083970 h3 L.2.1 r₁ v'
  obtain ⟨γ, g, rfl, -⟩ := (w976964 h3 L r₂).1 r₁
  obtain ⟨w005195, w161309, s', n'⟩ := w041507 s (w972745 sp)
  obtain ⟨w145493, s₂, -⟩ := O.on w005195 _ _ s'
  rw [w221738] at s₂
  have n₂ := n'.v913498 ((n0.v913498 w237649.v419109).v913498 ((w500106 χ ev).v913498 w237649.v419109))
  obtain rfl := E.inj w845128 u.1 O n₂ (w971033 s₂ o₂ fun f => n₂ _)
  refine ⟨(co _ _ _ o₁).1, ?_⟩
  have q : f y₂ / C.θ 3 y₂ i' ^ n = (∑ l, b l * ev (χ (r' l)) : e.w.V) := hr _ _ _ s'
  rw [w810182 L.2.1 w357546 g (w073508 (w238020 o₂)), map_mul, map_pow, map_sum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    show (ev (χ (η (f₀ i'))) : ℂ) = _ from (co _ _ _ o₂).2 i']
  simp only [map_smul, smul_eq_mul]
  rw [← q, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (w803227 _ _ _ s').1.2.1)]
end w457959

variable (ty : w090124) (nat : w670887) (w656176 : w366161) (fb : w920562) (w109143 : w476069.w781405) (w644784 : w460388) (red : w380013.w883958) (lx : w314186)
include ty nat w656176 fb w109143 w644784 red lx
theorem w420966 : w632955 fun e _ => w457959 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w568829 ty nat w656176 fb w109143 w644784 red D C g s
  obtain ⟨c2, -, h2⟩ := w042884 ty nat w656176 fb w109143 w644784 red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem w488423 (w432474 : w195365) : w967127 := fun D C g s => (w420966 ty nat w656176 fb w109143 w644784 red lx D C g s).imp fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).w488423 w432474 L u co⟩
theorem v585129 : w184742 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w420966 ty nat w656176 fb w109143 w644784 red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => w976964 E.v371353 L r, fun Q s _ => w178100 E.v371353 L r s,
    fun _ _ _ _ _ => w648059 E.v371353 L.2.1 r⟩, fun P h w384715 => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, w932978, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id w384715
  have a : w231902 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (w012341 lx (w400288 u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (w179757 a _).1).2 (w384863 f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := w354424 s
  rw [pow_one]
  have t := w777485 t p
  obtain ⟨x', Y, -, y, -, f'⟩ := o097893 (E.K ⊤) (v014755 u.1) E.w165243 x (w939312 (w321692 E.w113447 (w089824 t) fun _ _ => trivial) a) (w415937 f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.w384715 t w384715 s, fun _ => E.v584265 t w384715 s⟩⟩

end w581521.w438664.T
