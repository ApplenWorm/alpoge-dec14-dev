import P.M14407
import P.M13236

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w990750
open Matrix w559729 K A MvPowerSeries
open w933418 (w289150)
section
variable {n l p : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : w427199 n A}
theorem w051461 (h : w697109 φ G G' k) (h' : w697109 φ G' G'' k') : w697109 φ G G'' (k' * k) := by
  rw [w697109, ← mul_assoc, h', mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem w832757 (h : w697109 φ G G' k) (u : IsUnit k.det) : w697109 φ G' G k⁻¹ := by
  rw [w697109, ← mul_nonsing_inv_cancel_right _ G' u, h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem w193338 {Λ} {S : Subring A} (h : k ∈ w476069.G H Λ S) : k ∈ w476069.G H ⊤ ⊤ := (sup_le (w476069.w935568 fun ν _ _ _ => w476069.w202949
  (w476069.w553200 ν trivial trivial)) (w476069.w185369 fun _ a _ _ _ => w476069.w808477 (Λ := ⊤) (A := ⊤) a trivial trivial) : w476069.T H S ⊔ w476069.U H S Λ ≤ w476069.G H ⊤ ⊤) h
theorem w934556 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {ϖ : Aˣ} (h : ϖ.1 = p) : H.w857491 μ ϖ * w237790 p H μ A = (p : A) • 1 ∧
    w237790 p H μ A * H.w857491 μ ϖ = (p : A) • 1 := by
  rw [w237790, w692049.w555103.w857491, (commute_diagonal _ _).eq, and_self, diagonal_mul_diagonal, smul_one_eq_diagonal]
  refine congrArg _ (funext fun i => ?_)
  rw [← h, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add,
    Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (w i)).2), sub_add_cancel, _root_.zpow_one]
theorem w685942 {R : Type} [CommRing R] (h : w590302 p R) (f : Lift p φ) (s : Function.Surjective φ) (ι : A →+* R) (d : w927134 R) (x : A) :
    d (ι x) = 0 := v750018 h.2 fun k => by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨x, rfl⟩ := s x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f x)
    rw [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, map_add, ← nsmul_eq_mul, map_nsmul, Derivation.leibniz_pow,
      ← nsmul_add, nsmul_eq_mul, pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (add_mem (ih y) (Ideal.mul_mem_left _ _ (ih x)))
theorem w993321 {Λ} (h : w231902 H Λ k) : w231902 H ⊤ k := ⟨h.1, fun _ _ _ => trivial⟩
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q : w300491 e} {η : w427199 D.n (w119390 p)} {Λ : w476069.v574918 e.l}
  {c c' : w289150 e.w C e.s 3} {h h' b b' g : w427199 e.s.N e.K} {k k' : w427199 e.s.N ℂ} {G G' j : w427199 e.s.N e.W} {Y : w427199 e.s.N e.w.V}
variable (e) in
abbrev w292559 : w427199 e.s.N e.K →+* w427199 e.s.N ℂ := e.K.subtype.mapMatrix
variable (e) in
abbrev w364621 : w427199 e.s.N e.W →+* w427199 e.s.N e.K := e.W.subtype.mapMatrix
variable (e) in
abbrev v940888 : w427199 e.s.N e.K →+* w427199 e.s.N e.K := (e.σ : e.K →+* e.K).mapMatrix
theorem w337954 : Function.Injective (w292559 e) := Matrix.map_injective Subtype.val_injective
theorem w041526 {x x'} (r : v035323 P Q) (u : w588642 P c x (k * w321856 e Y)) (v : w588642 Q c x' k) (t : T e.toLoc (v157470 c) x x' Y) : w625294 P Q :=
  let ⟨π, s, y⟩ := t; ⟨r, c, x, x', k, _, π, Y, u, v, s, y⟩
theorem w153213 (n : w625294 P Q) : ∃ c x x' k Y, w588642 P c x (k * w321856 e Y) ∧ w588642 Q c x' k ∧ T e.toLoc (v157470 c) x x' Y :=
  let ⟨_, c, x, x', k, _, π, Y, u, v, s, y⟩ := n; ⟨c, x, x', k, Y, u, v, π, s, w803677 y _ _⟩
theorem w353656 {x} (u : w588642 P c x k) (g) : w588642 (P.v099498 g) c x (w292559 e g * k) :=
  let ⟨_, _, _, w, k, o⟩ := w506488 u; w373776 u.1 (by rw [Matrix.mul_assoc]; exact w911472 w g) k o
theorem w384742 (r : v035323 P Q) (g) : v035323 P (Q.v099498 g) ∧ v035323 (P.v099498 g) (Q.v099498 g) :=
  let ⟨P', Q', u, v, w⟩ := r; ⟨⟨P', Q'.v099498 g, u, w911472 v g, w⟩, P'.v099498 g, Q'.v099498 g, w911472 u g, w911472 v g, w⟩
theorem w374367 {S : w300491 e} (r : v035323 P Q) (u : Eq Q S) : v035323 P S := let ⟨P', Q', s, v, w⟩ := r; ⟨P', Q', s, v475396 (w237871 u) v, w⟩
theorem w018981 {S : w300491 e} (n : w625294 P Q) (u : Eq Q S) : w625294 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := w153213 n; w041526 (w374367 n.1 u) a (w400288 b u) t
theorem w683317 (q : b * v940888 e h * w364621 e G = (p : e.K) • h) (u : w697109 e.w836620 G' G j) :
    b * v940888 e (h * w364621 e j) * w364621 e G' = (p : e.K) • (h * w364621 e j) := by
  rw [map_mul, ← smul_mul_assoc, ← q, mul_assoc _ (w364621 e G), ← map_mul (w364621 e), u, map_mul, ← mul_assoc, ← mul_assoc]
  rfl
theorem w490573 : IsRegular (p : e.K) := e.hϖ ▸ e.ϖ.isUnit.isRegular
variable (P h b c G) in
def w309980 (x : c.R →+* e.W) : Prop := h ∈ w476069.G e.H ⊤ ⊤ ∧ w588642 P c (e.ι.comp x) (w292559 e h) ∧ w664428 p e.H (v157470 c) e.w836620 x G ∧
  b * v940888 e h * w364621 e G = (p : e.K) • h
theorem w309980.mk {x} (m : w309980 P c h b G x) : w704268 P h b := ⟨m.1, c, x, m.2.1, _, G, w384715 m.2.1.1, m.2.2⟩

variable (E : w199358 e)
include E
theorem w199358.w383109 (m : w704268 P h b) : ∃ c G x, w309980 P c h b G x :=
  let ⟨u, c, x, a, _, G, f, v, w⟩ := m; ⟨c, G, x, u, a, (E.v777704 a.1 f).1 v, w⟩
theorem w199358.v905798 {R : Type} [CommRing R] (τ : e.W →+* R) {g : w427199 e.s.N R} (m : g ∈ w476069.G e.H Λ ⊤) : w231902 e.H Λ g ∧ g⁻¹ ∈ w476069.G e.H Λ ⊤ ∧
    ∀ {S : Type} [CommRing S] (φ : R →+* S), φ.mapMatrix g ∈ w476069.G e.H Λ ⊤ :=
  let ⟨_, a, u⟩ := E.G; have u := map_natCast τ _ ▸ u.map τ
  ⟨(a.aut u m).1, (a.aut u m).2, fun φ => w476069.w558780 φ (a.two u) m⟩
theorem w199358.w942977 : g ∈ w476069.G e.H Λ e.W.toSubring ↔ ∃ j ∈ w476069.G e.H Λ ⊤, w364621 e j = g :=
  let ⟨_, a, u⟩ := E.G; (w476069.w412881 (H := e.H) e.W.toSubring (a.two (R := e.W) u) Λ).symm ▸ Iff.rfl
theorem w199358.v467982 (a : w231902 e.H ⊤ j) (m : w292559 e (w364621 e j) ∈ w476069.G e.H ⊤ ⊤) : j ∈ w476069.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; b.desc (e.K.subtype.comp e.W.subtype) u a m
theorem w199358.w305471 {x x' : c.R →+* e.W} (m : c ∈ e.𝒜 3) (y : w568236 e.H (v157470 c) (Ideal.span {(p : e.W)}) x x' j) : j ∈ w476069.G e.H ⊤ ⊤ :=
  let ⟨_, b, u⟩ := E.G; let ⟨s, t, _⟩ := ((E.K ⊤).ty _ _ _ (v014755 m) _ _ _ _ _ E.v592540 y.1).2 j y; b.w305471 u s (E.w382937 ▸ t)
theorem w199358.w844159 {R : Type} [CommRing R] {m} {a : w151962 e.s.N m R} (o : a.v364617 p e.H e.μ Λ) {x x'} (t : T e.toLoc a x x' Y) :
    k * w321856 e Y⁻¹ * w321856 e Y = k ∧ k * w321856 e Y * w321856 e Y⁻¹ = k := by
  have u := w433939 (t.v905798 E.v (E.K Λ) o).1
  simp only [mul_assoc, ← map_mul, nonsing_inv_mul _ u, mul_nonsing_inv _ u, map_one, mul_one, and_self]
theorem w199358.v481252 {u} (n : w625294 P Q) (v : w588642 (Q.v475459 η) c' u k) : ∃ u' Y, w588642 (P.v475459 η) c' u' (k * w321856 e Y) ∧ T e.toLoc (v157470 c') u' u Y := by
  obtain ⟨c, x, x', h, Y, a, a', t⟩ := w153213 n
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', rfl, rfl, q, r⟩ := E.w059037 a' v
  obtain ⟨z', Z, rfl, s, w087246⟩ := t.up E.v (E.K ⊤) (v014755 m) o.w173738 o.ul
  obtain ⟨Y', s', w105579⟩ := s.v105279 E.v (E.K ⊤) (v014755 v.1) o'.w173738
  exact ⟨_, Y', r P z' _ _ n.1 ((w078764.1 s.v269580).v913498 w237649.v419109) a (by
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, w087246, w105579, map_mul, map_mul, ← mul_assoc, q, mul_assoc]), s'⟩
theorem w199358.w456755 {u} (n : w625294 P Q) (v : w588642 Q c' u k) : ∃ u' Y, w588642 P c' u' (k * w321856 e Y) ∧ T e.toLoc (v157470 c') u' u Y :=
  w578897 P ▸ E.v481252 n ((w578897 Q).symm ▸ v)
theorem w199358.trans {S : w300491 e} (n : w625294 P Q) (n' : w625294 Q S) : w625294 P S :=
  let ⟨_, _, _, _, _, a, b, t⟩ := w153213 n'; let ⟨_, _, a', t'⟩ := E.w456755 n a
  w041526 (w436521 E.v371353 n.1 n'.1) (by rwa [map_mul, ← mul_assoc]) b (t'.trans E.v (E.K ⊤) (v014755 a.1) t)
theorem w199358.w432474 {x x'} (n : w625294 P Q) (u : w588642 P c x k) (v : w588642 Q c x' k') (t : T e.toLoc (v157470 c) x x' Y) : k = k' * w321856 e Y := by
  obtain ⟨z, Z, a, s⟩ := E.w456755 n v
  obtain ⟨rfl, rfl⟩ := E.w400288 u a (((w078764.1 t.v269580).v913498 w237649.v419109).v913498 ((w078764.1 s.v269580).v913498 w237649.v419109))
  rw [s.v584265 E.v (E.K ⊤) (v014755 v.1) t]
theorem w199358.w702260 {x u} (m : w309980 P c h b G x) (i : η ∈ e.w611110) (v : w588642 (P.v475459 η) c' u k) :
    ∃ x' j G', u = e.ι.comp x' ∧ j ∈ w476069.G e.H ⊤ ⊤ ∧ w309980 (P.v475459 η) c' (h * w364621 e j) b G' x' := by
  obtain ⟨m1, w066881, w894543, w258653⟩ := m
  obtain ⟨k₁, w456038, -, w475049⟩ := (E.hk P c _ _ w066881 η i).2 _ _ _ v
  obtain ⟨M, f, m, z, φ, φ', Γ, Γ', α, o, o', s, rfl, q, -⟩ := E.w059037 w066881 v
  obtain ⟨w, rfl, rfl⟩ := E.w332789 m w066881.1 o s
  obtain ⟨F, f1, -⟩ := (E.fb _ f m w).1
  obtain ⟨G', f2, -⟩ := (E.fb _ c' v.1 (w.comp φ')).1
  have a := w179757 o'.aut w
  obtain rfl : k = w292559 e (h * w364621 e (Γ.map w * (Γ'.map w)⁻¹)) := by
    rw [map_mul, map_mul, map_mul, ← mul_assoc, show w292559 e h * w292559 e (w364621 e (Γ.map w)) = k * w292559 e (w364621 e (Γ'.map w)) from q, mul_assoc,
      ← map_mul, ← map_mul, mul_nonsing_inv _ (w433939 a), map_one, map_one, mul_one]
  rw [map_mul, mul_assoc] at w475049
  have j := E.v467982 (w939312 (w179757 o.aut w) (w860305 a)) (inv_eq_left_inv (((E.v905798 e.W.subtype m1).1.1.1.map (w292559 e)).mul_left_cancel
    (w475049.symm.trans (mul_one _).symm)) ▸ (E.v905798 (e.K.subtype.comp e.W.subtype) (w193338 w456038)).2.1)
  exact ⟨_, _, G', rfl, j, mul_mem m1 ((E.v905798 (.id _) j).2.2 _), v, f2,
    w683317 w258653 (w051461 (w832757 (o'.fb w F G' f1 f2) (w433939 a)) (o.fb w F G f1 w894543))⟩
theorem w199358.w247121 {x} (m : w309980 P c h b G x) : ∃ j ∈ w476069.G e.H ⊤ ⊤, h⁻¹ * b * v940888 e h = w364621 e j * e.H.w857491 e.μ e.ϖ := by
  obtain ⟨m1, w066881, w894543, w258653⟩ := m
  obtain ⟨g, a, q⟩ := ((E.fb _ c w066881.1 x).2 G w894543).1
  obtain ⟨Y, y, q'⟩ := w894543
  obtain ⟨g₀, g1, g2⟩ := e.w369873.inr 3 c w066881.1 _ (e.ι.comp x) (w384715 w066881.1)
  obtain ⟨d1, d2⟩ := w934556 (w569586 e.tow681938) e.hϖ
  have w087246 : w364621 e G = w237790 p e.H e.μ e.K * w364621 e g := by rw [q, map_mul, ← w449680 e.W.subtype]; rfl
  have : w292559 e (w364621 e g) = w292559 e (e.H.w857491 e.μ e.ϖ * w364621 e Y) * g₀ := w766342 (.of_ne_zero (Nat.cast_ne_zero.2 (v387606 (p := p)).ne_zero)) (by
    rw [← mul_smul_comm, ← g2, show (p : ℂ) • w292559 e (w364621 e g) = w292559 e ((p : e.K) • w364621 e g) from rfl, ← smul_one_mul, ← d1, mul_assoc,
      ← w087246, q', map_mul (w364621 e), ← mul_assoc, map_mul]
    rfl)
  have j := E.v467982 a (this ▸ mul_mem ((E.v905798 e.W.subtype (mul_mem (w476069.w202949 (w476069.w553200 _ trivial trivial))
    ((E.v905798 (.id _) (E.w305471 w066881.1 y)).2.2 _))).2.2 _) g1)
  refine ⟨_, (E.v905798 (.id _) j).2.1, w766342 w490573 ?_⟩
  rw [← mul_smul_one, ← d2, ← mul_one (w237790 _ _ _ _), ← map_one (w364621 e), ← mul_nonsing_inv _ (w433939 a), map_mul, ← mul_assoc (w237790 _ _ _ _),
    ← w087246, mul_assoc (w364621 e G), ← mul_assoc, mul_assoc h⁻¹, mul_assoc h⁻¹, w258653, mul_smul_comm,
    nonsing_inv_mul _ (w433939 (E.v905798 e.W.subtype m1).1), smul_one_mul]
theorem w199358.w067924 {x x'} (m : w309980 P c h b G x) (m' : w309980 Q c' h' b' G' x') (r : v035323 P Q) : ∃ z, ∃ j ∈ w476069.G e.H ⊤ ⊤, ∃ F, ∃ Y ∈ w476069.G e.H ⊤ ⊤,
    w309980 Q c (h' * w364621 e j) b' F z ∧ T e.toLoc (v157470 c) (e.ι.comp x) (e.ι.comp z) (Y.map e.ι) ∧ w697109 e.w836620 G F Y := by
  obtain ⟨u, k, v, n⟩ := w622779 E.v371353 m.2.1 r m'.2.1
  obtain ⟨z, j, F, rfl, w630743, w⟩ := E.w702260 m' w916645 ((w578897 Q).symm ▸ v)
  obtain ⟨Y, y, -⟩ := ((E.K ⊤).ty _ _ _ (v014755 v.1) _ _ _ _ _ E.v592540 (E.v144078 n)).1
  exact ⟨z, j, w630743, F, Y, E.w305471 v.1 y, w578897 Q ▸ w, E.t y, ((E.fb _ c v.1 x).2 G m.2.2.1).2 z F Y w.2.2.1 y⟩
theorem w199358.v745273 (m : h ∈ w476069.G e.H ⊤ ⊤) (q : b * g = (p : e.K) • h) : IsUnit b ∧ IsUnit g :=
  have := (isUnit_iff_isUnit_det _).1 (q ▸ e.hϖ ▸ (E.v905798 e.W.subtype m).1.1.1.smul e.ϖ : IsUnit (b * g))
  by rwa [det_mul, IsUnit.mul_iff, ← isUnit_iff_isUnit_det, ← isUnit_iff_isUnit_det] at this

omit E
variable (ty : w090124) (nat : w670887) (w656176 : w366161) (fb : w920562) (w109143 : w476069.w781405) (w644784 : w460388) (red : w883958)
include ty nat w656176 fb w109143 w644784 red
theorem w042884 : w049651 := fun D C g s => (w568829 ty nat w656176 fb w109143 w644784 red D C g s).imp fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := w153213 n
    refine ⟨w041526 (w178935 E.v371353 n.1) ((E.w844159 (v014755 u.1) t).2.symm ▸ v) u (t.symm E.v K (v014755 u.1)), fun S w => w.elim (E.trans n) (w018981 n),
      fun η i => ?_, fun g => w041526 (w384742 n.1 g).2 (by rw [mul_assoc]; exact w353656 u g) (w353656 v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.v481252 n w
      exact w041526 (E.w156232 P Q n.1 η (w121368 i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.w456755 n a'
    obtain ⟨j, w630743, w367541, w030712⟩ := (E.hk P c _ _ a 1 w916645).2 _ _ _ ((w578897 P).symm ▸ w)
    have r : h⁻¹ * h' * (w321856 e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← w030712, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := w304167 w367541 (w433939 (E.v905798 (e.K.subtype.comp e.W.subtype) (w193338 w630743)).1).isRegular
      (inv_eq_right_inv r ▸ v165967 f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.w199536 E.v K (v014755 w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact w169192 E.v371353 w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.w383109 m
  have u := m.2.1
  have o := v014755 u.1
  have d := fun {g} (m : g ∈ w476069.G e.H ⊤ (⊤ : Subring e.K)) => w433939 (E.v905798 e.W.subtype m).1
  refine ⟨w041526 ?_ (by rwa [map_one, mul_one]) u (.v419109 E.v K o _), (E.w247121 m).elim fun j w => ⟨_, E.w942977.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => w309980.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact w353656 u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := w506488 u
    exact w583579 (w623584 w) (w623584 w) k (w669257.v419109 (w238020 o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, w630743, w⟩ := E.w702260 m i w
    exact ⟨_, w.mk, _, E.w942977.2 ⟨j, w630743, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = v940888 e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.v905798 e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.w383109 m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, w630743, F, Y, w223984, w, t, q⟩ := E.w067924 m m' n.1
      obtain rfl : h = h' * w364621 e j * w364621 e Y := w337954 ((E.w432474 n u w.2.1 t).trans (map_mul (w292559 e) _ (w364621 e Y)).symm)
      have s := w683317 w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.v905798 (.id _) (mul_mem w630743 w223984)
      exact ⟨(E.v745273 m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.w942977.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (w433939 i.1), map_one, mul_one]⟩
    obtain ⟨z, j, w630743, F, Y, w223984, w, t, -⟩ := E.w067924 m m' r
    have i := mul_mem w.1 ((E.v905798 (.id _) w223984).2.2 e.W.subtype)
    have s : ∀ g, w292559 e g * w292559 e (h' * w364621 e j) * w321856 e (Y.map e.ι) = w292559 e (g * (h' * w364621 e j * w364621 e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (w364621 e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.v905798 e.W.subtype i).2.1, w041526 (w384742 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (w353656 w.2.1 _) t⟩, fun g n => by
        rw [w337954 ((E.w432474 n.2 u (w353656 w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.w656176 E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := w496615 E.v371353 u (w078764.1 t.v269580) (w292559 e h * w321856 e Y⁻¹)
  refine ⟨Q, c, x', _, w041526 r ((E.w844159 o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = w292559 e h * w321856 e Y⁻¹ * w321856 e Y from (E.w844159 o t).1.symm, mul_assoc _ (w321856 e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.v905798 e.W.subtype m.1).1.1.1.map (w292559 e)).mul ((w860305 (t.v905798 E.v K o).1).1.1.map (w321856 e))))]⟩

theorem w739387 (w588121 : w054577) (w005201 : w431382) : w771909 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w568829 ty nat w656176 fb w109143 w644784 red D C g s
  obtain ⟨c2, -, h2⟩ := w588121 _ _ g.H g.hH.1
  obtain ⟨w915672, -, h3⟩ := w005201 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + w915672, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, w450000, rfl⟩ i ⟨j, w271445, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, w894543, w258653⟩ := E.w383109 m
  obtain ⟨k, w456038, rfl⟩ := E.w942977.1 w450000
  obtain ⟨j, w630743, rfl⟩ := E.w942977.1 w271445
  have w := w644784.2 p e.toLoc
  have w075445 := (E.v905798 (.id _) w456038).1
  have w934057 := (E.v905798 (.id _) w630743).1
  obtain ⟨n, a, o, w857491, w156992, w586492⟩ := h2 Λ p _ v387606 (by omega) (w569586 e.tow681938) _ e.w836620 _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, w860305 w934057, rfl⟩
  have cm : w697109 e.w836620 (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.v745273 m1 w258653).1.mul_left_cancel (show _ * w364621 e _ = _ * w364621 e _ by
      rw [w586492, map_mul, ← mul_assoc, w258653, map_mul, show w364621 e (k.map e.w836620) = v940888 e (w364621 e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (w433939 (E.v905798 e.W.subtype i).1), mul_assoc (h * w364621 e k),
        show (h * w364621 e k)⁻¹ * b * v940888 e (h * w364621 e k) = _ from q, map_mul, show w364621 e (w237790 p e.H e.μ e.W) = _ from w449680 _,
        mul_assoc (h * w364621 e k), mul_assoc (w364621 e j), ← mul_assoc (e.H.w857491 _ _), (w934556 (w569586 e.tow681938) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (w433939 w934057), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, w207706, w816711⟩, Y, y, w337210⟩, -⟩ := h3 ⊤ p _ v387606 (by omega) (w569586 e.tow681938) _ _ _ (v014755 u.1) _ n e.w836620 a.φ x G a.G k⁻¹ w857491
    (E.w382937 ▸ inferInstance) w894543 (o.wn.imp fun _ t => ⟨w993321 t.1, t.2⟩) (w860305 w075445) (w832757 cm (w433939 w075445))
  obtain ⟨Q, r, v⟩ := w496615 E.v371353 u (w078764.1 (E.t y).v269580) (w292559 e (h * w364621 e k) * w292559 e (w364621 e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(w156992 i).1, w857491.2.2.1 i⟩, w857491.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, w384715 u.1, w207706, w816711⟩, _, i, Q, w041526 r (by
    rwa [show w321856 e (Y.map e.ι) = w292559 e (w364621 e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from w337210, mul_assoc, ← map_mul, mul_nonsing_inv _ (w433939 w075445), map_one, mul_one]) v (E.t y), v⟩, rfl⟩

theorem w371900 (w120220 : w711959) : w787922 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := w568829 ty nat w656176 fb w109143 w644784 red D C g s
  obtain ⟨c2, -, h2⟩ := w120220 _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, w156992, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, w207706, w816711⟩, h, i, P, w962180, u⟩ Z ρ z w283547 r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := w644784.2 p e.toLoc
  have w075445 : w231902 e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, w855738, w457948, t, fl⟩ := T.w656176 E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (w283547 i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.v105279 E.v (E.K ⊤) (v014755 u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (v014755 u.1) fun i =>
    h2 Λ p _ v387606 (by omega) (w569586 e.tow681938) _ _ a o _ _ _ _ ⊤ n e.w836620 a.φ (.id _) F a.G G _ (w219399 e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (w156992 i).2, pc⟩ ⟨1, K.v122109 o (w612098 v387606 E.v371353 o.pad.1) a.φ, (one_mul _).symm⟩ w207706
      (w832757 w816711 (w433939 w075445)) _ (w685942 o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := w496615 E.v371353 u (w078764.1 t'.v269580) (w292559 e h * w321856 e Y⁻¹ * w321856 e (κ.map ev))
  have n' : w625294 Q U := E.trans w962180 (w041526 r (by
    rw [w769529 (w433939 w075445), w769529 (w433939 w075445)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (w433939 (w179757 w075445 (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 w075445 ev)), map_mul, ← mul_assoc, (E.w844159 o t).1]) v t')
  obtain ⟨y, b, F', s, w091031, -⟩ := w506488 v
  obtain ⟨_, w320304, w145921⟩ := E.G
  have ay := t.v905798 E.v K o
  have gi := mul_mem ((E.v905798 e.W.subtype i).2.2 e.K.subtype) ((E.v905798 e.ι (E.v905798 e.ι (w320304.w305471 (map_natCast e.ι _ ▸ w145921.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have w552650 : v974137 I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (w457948 f)
  refine ⟨_, ev, _, w091031, w018981 n' s, ⟨(w018981 n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (v527400 (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, w400288 v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.w368920 _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => w233179 _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using w552650 (.C (constantCoeff f)), fun j => by
        simp [(w156992 j).1]⟩ ⟨w233179 _, fun _ => rfl⟩) (.C x)
  · refine (v456779.1 (by simpa using Ideal.mem_span_singleton.1 (w457948 (X j)))).trans (w855738.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ w283547 i)
    rw [u, v176317]
    exact r1
  rwa [show e.C h = w292559 e h * w321856 e Y⁻¹ * w321856 e Y from (E.w844159 o t).1.symm, mul_assoc _ (w321856 e Y),
    nonsing_inv_mul_cancel_left _ _ (w433939 (E.v905798 (e.K.subtype.comp e.W.subtype) gi).1)]

end w581521.w380013.w990750
