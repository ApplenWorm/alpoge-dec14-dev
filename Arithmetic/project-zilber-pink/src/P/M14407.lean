import P.M90463
import P.M15574

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w990750
open Matrix w559729 K A
open w933418 (w940399 v159054 v083616 w289150)
variable {D : w063846} {C : D.v410370} {p d M M' M'' : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q : w300491 e} {α : w427199 D.n ℚ} {η : w427199 D.n (w119390 p)}
  {a : w289150 e.w C e.s M} {b : w289150 e.w C e.s M'} {c c' : w289150 e.w C e.s 3} {h h' : w427199 e.s.N ℂ} {φ : b.R →+* a.R} {Γ : w427199 e.s.N a.R}

variable (e) in
abbrev w321856 : w427199 e.s.N e.w.V →+* w427199 e.s.N ℂ := e.w.V.subtype.mapMatrix
variable (a) in
def v157470 : w151962 e.s.N e.s.m a.R := e.v157470 a (Classical.epsilon (w933418.Lift a))
theorem w384715 (m : a ∈ e.𝒜 M) : w933418.Lift a (Classical.epsilon (w933418.Lift a)) := Classical.epsilon_spec (w305302 e m)
theorem v014755 (m : a ∈ e.𝒜 M) : (v157470 a).v364617 p e.H e.μ ⊤ := w219399 e m (w384715 m)
variable (e) in
structure w199358 : Prop where
  K : ∀ Λ, w613442 p e.H e.μ Λ
  fb : ∀ M, ∀ a ∈ e.𝒜 M, ∀ x, (∃! G, w664428 p e.H (v157470 a) e.w836620 x G) ∧ ∀ G, w664428 p e.H (v157470 a) e.w836620 x G → w102026 p e.H e.μ ⊤ G ∧
    ∀ x' G' Y, w664428 p e.H (v157470 a) e.w836620 x' G' → w568236 e.H (v157470 a) (Ideal.span {(p : e.W)}) x x' Y → w697109 e.w836620 G G' Y
  G : ∃ c, w239167 e.H c ∧ IsUnit (c.factorial : e.W)
  w644784 : w460388
  hk : ∀ (P : w300491 e) c x h, w588642 P c x h → ∀ η ∈ e.w611110, (∃ c' x' h', w588642 (P.v475459 η) c' x' h') ∧
    ∀ c' x' h', w588642 (P.v475459 η) c' x' h' → ∃ k ∈ w476069.G e.H ⊤ e.w.V.toSubring, w925180 e.H e.μ k ∧ h = h' * k
  w156232 : ∀ P Q : w300491 e, v035323 P Q → ∀ η ∈ w234091 D p, v035323 (P.v475459 η) (Q.v475459 η)
theorem w568829 (ty : w090124) (nat : w670887) (w656176 : w366161) (fb : w920562) (w109143 : w476069.w781405) (w644784 : w460388) (red : w883958) : w632955 fun e _ => w199358 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := v457408 ty nat w656176 _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨w915672, h3⟩ := w320304 w109143 g.hH.1
  obtain ⟨w905775, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + w915672 + w905775, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := w644784.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ v387606 (by omega) (w569586 e.tow681938), fun M a m x => (h2 ⊤ p _ v387606 (by omega) (w569586 e.tow681938) _ _ _ (v014755 m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨w915672, h3, w459257 v387606 (by omega) w.2.1⟩, w644784,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (a b φ Γ) in
structure w878349 (α : w427199 D.n ℚ) : Prop where
  aut : w231902 e.H ⊤ Γ
  w173738 : w027302 e.toLoc (v157470 a) (v157470 b) φ Γ
  ul : w650785 p φ
  fb : ∀ x G G', w664428 p e.H (v157470 a) e.w836620 x G → w664428 p e.H (v157470 b) e.w836620 (x.comp φ) G' → w697109 e.w836620 G G' (Γ.map x)
  on : ∀ x y E, a.w662836 x y E → ∃ E', b.w662836 (x.comp φ) (v159054 α y) E' ∧ E' * v083616 α = w321856 e (Γ.map x) * E
theorem w971033 {x x' y E E'} (u : a.w662836 x y E) (v : a.w662836 x' y E') (n : w237649 x x') : x = x' :=
  ((a.w739387 x y E u y).1 (w925025 (w238020 u))).unique ⟨⟨E, u⟩, w237649.v419109⟩ ⟨⟨E', v⟩, n⟩
theorem v704198 {x x' : a.R →+* e.w.V} (n : w237649 x x') : ∃ π : e.w.V, e.v.ν π < 1 ∧ π ∣ p ∧ v974137 (Ideal.span {π}) x x' := by
  obtain ⟨f, hf, ht⟩ := a.w368920
  letI := f.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin e.s.m) (ZMod p)) (a.R ⧸ Ideal.span {(p : a.R)}) := hf
  obtain ⟨k, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := MvPolynomial (Fin e.s.m) (ZMod p))
    (S := a.R ⧸ Ideal.span {(p : a.R)})).1 inferInstance
  choose r hr using fun i => Ideal.Quotient.mk_surjective (g (.X i))
  obtain ⟨π, c, d, d'⟩ := w382937 (e := e.toLoc) p fun i => x' (Sum.elim a.t r i) - x (Sum.elim a.t r i)
  have z : ∀ y : a.R →+* e.w.V, ∀ s ∈ Ideal.span {(p : a.R)}, (Ideal.Quotient.mk (Ideal.span {π})).comp y s = 0 := fun y s m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.span_singleton_le_span_singleton.2 d (w084451 y (Ideal.mem_map_of_mem y m)))
  have q : ∀ i, Ideal.Quotient.lift _ _ (z x') (Ideal.Quotient.mk _ (Sum.elim a.t r i)) =
      Ideal.Quotient.lift _ _ (z x) (Ideal.Quotient.mk _ (Sum.elim a.t r i)) := fun i =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (d' i))
  have : Ideal.Quotient.lift _ _ (z x') = Ideal.Quotient.lift _ _ (z x) := (RingHom.cancel_right (f := g.toRingHom) hg).1
    (MvPolynomial.ringHom_ext' (MvPolynomial.ringHom_ext' (RingHom.ext_zmod _ _) fun i => by
      have := q (.inl i)
      rwa [Sum.elim_inl, ← ht, show f (.X i) = g (.C (.X i)) from (g.commutes _).symm] at this) fun i => by
      have := q (.inr i)
      rwa [Sum.elim_inr, hr] at this)
  exact ⟨π, c.elim (fun u => by rw [u, v176317]; exact v527400 (e := e.toLoc)) fun ⟨i, u⟩ => u ▸ w078764.2 n _, d, fun s =>
    Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))⟩
theorem w578897 (P : w300491 e) : P.v475459 1 = P := congrArg (w300491.mk P.y · P.E) (mul_one _)
theorem w916645 : 1 ∈ e.w611110 := ⟨1, 1, 1, w932978, w150567, by rw [w410623, mul_one], fun _ _ _ _ _ _ =>
  ⟨1, one_mem _, by rw [w501138, Matrix.mul_one, Matrix.one_mul]⟩⟩
theorem w121368 (m : η ∈ e.w611110) : η ∈ w234091 D p := let ⟨_, _, _, k, u, v, _⟩ := m; v ▸ w893178 (w803180 u) k.1
theorem w328464 (h3 : 3 < p) (u : w940399 D D d α) (k : η ∈ w784683 D p (3 * (d * d))) : w342685 p α * (η * w342685 p α⁻¹) ∈ w784683 D p 3 := by
  have s : ∀ κ ∈ w784683 D p (3 * (d * d)), w929197 3 (w342685 p α * (κ * w342685 p α⁻¹)) 1 := fun κ k => by
    have := w211629 u.1 u.1 (fun _ => w228848 u) (fun _ => w228848 (w991288 u)) k.2.1
    rwa [one_mul, w735497 u] at this
  refine ⟨w893178 (w803180 u) (w893178 k.1 (w803180 (w991288 u))), s _ k, w396064.2 fun q => ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, w803080 u, inv_eq_right_inv (w753809 u), mul_assoc]
  exact (w206640.1 (s _ (w520097 h3 k)) q).w471698 (w968726 q 3) w701782

variable (E : w199358 e)
include E
theorem w199358.v371353 : 3 < p := (E.K ⊤).hp.2
theorem w199358.v : w590302 p e.w.V := (E.w644784.2 p e.toLoc).2.2.1
theorem w199358.v204373 : w590302 p e.W := (E.w644784.2 p e.toLoc).2.1
theorem w199358.v592540 : w544874 p (Ideal.span {(p : e.W)}) p := w612098 v387606 E.v371353 E.v204373
theorem w199358.w382937 : IsLocalRing.maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, h⟩ := (E.w644784.2 p e.toLoc).1.2; h.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem w199358.v144078 {R : Type} [CommRing R] {x x' : R →+* e.W} (n : w237649 (e.ι.comp x) (e.ι.comp x')) : v974137 (Ideal.span {(p : e.W)}) x x' :=
  fun f => E.w382937 ▸ fun u => (w078764.2 n f).not_ge ((map_one e.v.ν).ge.trans (v456779.1 ((map_sub e.ι _ _ ▸ u.map e.ι :).dvd (a := 1))))
theorem w199358.t {R : Type} [CommRing R] {m : ℕ} {a : w151962 e.s.N m R} {x x' : R →+* e.W} {Y} (y : w568236 e.H a (Ideal.span {(p : e.W)}) x x' Y) :
    T e.toLoc a (e.ι.comp x) (e.ι.comp x') (Y.map e.ι) := ⟨p, w820050 E.v371353, w378780 _ y (w084451 _)⟩
theorem w199358.v777704 (m : a ∈ e.𝒜 M) {ψ} (f : w933418.Lift a ψ) {x G} : w664428 p e.H (e.v157470 a ψ) e.w836620 x G ↔ w664428 p e.H (v157470 a) e.w836620 x G :=
  have l := (E.w644784.2 p e.toLoc).2.2.2.1
  ⟨w280671 e (E.K ⊤) m f (w384715 m) E.v204373 l, w280671 e (E.K ⊤) m (w384715 m) f E.v204373 l⟩
theorem w199358.w628036 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (l : 3 ∣ M) {g} (c : d.Coprime p) (u : w940399 D D d α) (o : w933418.Over a b φ g α) :
    w878349 a b φ g.1 α := by
  have w109143 : w231902 e.H ⊤ g.1 := ⟨⟨g.isUnit, fun x => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 x)⟩, fun _ _ _ => trivial⟩
  have fl : ∀ i, w373940 e.H (v157470 a) (v157470 b) (a.d i) (RingHom.id _) φ g.1 := fun i => by
    have : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
    have q := o.1 i
    rw [← this, ← e.hH.2.1] at q
    exact q
  have w173738 : w027302 e.toLoc (v157470 a) (v157470 b) φ g.1 := fun A _ => (E.K ⊤).nat _ _ _ (v014755 m) A _ _ _ ⊤ φ _ (v014755 m') fl
  refine ⟨w109143, w173738, fun A _ I π x y d => (E.K ⊤).w448990 (v014755 m) d (v014755 m') w109143 (fun i j t => o.2.1 i j (by
    have := e.hH.2.2 i; have := e.hH.2.2 j; rw [Fin.lt_def]; omega)) fl x y, fun x G G' f f' => ?_, fun x y F k => ?_⟩
  · obtain ⟨ψ, p1, p2, w042049⟩ := e.w369873.nat M M' a m b m' φ g α d c u o _ (w384715 m')
    obtain ⟨Y, y, rfl⟩ := (E.v777704 m p1).2 f
    obtain ⟨Y', y', rfl⟩ := f'
    have := w173738 _ _ _ (x.comp ψ) (e.w836620.comp x) Y Y' E.v592540 y.1 (w803677 y _ _) (by
      rw [show (x.comp ψ).comp φ = _ from congrArg x.comp p2]; exact y')
    refine (mul_assoc _ _ _).trans ((congrArg (Y' * ·) ((map_mul x.mapMatrix _ _).symm.trans ((congrArg x.mapMatrix w042049).trans
      (map_mul _ _ _)))).trans ?_)
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) this).trans (mul_assoc _ _ _))
  · obtain ⟨F₀, F', u, u', w⟩ := o.2.2.2 x y F k
    rw [w823089 E.v371353 l u k, Nat.cast_one, one_smul] at w
    exact ⟨F', u', w⟩
theorem w199358.comp {c : w289150 e.w C e.s M''} {φ' Γ'} (m : b ∈ e.𝒜 M') (o : w878349 a b φ Γ 1) (o' : w878349 b c φ' Γ' α) :
    w878349 a c (φ.comp φ') (Γ'.map φ * Γ) α := by
  have q : ∀ {A : Type} [CommRing A] (x : a.R →+* A), (Γ'.map φ * Γ).map x = Γ'.map (x.comp φ) * Γ.map x := fun _ => Matrix.map_mul
  refine ⟨w939312 (w179757 o'.aut φ) o.aut, fun A _ I π x x' Y Y' d n y y' => ?_, fun A _ I π x y d n => ?_, fun x G G' f f' => ?_,
    fun x y F k => ?_⟩
  · obtain ⟨Z, z, -⟩ := ((E.K ⊤).ty _ _ _ (v014755 m) A I π (x.comp φ) (x'.comp φ) d fun f => n (φ f)).1
    rw [q, q, ← mul_assoc, o'.w173738 A I π _ _ Z Y' d (fun f => n (φ f)) z y', mul_assoc, o.w173738 A I π x x' Y Z d n y z, mul_assoc]
  · obtain ⟨z, w617143, rfl⟩ := o'.ul A I π (x.comp φ) y d n
    obtain ⟨w, w247127, rfl⟩ := o.ul A I π x z d w617143
    exact ⟨w, w247127, rfl⟩
  · obtain ⟨Z, z, -⟩ := (E.fb _ b m (x.comp φ)).1
    rw [w697109, q, ← mul_assoc, o'.fb _ Z G' z f', mul_assoc, o.fb x G Z f z, Matrix.map_mul, mul_assoc]
  · obtain ⟨F', u, w⟩ := o.on x y F k
    rw [w221738] at u
    obtain ⟨F'', u', w'⟩ := o'.on _ y F' u
    exact ⟨F'', u', by rw [w', q, map_mul, Matrix.mul_assoc, ← w, w501138, Matrix.mul_one]⟩
theorem w199358.inj (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : w878349 a b φ Γ α) {x x' : a.R →+* e.w.V} (n : w237649 x x')
    (z : x.comp φ = x'.comp φ) : x = x' :=
  let ⟨_, u, v, w⟩ := v704198 n; w990750.inj E.v (E.K ⊤) (v014755 m) (v014755 m') o.ul u v w z
theorem w199358.w332789 (m : a ∈ e.𝒜 M) (m' : b ∈ e.𝒜 M') (o : w878349 a b φ Γ α) {z : a.R →+* e.w.V} {x} (u : z.comp φ = e.ι.comp x) :
    ∃ w, z = e.ι.comp w ∧ w.comp φ = x := by
  obtain ⟨y, n⟩ := w462014 E.w644784 w726954.w895915 e.toLoc a.t ⟨a.w589363, a.w619158⟩ a.w368920 z
  obtain ⟨w, w247127, rfl⟩ := o.ul _ _ _ y x E.v592540 (w988352 (E.v144078 (u ▸ fun f => n (φ f))))
  exact ⟨w, E.inj m m' o ((n.v913498 w237649.v419109).v913498 (w078764.1 (v864520 (w820050 E.v371353).v269580 fun f =>
    w084451 e.ι (map_sub e.ι _ _ ▸ Ideal.mem_map_of_mem e.ι (w247127 f) :)))) u, rfl⟩
theorem w199358.w400288 {x x'} (u : w588642 P c x h) (v : w588642 P c x' h') (n : w237649 x x') : x = x' ∧ h = h' := by
  obtain ⟨y, a, F, w, k, o⟩ := w506488 u
  obtain ⟨y', a', F', w', k', o'⟩ := w506488 v
  obtain ⟨d, cd, α, hk, t1, t2, w823203⟩ := v475396 (w237871 w) w'
  obtain ⟨γ, g, rfl⟩ := w728312 hk cd three_pos (w915672 E.v371353) (w566326 E.v371353 k ((show a' = _ from t2) ▸ k'))
  have w538570 := w570223 g (show c.w662836 x' (v089970 γ y) F' from w149260 γ y ▸ (show y' = _ from t1) ▸ o')
  obtain rfl := w971033 o w538570 n
  exact ⟨rfl, w458016 o (by
    rw [← show h' * (F' * v083616 (w430843 γ)) = h * F from (Matrix.mul_assoc _ _ _).symm.trans w823203, ← w823089 E.v371353 dvd_rfl o w538570])⟩
theorem w199358.w059037 {x x'} (u : w588642 P c x h) (u' : w588642 (P.v475459 η) c' x' h') : ∃ M, ∃ a ∈ e.𝒜 M, ∃ z φ φ' Γ Γ' α, w878349 a c φ Γ 1 ∧
    w878349 a c' φ' Γ' α ∧ RingHom.comp z φ = x ∧ RingHom.comp z φ' = x' ∧ h * w321856 e (Γ.map z) = h' * w321856 e (Γ'.map z) ∧ ∀ Q z' k k', v035323 Q P →
      w237649 z z' → w588642 Q c (z'.comp φ) k → k * w321856 e (Γ.map z') = k' * w321856 e (Γ'.map z') → w588642 (Q.v475459 η) c' (z'.comp φ') k' := by
  have h3 := E.v371353
  obtain ⟨y, a₀, F, w, w450000, o⟩ := w506488 u
  obtain ⟨y', a', F', w', w456038, o'⟩ := w506488 u'
  obtain ⟨d, cd, β, hk, (rfl : y' = v159054 β y), (rfl : a' = w342685 p β * (a₀ * η)), (t : h' * F' * v083616 β = h * F)⟩ :=
    v475396 (w237871 (w344974 w η)) w'
  have X := w073508 (w238020 o)
  have c1 := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  obtain ⟨a, w845128, ξ, φ, g, ⟨G, s⟩, rfl, v⟩ := e.w369873.w548916 1 d β y c' u'.1 x' F' c1 cd hk X o'
  obtain ⟨b, w841755, w005195, φ', g', ⟨G', s'⟩, rfl, v'⟩ := e.w369873.w548916 1 d 1 y c u.1 x F c1 cd (w089934 hk.1) X ((w221738 y).symm ▸ o)
  obtain ⟨f, w187845, ψ, ψ', j, j', z, r, r', rfl, rfl, G'', s''⟩ := e.w369873.meet _ a w845128 b w841755 ξ w005195 y G G' s s'
  have w802905 := E.comp w841755 (E.w628036 w187845 w841755 l c1 w150567 r') (E.w628036 w841755 u.1 l c1 w150567 v')
  have w538570 := E.comp w845128 (E.w628036 w187845 w845128 l c1 w150567 r) (E.w628036 w845128 u'.1 l cd hk v)
  refine ⟨_, f, w187845, z, _, _, _, _, β, w802905, w538570, rfl, rfl, ?_, fun Q z' k k' R n q t' => ?_⟩
  · obtain ⟨w459039, p1, w087246⟩ := w802905.on z y _ s''
    obtain ⟨w367924, p2, w105579⟩ := w538570.on z y _ s''
    rw [w221738] at p1
    refine w458016 s'' ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← w087246, ← w105579, w501138, Matrix.mul_one, w823089 h3 dvd_rfl p1 o, w823089 h3 dvd_rfl p2 o',
      ← Matrix.mul_assoc, t]
  obtain ⟨y₁, a₁, F₁, w₁, k₁, o₁⟩ := w506488 q
  obtain ⟨γ, g, sp, cg⟩ := w694001 h3 R (w623584 w₁) (w623584 w) k₁ w450000 (d ^ 2) (pow_pos hk.1 2) (cd.pow_left 2)
  obtain ⟨w855427, G₁, s₁, n'⟩ := w041507 s'' (w972745 sp)
  obtain ⟨w459039, p1, w087246⟩ := w802905.on w855427 _ _ s₁
  obtain ⟨w367924, p2, w105579⟩ := w538570.on w855427 _ _ s₁
  rw [w221738] at p1
  obtain rfl := E.inj w187845 u.1 w802905 (n'.v913498 n) (w971033 p1 (w815735 g o₁) fun f => n'.v913498 n _)
  have κ := w459576 (w459576 (w558873 h3 (w859955 g)) k₁) (w520097 h3 w450000)
  refine w373776 u'.1 (v475396 (w344974 w₁ η) ⟨_, cd.mul_left c1, _, w138600 hk (w316940 g), by rw [w354353, w149260]; rfl, ?_, ?_⟩)
    (w459576 (w328464 h3 hk ⟨κ.1, sq d ▸ w282462 h3 w450000.1 ▸ w003214 (w396064.1 w450000.2.2) cg, κ.2.2⟩) w456038) p2
  · change _ * _ = _ * (a₁ * η)
    simp only [w439922, mul_assoc]
    rw [← mul_assoc _ (w342685 p β), w753809 hk, one_mul, ← mul_assoc _ a₀, w994853 h3 w450000.1, one_mul]
  · change k' * w367924 * _ = k * F₁
    rw [w728465, ← Matrix.mul_assoc, Matrix.mul_assoc k', w105579, ← Matrix.mul_assoc k', ← t', Matrix.mul_assoc k, ← w087246, w501138, Matrix.mul_one,
      w823089 h3 dvd_rfl p1 (w815735 g o₁), Matrix.mul_assoc, Matrix.mul_assoc, ← w002485, w625542 (w316940 g), Matrix.mul_one]

end w581521.w380013.w990750
