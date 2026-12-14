import P.M93113

set_option autoImplicit false
noncomputable section
namespace w581521.w323815.N
open Matrix w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.w380013.A w581521.w380013.w990750
open w933418 (v921748 w289150 w940399 v159054 v083616 Over w694117)
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : v568754 C p} {M M' d d' : ℕ} {a : w289150 e.v C e.s M} {b : w289150 e.v C e.s M'}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α β : w427199 D.n ℚ} {x : a.R →+* e.v.V} {k : w427199 e.s.N e.v.V} {y : w295602 D.n ℝ}
  {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {φ φ' : a.R →+* a.R} {G G' : w427199 e.s.N a.R} {ψ : b.R →+* b.R} {Γ : w427199 e.s.N b.R}

variable (a) in
abbrev w418446 {A : Type} [CommRing A] (x x' : a.R →+* A) (Y : w427199 e.s.N A) : Prop := w568236 e.H (v157470 a (.id _) 0) (.span {(p : A)}) x x' Y
variable (a φ G) in
def w996845 (x : a.R →+* e.v.V) (k : w427199 e.s.N e.v.V) : Prop := ∃ Y, w418446 a (e.σ'.comp x) (x.comp φ) Y ∧ G.map x * k = Y * (k.map e.σ' * e.G₀)
variable (a φ G) in
def w926396 : Prop := (v157470 a φ G).v364617 p e.H e.μ ⊤ ∧ ∃ h, ¬ (p : a.R) ∣ h ∧ ∀ x k, v522024 a x k → IsUnit (x h) → w996845 a φ G x k
include e in
theorem v592540 {A : Type} [CommRing A] (h : w590302 p A) : w544874 p (.span {(p : A)}) p := w612098 e.K.hp.1 e.K.hp.2 h
theorem v180813 : w590302 p a.R := ⟨a.w589363, a.w619158⟩
theorem w446746 (l : Lift p φ) (l' : Lift p φ') : v974137 (.span {(p : a.R)}) φ φ' := fun r =>
  sub_sub_sub_cancel_right (φ' r) (φ r) (r ^ p) ▸ sub_mem (l' r) (l r)
theorem w305471 (l : Lift p φ) {x' : a.R →+* e.v.V} (h : v974137 (.span {(p : e.v.V)}) (x.comp φ) x') (f) : ¬ IsUnit (x' f - e.σ'.comp x f) := by
  have q : Ideal.span {(p : e.v.V)} ≤ IsLocalRing.maximalIdeal _ := (Ideal.span_singleton_le_iff_mem _).2 w951349
  have t : e.σ' (x f) - x f ^ p ∈ IsLocalRing.maximalIdeal _ := v885041.2 (by
    simpa [e.w007366.2] using e.w007366.1 _ (x f).2)
  have := sub_mem (add_mem (q (h f)) (q (w084451 x (Ideal.mem_map_of_mem x (l f))))) t
  rwa [map_sub, map_pow, RingHom.comp_apply, sub_add_sub_cancel, sub_sub_sub_cancel_right] at this
section
variable (m : a ∈ e.𝒜 M)
include m
theorem w282805 {A : Type} [CommRing A] (c : w590302 p A) {x x' : a.R →+* A} (h : v974137 (.span {(p : A)}) x x') : ∃! Y, w418446 a x x' Y :=
  (w254398 m).w649965 Fact.out (v592540 (e := e) c) h
theorem w836718 {X} (h : w962158 p X) (q : ∀ x ∈ X, G.map x = G'.map (x : a.R →+* e.v.V)) : G = G' :=
  Matrix.ext fun i j => h.eq e.pad.1 w951349 v180813 fun x u => congrFun₂ (q x u) i j
theorem w996845.lift (h : w996845 a φ G x k) {Y} (t : w418446 a φ φ' Y) : w996845 a φ' (Y * G) x k := by
  obtain ⟨Z, z, q⟩ := h
  have t' := w378780 x t (w084451 x)
  exact ⟨_, (w254398 m).w948337 Fact.out (v592540 (e := e) e.pad) z.1 z t'.1 t', by rw [Matrix.map_mul, mul_assoc, q, mul_assoc]⟩
theorem w926396.lift (h : w926396 a φ G) (l : Lift p φ') {Y} (t : w418446 a φ φ' Y) : w926396 a φ' (Y * G) :=
  have f := (use w568236.v795964 e.lt.1 _ _ _ h.1 _ φ' (.id _) v180813 l).2 (Y * G) ⟨Y, w803677 t _ _, rfl⟩
  ⟨w461420 m l f.1 fun _ => f.2.1 _, h.2.imp fun _ u => ⟨u.1, fun x k o c => (u.2 x k o c).lift m t⟩⟩
theorem w926396.v584265 (h : w926396 a φ G) (h' : w926396 a φ G') : G = G' := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine w836718 m (((den m).v807956 (w844389 m) n).v807956 (w844389 m) n') fun x ⟨⟨⟨k, o⟩, c⟩, c'⟩ => ?_
  obtain ⟨Y, t, q⟩ := u x k o c
  obtain ⟨Y', t', q'⟩ := u' x k o c'
  exact (o.v905798 m).1.1.1.mul_right_cancel (q.trans ((w282805 m e.pad t.1).unique t t' ▸ q'.symm))
variable (m' : b ∈ e.𝒜 M') (o : Over a b η g α)
include m' o
theorem v207258 : (∀ r, (p : a.R) ∣ η r → (p : b.R) ∣ r) ∧ (∀ ψ, Lift p ψ → ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ) ∧
    ∀ x x' : a.R →+* e.v.V, (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x :=
  have h := (use e.mor e.lt.2.1 _ _ _ _ _ η (w254398 m') w076561 (w510753 m') _ (w254398 m) w076561 (w510753 m) (w093127 o).1 (w093127 o).2.1 (w093127 o).2.2).2
  ⟨h.1, h.2.1, fun x x' => h.2.2 _ x x' e.pad.2.toIsHausdorff⟩
variable (c : φ.comp η = η.comp ψ)
include c
theorem w881442 (h : v974137 (.span {(p : e.v.V)}) (e.σ'.comp x) (x.comp φ)) : ∃ Y Y', (w996845 a φ G x k ↔ G.map x * k = Y) ∧
    (w996845 b ψ Γ (x.comp η) (g.1.map x * k) ↔ (Γ.map η * g.1).map x * k = Y') ∧ Y' = (g.1.map φ).map x * Y := by
  obtain ⟨Y, t, u⟩ := w282805 m e.pad h
  have q : (x.comp φ).comp η = (x.comp η).comp ψ := congrArg x.comp c
  obtain ⟨Y', t', u'⟩ := w282805 m' e.pad (x := e.σ'.comp (x.comp η)) (x' := (x.comp η).comp ψ) (q ▸ fun f => h (η f))
  have n := (w254398 m).w812350 Fact.out (v592540 (e := e) e.pad) h t (w254398 m') (w093127 o).2.2 (q ▸ t')
  have z : Γ.map (x.comp η) * (g.1.map x * k) = (Γ.map η * g.1).map x * k := by rw [Matrix.map_mul, mul_assoc]; rfl
  refine ⟨_, _, ⟨fun ⟨_, s, w⟩ => u _ s ▸ w, fun w => ⟨Y, t, w⟩⟩, ⟨fun ⟨_, s, w⟩ => z ▸ u' _ s ▸ w, fun w => ⟨Y', t', z ▸ w⟩⟩, ?_⟩
  rw [Matrix.map_mul, mul_assoc, ← mul_assoc Y', ← mul_assoc _ Y]
  exact congrArg (· * _) n
theorem w996845.v105279 (n : Γ.map η * g.1 = g.1.map φ * G) (h : w996845 a φ G x k) : w996845 b ψ Γ (x.comp η) (g.1.map x * k) := by
  obtain ⟨Y, _, s, t, rfl⟩ := w881442 m m' o c (G := G) (k := k) (Γ := Γ) h.choose_spec.1.1
  rw [t, n, Matrix.map_mul, mul_assoc, s.1 h]
theorem w996845.up (u : (v157470 a φ G).v364617 p e.H e.μ ⊤) (u' : (v157470 b ψ Γ).v364617 p e.H e.μ ⊤) (n : Γ.map η * g.1 = g.1.map φ * G)
    (h : w996845 b ψ Γ (x.comp η) (g.1.map x * k)) : w996845 a φ G x k := by
  obtain ⟨x', w, q⟩ := e.K.w448990 u (v592540 (e := e) e.pad) u' (w093127 o).1 (w093127 o).2.1 (w093127 o).2.2 (x.comp φ) (e.σ'.comp (x.comp η))
    ((congrArg x.comp c : (x.comp φ).comp η = (x.comp η).comp ψ) ▸ w988352 h.choose_spec.1.1)
  obtain rfl := (v207258 m m' o).2.2 _ _ (w305471 u.pad.2 w) q
  obtain ⟨Y, _, s, t, rfl⟩ := w881442 m m' o c (G := G) (k := k) (Γ := Γ) (w988352 w)
  rw [t, n, Matrix.map_mul, mul_assoc] at h
  exact s.2 ((w179757 (w179757 (w093127 o).1 φ) x).1.1.mul_left_cancel h)
theorem w926396.v284890 (w : d.Coprime p) (v : w940399 D D d α) (h : w926396 a φ G) (h' : w926396 b ψ Γ) : Γ.map η * g.1 = g.1.map φ * G := by
  obtain ⟨-, r, n, u⟩ := h
  obtain ⟨-, r', n', u'⟩ := h'
  refine w836718 m (((den m).v807956 (w844389 m) n).v807956 (w844389 m) (mt ((v207258 m m' o).1 r') n')) fun x ⟨⟨⟨k, z⟩, i⟩, i'⟩ => ?_
  obtain ⟨Y, _, s, t, rfl⟩ := w881442 m m' o c (G := G) (k := k) (Γ := Γ) (u x k z i).choose_spec.1.1
  refine (z.v905798 m).1.1.1.mul_right_cancel ((t.1 (u' _ _ (z.map m m' w v o) i')).trans ?_)
  rw [Matrix.map_mul, mul_assoc, s.1 (u x k z i)]
omit o c m m' in
theorem w261492 : Γ.map η * (1 : GL _ a.R).1 = (1 : GL _ a.R).1.map φ * G ↔ Γ.map η = G := by
  rw [Units.val_one, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
omit o in
theorem w926396.pull (s : w694117 a b η) (l : Lift p φ) (h : w926396 b ψ Γ) : w926396 a φ (Γ.map η) := by
  have f := (use w568236.v795964 e.lt.1 _ _ _ h.1 _ φ η v180813 l).2 _ ((use e.can e.lt.2.2 _ _ _ h.1 _).2.1 φ η c.symm)
  have u : (v157470 a φ (Γ.map η)).v364617 p e.H e.μ ⊤ := w461420 m l f.1 fun i => by
    simpa only [w373940, v157470, RingHom.comp_apply, RingHom.id_apply, fun j => (s.1 j).1, fun j => (s.1 j).2] using f.2.1 (a.d i)
  obtain ⟨u', r, n, t⟩ := h
  exact ⟨u, η r, mt ((v207258 m m' s.2).1 r) n, fun x k z i =>
    (t _ _ (z.map m m' (Nat.coprime_one_left p) w150567 s.2) i).up m m' s.2 c u u' (w261492.2 rfl)⟩
end

variable (a φ) in
def w389865 : w427199 e.s.N a.R := Classical.epsilon (w926396 a φ)
theorem v220345 (ι : b.R ≃+* a.R) (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) : Lift p ψ := fun f => by
  have := w084451 ι.symm.toRingHom (Ideal.mem_map_of_mem _ (l (ι f)))
  rw [← h] at this
  simpa using this
theorem w486348 (ι : b.R ≃+* a.R) (φ : a.R →+* a.R) : ∃ ψ : b.R →+* b.R, ∀ f, ι (ψ f) = φ (ι f) :=
  ⟨ι.symm.toRingHom.comp (φ.comp ι.toRingHom), fun _ => ι.apply_symm_apply _⟩
variable (e) in
def w213904 : Prop := ∀ a ∈ e.𝒜 3, ∀ φ, Lift p φ → ∃ G, w926396 a φ G
variable (ex : w213904 e) (m : a ∈ e.𝒜 M)
include ex m
theorem w007888 (l : Lift p φ) : w926396 a φ (w389865 a φ) := by
  obtain ⟨-, b, m', j, s⟩ := e.F.w499190 M a m
  obtain ⟨ψ, h⟩ := w486348 j φ
  obtain ⟨Γ, u⟩ := ex b m' ψ (v220345 j l h)
  exact Classical.epsilon_spec ⟨_, u.pull m m' (RingHom.ext fun f => (h f).symm) s l⟩
theorem w683317 (l : Lift p φ) (l' : Lift p φ') : ∃ Y, w418446 a φ φ' Y ∧ w389865 a φ' = Y * w389865 a φ :=
  (w282805 m v180813 (w446746 l l')).exists.imp fun _ t => ⟨t, (w007888 ex m l').v584265 m ((w007888 ex m l).lift m l' t)⟩
theorem v284890 (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : w940399 D D d α) (o : Over a b η g α) (l : Lift p ψ) :
    ∃ φ, Lift p φ ∧ φ.comp η = η.comp ψ ∧ (w389865 b ψ).map η * g.1 = g.1.map φ * w389865 a φ :=
  ((v207258 m m' o).2.1 ψ l).imp fun _ h => ⟨h.1, h.2, (w007888 ex m h.1).v284890 m m' o h.2 w v (w007888 ex m' l)⟩
omit ex in
theorem w491813 : ∃ φ : a.R →+* a.R, Lift p φ := (e.w225675 p _ _ _ Fact.out (w510753 m)).2.2.2.2.1
theorem w996845.v233276 (l : Lift p φ) (l' : Lift p φ') (h : w996845 a φ (w389865 a φ) x k) : w996845 a φ' (w389865 a φ') x k :=
  let ⟨_, t, q⟩ := w683317 ex m l l'; q ▸ h.lift m t
theorem v522024.w165243 (h : v522024 a x k) (l : Lift p φ) : w996845 a φ (w389865 a φ) x k := by
  have i : v601406 e fun a x k => ∀ φ, Lift p φ → w996845 a φ (w389865 a φ) x k := fun _ _ a m b m' η g d α w v o x k _ =>
    ⟨fun t ψ l => let ⟨φ, l', c, n⟩ := v284890 ex m m' w v o l; (t φ l').v105279 m m' o c n, fun t φ' l' =>
      let ⟨ψ, l⟩ := w491813 m'; let ⟨_, l'', c, n⟩ := v284890 ex m m' w v o l
      ((t ψ l).up m m' o c (w007888 ex m l'').1 (w007888 ex m' l).1 n).v233276 ex m l'' l'⟩
  obtain ⟨-, r, n, u⟩ := w007888 ex m l
  obtain ⟨x', ⟨k', o⟩, c⟩ := den m r n
  exact (w670196 i m h).2 ((w670196 i m o).1 fun _ l' => (u _ _ o c).v233276 ex m l l') φ l
theorem w609940 (f₀ : w925180 e.H e.μ e.G₀ ∧ IsRegular e.G₀.det) (l : Lift p φ) (f : w925180 e.H e.μ (w389865 a φ)) (h : v522024 a x k) :
    x.comp φ = e.σ'.comp x ∧ (w389865 a φ).map x * k = k.map e.σ' * e.G₀ := by
  obtain ⟨Y, t, q⟩ := h.w165243 ex m l
  have u := h.v905798 m
  have o := (w007888 ex m l).1
  have := e.K.w199536 o (v592540 (e := e) e.pad) t.1 (w803677 t _ _) (w304167 (w318516 (w384863 u.2 _) f₀.1)
    (det_mul _ e.G₀ ▸ (w433939 (w179757 u.1 e.σ')).isRegular.mul f₀.2) (q ▸ w318516 (w384863 f x) u.2))
  rw [← this] at t
  rw [(w282805 m e.pad t.1).unique t (w803677 (e.K.v122109 o (v592540 (e := e) e.pad) _) _ _), one_mul] at q
  exact ⟨this.symm, q⟩
omit ex m in
theorem w933283 {z w : a.R} {u : a.Rˣ} (h : (p : a.R) ∣ z - u * w) : IsUnit (x z) ↔ IsUnit (x w) := by
  obtain ⟨t, q⟩ := h
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← IsUnit.mul_iff.trans (and_iff_right (u.isUnit.map x)),
    ← IsLocalRing.residue_ne_zero_iff_isUnit, ← map_mul, eq_add_of_sub_eq q, map_add, map_add, map_mul x, map_mul, map_natCast x,
    (IsLocalRing.residue_eq_zero_iff _).2 (w951349 (e := e)), zero_mul, zero_add]
theorem w408059 (m' : b ∈ e.𝒜 M') (w : d.Coprime p) (v : w940399 D D d α) (o : Over a b η g α) (l : Lift p φ) (l' : Lift p ψ) :
    IsUnit (x (w644965 e.H e.μ (w389865 a φ))) ↔ IsUnit (x (η (w644965 e.H e.μ (w389865 b ψ)))) := by
  obtain ⟨φ', l₁, c, n⟩ := v284890 ex m m' w v o l'
  obtain ⟨Y, t, q⟩ := w683317 ex m l₁ l
  have c1 := use e.can e.lt.2.2 _ _ _ (w007888 ex m' l').1 a.R
  obtain ⟨-, _, u⟩ := c1.2.2.1 φ' η _ _ _ v180813 l₁ (c1.2.1 φ' η c.symm) (w007888 ex m l₁).1.wn (w093127 o).1 (w093127 o).2.1 n
  obtain ⟨-, _, u'⟩ := (use e.can e.lt.2.2 _ _ _ (w007888 ex m l₁).1 a.R).2.2.1 φ (.id _) _ _ 1 v180813 l ⟨Y, w803677 t _ _, q⟩
    (w007888 ex m l).1.wn w835229 w906533 (by rw [w697109, mul_one, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]; rfl)
  exact (w933283 u').trans (w933283 u)
omit ex m in
theorem w141672 : (of fun i j : {c // e.s.w c = 2} => G i.1 j.1).det = w644965 e.H e.μ G :=
  det_submatrix_equiv_self (Equiv.subtypeEquivRight fun i => by
    have := e.hH.2.2 i
    rw [Fin.ext_iff]
    change _ = 2 ↔ _
    omega) (G.submatrix (fun i : {i // e.H.wt i ⬝ᵥ e.μ = 1} => i.1) fun i => i.1)
theorem w139163 (l : Lift p φ) : w933418.w389865 a φ (w389865 a φ) := by
  have o := (w007888 ex m l).1
  obtain ⟨g, u, q⟩ := o.wn
  replace q : w389865 a φ = _ := q
  refine ⟨fun i => (e.hH.2.1 ▸ o.flat i :), fun z => ?_, u.1.1.unit, w376899 (e := e) a.R ▸ q⟩
  rw [q, ← e.hH.2.1, mul_assoc, u.1.2, ← mul_assoc, ← smul_mul_assoc,
    (e.K.w113447 _ _ a.w619158 (Ideal.mem_span_singleton_self _)).w462013, mulVec_mulVec, mul_assoc]
theorem w786356 (l : Lift p φ) (l' : Lift p φ') (q : (Fin e.s.m → ℕ) → a.R)
    (h : ∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) (k : ℕ) : ∀ᶠ n in Filter.atTop,
      ∃ Q : w427199 e.s.N a.R, w389865 a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (w933418.w324956 a (w933418.v333374 I)).map φ) * w389865 a φ =
        p ^ k • Q := by
  obtain ⟨Y, ⟨-, q', h', t⟩, w⟩ := w683317 ex m l l'
  obtain rfl : q = q' := funext fun I => (w568236.v662648 Fact.out (v592540 (e := e) v180813)).w215329
    (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _) ((h I).trans (h' I).symm)
  have j : w324956 e.H (v157470 a (.id _) 0) = w933418.w324956 a := funext fun w => by
    induction w with
    | nil => rfl
    | cons i w ih => rw [w324956, ih, e.hH.2.1]; rfl
  refine (t k).mono fun n s => ?_
  simp only [j, w476069.w095252, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at s
  choose Z z using s
  refine ⟨of Z * w389865 a φ, ?_⟩
  rw [w, ← sub_mul, ← smul_mul_assoc]
  exact congrArg (· * _) (Matrix.ext fun i j => (z i j).trans (by simp))
theorem v745273 (l : Lift p φ) (o : a.w662836 x y E) (h : IsUnit (x (w644965 e.H e.μ (w389865 a φ)))) : ∃ b ∈ e.𝒜 M, ∃ η c x' φ',
    Over b a η c 1 ∧ (∃ E', b.w662836 x' y E') ∧ RingHom.comp x' η = x ∧ Lift p φ' ∧ w933418.w925180 (w389865 b φ') := by
  obtain ⟨b, m', η, s⟩ := e.F.loc M a m _ fun u => w951349 (isUnit_of_dvd_unit (map_natCast x p ▸ map_dvd x u) h)
  obtain ⟨x', rfl, -⟩ := s.2.2.2.2.2 _ x e.pad.2 h
  obtain ⟨ψ, l', -, n⟩ := v284890 ex m' m (Nat.coprime_one_left p) w150567 s.1.2 l
  obtain ⟨ψ', ⟨l₁, _, ⟨Y, t, rfl⟩, f⟩, -⟩ := (use e.can e.lt.2.2 _ _ _ (w007888 ex m' l').1 a.R).2.2.2.2 (by
    have := s.2.1
    rw [w644965, RingHom.map_det] at this
    exact show IsUnit (w644965 e.H e.μ (w389865 b ψ)) from w261492.1 n ▸ this)
  exact ⟨b, m', η, 1, x', ψ', s.1.2, ⟨E, s.2.2.2.2.1 _ _ _ o⟩, rfl, l₁,
    w142278.2 (((w007888 ex m' l').lift m' l₁ (w803677 t _ _)).v584265 m' (w007888 ex m' l₁) ▸ f)⟩
theorem v939934 {b : w289150 e.v C e.s M} {c : w289150 e.v C e.s 3} (m' : b ∈ e.𝒜 M) (m'' : c ∈ e.𝒜 3) (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R)
    (s : w694117 b c j.toRingHom) (s' : w694117 a c (j.trans ι).toRingHom) {ψ} (l : Lift p φ) (h : ∀ f, ι (ψ f) = φ (ι f)) :
    (w389865 b ψ).map ι = w389865 a φ := by
  obtain ⟨χ, u⟩ := w486348 j ψ
  have l' := v220345 ι l h
  have t := w007888 ex m'' (v220345 j l' u)
  rw [(w007888 ex m' l').v584265 m' (t.pull m' m'' (RingHom.ext fun f => (u f).symm) s l'),
    (w007888 ex m l).v584265 m (t.pull m m'' (RingHom.ext fun f => ((congrArg ι (u f)).trans (h _)).symm) s' l)]
  rfl

end w581521.w323815.N
