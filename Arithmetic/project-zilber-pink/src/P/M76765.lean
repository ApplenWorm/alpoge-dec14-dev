import P.M33879
import P.M00576
import P.M04843
import P.M38479

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing MvPowerSeries
open w933418 (w940399 v159054 v083616 w289150 Over)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p}
theorem w688903 {Q : ∀ {n l : ℕ}, w692049.w555103 n l → ℕ → w476069.v574918 l → Prop} (h : w476069.v783589 Q) : w820043 fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem w358629 {Q : ∀ (_ : ℕ) {n l : ℕ}, w692049.w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop} (h : w280016 Q) :
    w820043 fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := (w688903 h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ v387606 l (w858843 e.tow681938)⟩
theorem w634623 {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : w225957 Q) : w820043 fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let ⟨c, h0, u⟩ := h g.tow681938; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem w983836 {Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop} (h : w632955 Q) : w820043 fun e => ∃ c, Q e c :=
  fun D C g s => let ⟨c, h0, u⟩ := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
variable (e) in
structure w613442 : Prop where
  k : w990750.w613442 p e.H e.μ ⊤
  fb : ∀ m (R : Type) [CommRing R] (a : w151962 _ m R), a.v364617 p e.H e.μ ⊤ → w833885 p e.H e.μ ⊤ a
  w644784 : w460388
  rel : ∀ (F : Type) [CommRing F] (A : Subring F) (j : e.W →+* F), (∀ w, j w ∈ A) → ∀ g ∈ w476069.G e.H ⊤ A,
    Lie.v298013 e.H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ w476069.G e.H ⊤ A, g * g' = 1
theorem w638869 (w : w460388) {c : ℕ} (l : c < p) {F : Type} [CommRing F] {A : Subring F} (j : e.W →+* F) (h : ∀ w, j w ∈ A) : w476069.v364617 c A := by
  obtain ⟨a, b, t⟩ : IsCoprime (c.factorial : e.W) p := Nat.Coprime.cast (v387606.coprime_factorial_of_lt l).symm
  obtain ⟨u, s⟩ := (isUnit_of_mul_isUnit_right (w990750.w424399 (z := a * c.factorial) (w.2 p e.toLoc).2.1.2
    (Ideal.mem_span_singleton'.2 ⟨-b, by linear_combination -t⟩))).exists_left_inv
  exact ⟨j u, h u, by simpa using congrArg j s⟩
theorem v457408 (ty : w090124) (nat : w670887) (w656176 : w366161) (fb : w920562) (w : w460388) : w820043 w613442 := ((w358629 (w990750.v457408 ty nat w656176)).v873474 ((w358629 fb).v873474
  (w688903 w476069.w175995))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (w638869 w l j h)).2.1⟩
variable {L L' d : ℕ} {a : w289150 e.w 𝒞 e.s L} {b : w289150 e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : w427199 e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : w427199 D.n ℚ}
theorem w102200 {φ₀} (h : w568236 e.H (e.v157470 a φ₀) I x x' Y) : w964814 a I x x' Y := fun _ => w990750.w803677 h _ _
theorem w358485 (h : w964814 a I x x' Y) (τ : A →+* B) {J : Ideal B} (l : I ≤ J.comap τ) : w964814 a J (τ.comp x) (τ.comp x') (Y.map τ) :=
  fun φ => w378780 (h φ) τ l
theorem w838122 : w773156 a φ G x k ↔ w231902 e.H ⊤ k ∧ w925180 e.H e.μ k ∧ ∃ G₁, w394300 e a φ x G₁ ∧ w697109 φ G₁ G k :=
  ⟨fun ⟨φ₀, l, u, v, G₁, w, z⟩ => ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩, fun ⟨u, v, G₁, ⟨φ₀, l, w⟩, z⟩ => ⟨φ₀, l, u, v, G₁, w, z⟩⟩
theorem w926592 (h : w773156 a φ G x k) (τ : A →+* B) {ψ : B →+* B} (t : ψ.comp τ = τ.comp φ) :
    w773156 a ψ (G.map τ) (τ.comp x) (k.map τ) := let ⟨φ₀, l, u⟩ := h; ⟨φ₀, l, w407004 u τ t⟩
theorem w269440 (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : e.v.ν u.1 ≤ e.v.ν v.1) : v ∣ u :=
  have z : v.1 ≠ 0 := fun t => z (Subtype.ext t)
  ⟨⟨u.1 / v.1, (e.w285451 _).2 (by rw [map_div₀]; exact div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩, Subtype.ext (mul_div_cancel₀ _ z).symm⟩
theorem w861245 (e : Loc p) {u v : e.w.V} (z : v ≠ 0) (h : u ∈ maximalIdeal _) : ∃ k, Ideal.span {u} ^ k ≤ Ideal.span {v} := by
  obtain ⟨k, t⟩ := exists_pow_lt_of_lt_one (e.v.ν.pos fun t => z (Subtype.ext t)) ((w382937 e u).1 h)
  exact ⟨k, by rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]; exact w269440 e z (by simpa using t.le)⟩
theorem w656441 (e : Loc p) : (p : e.w.V) ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 e.w.lt
theorem w596128 {x x' : a.R →+* e.w.V} (m : v974137 (maximalIdeal _) x x') :
    ∃ ϖ ∈ maximalIdeal e.w.V, (p : e.w.V) ∈ Ideal.span {ϖ} ∧ v974137 (Ideal.span {ϖ}) x x' := by
  classical
  obtain ⟨f, h, -⟩ := a.w368920
  have t : ((f.comp MvPolynomial.C).comp (Int.castRingHom (ZMod p))).FiniteType := (RingHom.FiniteType.comp
    (.of_finitePresentation ((RingHom.etale_iff_formallyUnramified_and_smooth f).1 h).2.finitePresentation)
    (RingHom.finiteType_algebraMap.2 inferInstance)).comp (.of_surjective _ (ZMod.ringHom_surjective _))
  rw [Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _), RingHom.finiteType_algebraMap] at t
  obtain ⟨s, hs⟩ := t.1
  choose u hu using Ideal.Quotient.mk_surjective (I := Ideal.span {(p : a.R)})
  let T : Finset e.w.V := insert (p : e.w.V) (s.image fun r => x' (u r) - x (u r))
  obtain ⟨ϖ, w⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (T : Set e.w.V)) ⟨T, rfl⟩
  have w : ∀ v ∈ T, v ∈ Ideal.span {ϖ} := fun v h => w.le (Ideal.subset_span h)
  have w857491 := w p (Finset.mem_insert_self _ _)
  refine ⟨ϖ, (Ideal.span_le (s := T)).2 (fun v h => ?_) (‹_ = Submodule.span _ {ϖ}›.ge (Submodule.mem_span_singleton_self _)), w857491, fun r => ?_⟩
  · obtain rfl | h := Finset.mem_insert.1 h
    · exact w656441 _
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 h; exact m _
  let q : ∀ x : a.R →+* e.w.V, a.R ⧸ Ideal.span {(p : a.R)} →+* e.w.V ⧸ Ideal.span {ϖ} := fun x =>
    Ideal.quotientMap _ x (w116545 x (map_natCast x p ▸ w857491))
  have : (q x').toIntAlgHom = (q x).toIntAlgHom := AlgHom.ext_of_adjoin_eq_top hs fun r h => by
    rw [← hu r]; exact Ideal.Quotient.eq.2 (w _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)))
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun this (Ideal.Quotient.mk _ r))
namespace w613442
variable (κ : w613442 e)
include κ
theorem v371353 : 3 < p := κ.k.hp.2
theorem v592540 (P : w590302 p A) : w544874 p (Ideal.span {(p : A)}) p := w990750.w612098 v387606 κ.v371353 P
theorem w113447 (P : w590302 p A) : w161820 e.H e.μ A := κ.k.w113447 A _ P.2 (Ideal.mem_span_singleton_self _)
theorem w518100 : w590302 p e.W := (κ.w644784.2 p e.toLoc).2.1
theorem w271016 : Lift p e.w836620 := (κ.w644784.2 p e.toLoc).2.2.2.1
theorem w894606 : maximalIdeal e.W = Ideal.span {(p : e.W)} :=
  let ⟨_, t⟩ := (κ.w644784.2 p e.toLoc).1.2; t.trans (congrArg (Ideal.span {·}) (Subtype.ext e.hϖ))
theorem v387518 : (maximalIdeal e.w.V).comap e.ι = Ideal.span {(p : e.W)} :=
  ((κ.w894606 ▸ maximalIdeal.isMaximal e.W).eq_of_le (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top)
    (w116545 _ (map_natCast e.ι p ▸ w656441 _))).symm
theorem w763547 {g : w427199 e.s.N e.K} (h : g ∈ w476069.G e.H ⊤ ⊤) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ ∈ w476069.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', u, v⟩ := κ.rel _ ⊤ e.W.subtype (fun _ => trivial) g h
  rw [inv_eq_right_inv v]; exact ⟨v, mul_eq_one_comm.1 v, u⟩
theorem w327204 {g : w427199 e.s.N e.K} (h : g ∈ w476069.G e.H ⊤ e.W.toSubring) :
    g⁻¹ ∈ w476069.G e.H ⊤ e.W.toSubring ∧ ∃ k : w427199 e.s.N e.W, k.map e.W.subtype = g ∧ w231902 e.H ⊤ k := by
  obtain ⟨s, t, g', u, v⟩ := κ.rel _ _ e.W.subtype (fun w => w.2) g h
  have t' := (κ.rel _ _ e.W.subtype (fun w => w.2) g' u).2.1
  have i : Function.Injective fun M : w427199 e.s.N e.W => M.map e.W.subtype := Matrix.map_injective Subtype.val_injective
  refine ⟨inv_eq_right_inv v ▸ u, of fun i j => ⟨_, t i j⟩, rfl, ⟨.of_mul_eq_one (of fun i j => ⟨_, t' i j⟩) (i
    (Matrix.map_mul.trans (v.trans (Matrix.map_one _ rfl rfl).symm))), fun z => i ?_⟩, fun _ _ _ => trivial⟩
  simp only [Matrix.map_mul, ← w600122, ← w045393]
  exact s.2 _
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : w544874 p I π) (m : v974137 (Ideal.span {π}) x x')
include P m
theorem w649965 : ∃ Y, w964814 a I x x' Y :=
  let ⟨_, l⟩ := w990750.w305302 e ha; (κ.k.ty _ _ _ (w990750.w219399 e ha l) A I π x x' P m).1.exists.imp fun _ => w102200
theorem w869118 (h : w964814 a I x x' Y) (h' : w964814 a I x x' Y') : Y = Y' :=
  let ⟨_, l⟩ := w990750.w305302 e ha; (κ.k.ty _ _ _ (w990750.w219399 e ha l) A I π x x' P m).1.unique (h _) (h' _)
theorem w609755 (h : w964814 a I x x' Y) : w231902 e.H ⊤ Y ∧ w476069.w095252 (Ideal.span {π}) Y 1 :=
  let ⟨_, l⟩ := w990750.w305302 e ha; ((κ.k.ty _ _ _ (w990750.w219399 e ha l) A I π x x' P m).2 Y (h _)).imp_right (·.1)
theorem w230370 (h : w964814 a I x x' Y) (m' : v974137 (Ideal.span {π}) x' x'') (h' : w964814 a I x' x'' Y') : w964814 a I x x'' (Y' * Y) :=
  let ⟨_, l⟩ := w990750.w305302 e ha; w102200 (((κ.k.ty _ _ _ (w990750.w219399 e ha l) A I π x x' P m).2 Y (h _)).2.2.2 _ _ m' (h' _))
theorem w199536 (h : w964814 a I x x' Y) (f : w925180 e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨_, l⟩ := w990750.w305302 e ha
  obtain rfl := κ.k.w199536 (w990750.w219399 e ha l) P m (h _) f
  exact ⟨rfl, κ.w869118 ha P m h (w102200 (κ.k.v122109 (w990750.w219399 e ha l) P x))⟩
theorem w220534 {c} (h : ∀ i, a.d i c = 0) : x c = x' c := by
  obtain ⟨φ, l⟩ := w990750.w305302 e ha
  have o := w990750.w219399 e ha l
  obtain ⟨Y, t⟩ := κ.w649965 ha P m
  obtain z | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin e.s.N)
  · rw [(κ.w199536 ha P m t fun i => z.elim i).1]
  have := κ.k.nat _ _ _ o A _ _ _ ⊤ (.id _) (scalar _ c) o (fun i => by
    have : (scalar (Fin e.s.N) c).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c, h]
    exact (congrArg (· + _) this).trans ((zero_add _).trans (scalar_commute c (fun _ => .all _ _) _).eq)) I π x x' Y Y P m (t φ) (t φ)
  rw [scalar_apply, diagonal_map (map_zero _), diagonal_map (map_zero _), ← scalar_apply, ← scalar_apply,
    ← (scalar_commute _ (fun _ => .all _ _) _).eq, (κ.w609755 ha P m t).1.1.1.mul_left_inj] at this
  simpa using congrFun₂ this i i
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem v284890 (h : w964814 a I x x' Y) (h' : w964814 b I (x.comp η) (x'.comp η) Y') : Y' * g.1.map x = g.1.map x' * Y :=
  let ⟨_, l⟩ := w990750.w305302 e ha; let ⟨_, l'⟩ := w990750.w305302 e hb
  κ.k.nat _ _ _ (w990750.w219399 e ha l) A _ _ _ ⊤ η g.1 (w990750.w219399 e hb l') (w848484 o _ _) I π x x' Y Y' P m (h _) (h' _)
theorem w714372 (h : w964814 a I x x' Y) : w964814 b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x) := by
  obtain ⟨Y', t⟩ := κ.w649965 hb P (w595010 m η)
  rwa [← κ.v284890 ha P m hb o h t, mul_assoc, w308509, mul_one]
omit m in
theorem w448990 {y} (m : v974137 (Ideal.span {π}) (x.comp η) y) : ∃ x', v974137 (Ideal.span {π}) x x' ∧ x'.comp η = y :=
  let ⟨_, l⟩ := w990750.w305302 e ha; let ⟨_, l'⟩ := w990750.w305302 e hb
  κ.k.w448990 (w990750.w219399 e ha l) P (w990750.w219399 e hb l') (w174498 o) (w628838 o) (w848484 o _ _) x y m
end
section
variable (P : w590302 p A) (l : Lift p φ)
include P l
theorem w901181 (x : a.R →+* A) : ∃ G, w394300 e a φ x G :=
  let ⟨φ₀, u⟩ := w990750.w305302 e ha; (κ.fb _ _ _ (w990750.w219399 e ha u) A φ x P l).1.exists.imp fun _ h => ⟨φ₀, u, h⟩
theorem w793426 (h : w394300 e a φ x G) {φ₀} (u : w933418.Lift a φ₀) : w664428 p e.H (e.v157470 a φ₀) φ x G :=
  let ⟨_, v, w⟩ := h; w990750.w280671 e κ.k ha v u P l w
theorem w717462 (h : w394300 e a φ x G) : w102026 p e.H e.μ ⊤ G := let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (w990750.w219399 e ha v) A φ x P l).2 G w).1
theorem w555284 (h : w394300 e a φ x G) (h' : w394300 e a φ x' G') (t : w964814 a (Ideal.span {(p : A)}) x x' Y) : w697109 φ G G' Y :=
  let ⟨_, v, w⟩ := h; ((κ.fb _ _ _ (w990750.w219399 e ha v) A φ x P l).2 G w).2.2 x' G' Y (κ.w793426 ha P l h' v) (t _)
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : w940399 D D d α) (o : Over a b η g α)
include hb c h o
theorem w955724 (u : w394300 e a φ x G) (v : w394300 e b φ (x.comp η) G') : w697109 φ G G' (g.1.map x) := by
  obtain ⟨ψ, v, Y', t', rfl⟩ := v
  obtain ⟨ψ', w, s, z⟩ := e.w369873.nat L L' a ha b hb η g α d c h o ψ v
  obtain ⟨Y, t, rfl⟩ := κ.w793426 ha P l u w
  have := κ.v284890 ha (κ.v592540 P) t.1 hb o (w102200 t) (by
    have := w102200 t'; rwa [show (x.comp η).comp (e.v157470 b ψ).φ = (x.comp ψ').comp η from congrArg x.comp s.symm] at this)
  have z := congrArg (·.map x) z
  simp only [Matrix.map_mul] at z
  exact (mul_assoc _ _ _).trans ((congrArg (Y' * ·) z).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) this).trans (mul_assoc _ _ _))))
theorem w056275 : w773156 a φ G x (k * g.1.map x) ↔ w773156 b φ G (x.comp η) k := by
  have u := w179757 (w174498 o) x
  have f := w384863 (w628838 o) x
  have i := mul_nonsing_inv_cancel_right _ k (w433939 u)
  simp only [w838122]
  refine ⟨fun ⟨r, s, G₁, t, z⟩ => ⟨i ▸ w939312 r (w860305 u), w304167 f (w433939 u).isRegular s, ?_⟩, fun ⟨r, s, G₁, t, z⟩ => ⟨w939312 r u, w318516 s f, ?_⟩⟩
  · exact (κ.w901181 hb P l _).imp fun _ v => ⟨v, i ▸ w040872 (w665366 (κ.w955724 ha P l hb c h o t v) (w433939 u)) z⟩
  · exact (κ.w901181 ha P l _).imp fun _ v => ⟨v, w040872 (κ.w955724 ha P l hb c h o v t) z⟩
theorem w212416 (u : w773156 a φ G x k) : w773156 b φ G (x.comp η) (k * g⁻¹.1.map x) :=
  (κ.w056275 ha P l hb c h o).1 (by rwa [mul_assoc, w137143, mul_one])
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
theorem v511422 : IsUnit (Matrix.of fun i j => a.d i (η (b.t j))).det := by
  obtain ⟨φ, l⟩ := w990750.w305302 e ha
  obtain ⟨φ', l'⟩ := w990750.w305302 e hb
  have P : w590302 p a.R := ⟨a.w589363, a.w619158⟩
  have m := Ideal.mem_span_singleton_self (p : a.R)
  have : ∀ j : Fin e.s.m, ∃ v : Fin e.s.m → a.R, ∀ i, (p : a.R) ∣ (1 : w427199 e.s.m a.R) j i - ∑ r, v r * a.d r (η (b.t i)) := fun j => by
    obtain ⟨y, ⟨u, v⟩, -⟩ := (w990750.w219399 e hb l').w368920 _ _ a.w619158 m η (fun i => η (b.t i) + p * (1 : w427199 e.s.m a.R) j i) fun i =>
      (congrArg (· ∈ Ideal.span {(p : a.R)}) (add_sub_cancel_left (η (b.t i)) _)).mpr (Ideal.mul_mem_right _ _ m)
    obtain ⟨x, s, rfl⟩ := κ.w448990 ha (x := .id _) (κ.v592540 P) hb o u
    choose w hw using fun i => Ideal.mem_span_singleton.1 (s (a.t i))
    refine ⟨w, fun i => ?_⟩
    obtain ⟨z, t⟩ := w990750.w590779 (w990750.w219399 e ha l) m s (Ideal.span_singleton_pow _ 2).le (fun i => ⟨_, hw i⟩) (η (b.t i))
    refine ⟨z, a.w589363.left ?_⟩
    have v : x (η (b.t i)) = _ := v i
    have hw : ∀ i, x ((e.v157470 a φ).t i) - RingHom.id _ ((e.v157470 a φ).t i) = _ := hw
    simp only [hw, v] at t
    simp only [mul_sub, Finset.mul_sum, ← mul_assoc, ← pow_two, ← t, RingHom.id_apply, add_sub_add_left_eq_sub]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => (mul_comm _ _).trans (mul_assoc _ _ _).symm)
  choose v w573381 using this
  refine w841299 ((Ideal.span_singleton_le_iff_mem _).2 (w559729.v511422 P)) ?_
  rw [RingHom.map_det]
  refine isUnit_det_of_left_inverse (B := (Ideal.Quotient.mk _).mapMatrix (of v)) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {(p : a.R)})).mapMatrix]
  exact Matrix.ext fun i j => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (w573381 i j))).symm
theorem w520274 {x x' : a.R →+* e.w.V} (m : v974137 (maximalIdeal _) x x') (h : x.comp η = x'.comp η) : x = x' := by
  obtain ⟨φ, l⟩ := w990750.w305302 e ha
  obtain ⟨ϖ, w, w857491, m⟩ := w596128 m
  have P := (κ.w644784.2 p e.toLoc).2.2.1
  let δ : Fin e.s.m → e.w.V := fun i => x' (a.t i) - x (a.t i)
  obtain ⟨π, s⟩ := IsBezout.isPrincipal_of_FG (Ideal.span (Set.range δ)) (Submodule.fg_span (Set.finite_range δ))
  have d : ∀ i, π ∣ δ i := fun i => Ideal.mem_span_singleton.1 (s.le (Ideal.subset_span ⟨i, rfl⟩))
  have le : ∀ J : Ideal e.w.V, (∀ i, δ i ∈ J) → π ∈ J := fun J t =>
    Ideal.span_le.2 (Set.range_subset_iff.2 t) (s.ge (Submodule.mem_span_singleton_self _))
  obtain rfl | z := eq_or_ne π 0
  · obtain ⟨k, t⟩ := w861245 e.toLoc P.1.ne_zero w
    exact ((w990750.w219399 e ha l).w368920 _ _ (w990750.w971575 P.2 ((Ideal.span_singleton_le_iff_mem _).2 w857491) t) w857491 x _ fun i => m _).unique
      ⟨w233179, fun i => (sub_eq_zero.1 (zero_dvd_iff.1 (d i))).symm⟩ ⟨m, fun _ => rfl⟩
  obtain ⟨k, t⟩ := w861245 e.toLoc (pow_ne_zero 2 z) w
  have u := (κ.v511422 ha hb o).map x
  rw [RingHom.map_det] at u
  obtain ⟨c, t⟩ := Ideal.mem_span_singleton.1 (le (Ideal.span {π ^ 2}) fun i => by
    rw [← vecMul_one δ, ← mul_nonsing_inv _ u, ← vecMul_vecMul]
    show ∑ j : Fin e.s.m, _ * _ ∈ _
    refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 ?_)
    have := w990750.w590779 (w990750.w219399 e ha l) w857491 m t d (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun h _).symm, sub_add_cancel_left, dvd_neg] at this
    exact this.trans (dvd_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)))
  exact ((Ideal.span_singleton_le_iff_mem _).2 w (le _ fun i => m _) (.of_mul_eq_one c
    (mul_left_cancel₀ z (by rw [mul_one, ← mul_assoc, ← pow_two, ← t])))).elim
theorem w503832 {x : a.R →+* e.w.V} {x₀} (h : x.comp η = e.ι.comp x₀) : ∃ x₁, x = e.ι.comp x₁ := by
  let q := Ideal.quotientMap (maximalIdeal e.w.V) e.ι κ.v387518.ge
  let ε := RingEquiv.ofBijective q ⟨Ideal.quotientMap_injective' κ.v387518.le, fun v => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨w, t⟩ := (κ.w644784.2 p e.toLoc).2.2.2.2.2.2.1 v
    exact ⟨Ideal.Quotient.mk _ w, (Ideal.Quotient.eq.2 ((w382937 _ _).2 t)).symm⟩⟩
  let z := ε.symm.toRingHom.comp ((Ideal.Quotient.mk _).comp x)
  choose τ hτ using fun i => Ideal.Quotient.mk_surjective (z (a.t i))
  obtain ⟨y, ⟨u, -⟩, -⟩ := w726954.w895915 p _ _ a.t ⟨a.w589363, a.w619158⟩ a.w368920 _ _ κ.w518100.2 (Ideal.mem_span_singleton_self _) z τ hτ
  have m : v974137 (maximalIdeal _) x (e.ι.comp y) := fun f =>
    Ideal.Quotient.eq.1 ((congrArg ε (DFunLike.congr_fun u f)).trans (ε.apply_symm_apply _))
  obtain ⟨x₁, s, t⟩ := κ.w448990 ha (x := y) (κ.v592540 κ.w518100) hb o (y := x₀) fun f => κ.v387518.le (by
    have := w988352 (w595010 m η) f
    rw [h] at this; exact Ideal.mem_comap.2 (map_sub e.ι _ _ ▸ this))
  exact ⟨x₁, κ.w520274 ha hb o (w141780 m (w445489 s _ κ.v387518.ge)) (by rw [h, ← t]; rfl)⟩
end w613442
theorem w269100 (k : w820043 w613442) : w594689 := k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.w056275 ha P l hb c h o, fun _ _ _ _ P m => κ.w714372 ha P m hb o⟩

end w581521.w380013.X
