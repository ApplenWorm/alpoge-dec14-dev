import P.M09883

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.N
open Matrix w380013 w380013.w559729 w380013.K
open w933418 (w940399 v159054 v083616 Over)
open MvPolynomial (eval₂Hom)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L L' L'' d : ℕ} {a : w873598 e L} {b : w873598 e L'} {c : w873598 e L''}
  {α β : w427199 D.n ℚ} {T : w110935 e} (κ : X.w613442 e)
include κ

theorem w622765 (ha : a ∈ e.𝒜 L) (l : 3 ∣ L) {η g θ h} (o : Over c a η g α) (o' : Over a b θ h β) :
    Over c b (η.comp θ) (GeneralLinearGroup.map η h * g) (β * α) := by
  obtain ⟨φ, u⟩ := w990750.w305302 e ha
  rw [w933418.Over, show (GeneralLinearGroup.map η h * g).1 = h.1.map η * g.1 from rfl]
  refine ⟨fun i => ?_, (X.w813319 e.tow681938).2 (w318516 (w384863 (X.w628838 o') η) (X.w628838 o)), fun x => (one_smul _ _).trans
    (e.hH.2.1 ▸ (w939312 (w179757 (X.w174498 o') η) (X.w174498 o)).1.2 x), fun x y E h => ?_⟩
  · have := w581521.w568236.w126605 (X.w848484 o (.id _) φ i) (w261987 (w990750.w219399 e ha u) o' ⟨c.w589363, c.w619158⟩ η φ (.id _) (c.d i))
    rw [← e.hH.2.1, ← X.v714144 (a := c) i]
    exact this
  · obtain ⟨F, F', u, u', v⟩ := o.2.2.2 x y E h
    obtain ⟨F'', w, w'⟩ := X.w121208 κ.v371353 l o' u'
    rw [Nat.cast_one, one_smul] at v
    refine ⟨F, F'', u, w354353 β α y ▸ w, ?_⟩
    rw [Nat.cast_one, one_smul, w728465, ← Matrix.mul_assoc, w', Matrix.mul_assoc, v, ← Matrix.mul_assoc]
    exact congrArg (· * F) (Matrix.map_mul (f := e.w.V.subtype.comp x)).symm
theorem w511153 {M N : ℕ} {b : w873598 e (3 * M)} (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 _) (w335936 : M.Coprime p) (cd : d.Coprime p) (h : w940399 D D d β)
    (cN : N.Coprime p) (l : L ∣ 3 * N) (l' : M * d ^ 2 ∣ N) {ξ w005195 y E E'} (o : a.w662836 (e.ι.comp ξ) y E) (o' : b.w662836 w005195 (v159054 β y) E') :
    ∃ c ∈ e.𝒜 (3 * N), ∃ η g η' g', ∃ ζ : c.R →+* e.W, ∃ E₁, Over c a η g 1 ∧ Over c b η' g' β ∧ ζ.comp η = ξ ∧
      (e.ι.comp ζ).comp η' = w005195 ∧ c.w662836 (e.ι.comp ζ) y E₁ := by
  obtain ⟨b₁, m₁, x₁, η₁, g₁, ⟨_, u₁⟩, rfl, o₁⟩ := e.w369873.w548916 M d β y b hb w005195 E' w335936 cd h (X.w035550 o) o'
  obtain ⟨b₂, m₂, x₂, η₂, g₂, ⟨_, w188269⟩, rfl, o₂⟩ := e.w369873.up _ N (mul_assoc 3 M _ ▸ mul_dvd_mul_left 3 l') cN b₁ m₁ _ y _ u₁
  obtain ⟨a₂, m₃, x₃, η₃, g₃, ⟨_, u₃⟩, t, w165681⟩ := e.w369873.up _ N l cN a ha _ y _ o
  obtain ⟨c, m, η, η', g, g', ζ, v, v', rfl, rfl, E₁, u⟩ := e.w369873.meet _ a₂ m₃ b₂ m₂ _ _ y _ _ u₃ w188269
  have v := w622765 κ m₃ (dvd_mul_right _ _) v w165681
  have v' := w622765 κ m₂ (dvd_mul_right _ _) v' (w622765 κ m₁ ((dvd_mul_right _ _).mul_right _) o₂ o₁)
  simp only [mul_one] at v v'
  obtain ⟨ζ, rfl⟩ := κ.w503832 m ha v t
  exact ⟨c, m, _, _, _, _, ζ, E₁, v, v', RingHom.ext fun f => w671525 _ (DFunLike.congr_fun t f), rfl, u⟩
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
theorem w092481 : w377851 p η := w868790 ⟨a.w589363, a.w619158⟩ a.w368920 ⟨b.w589363, b.w619158⟩ b.w368920 a.dt (κ.v511422 ha hb o)
theorem w622479 (w694113 : w258687) {x : a.R →+* T.S} {f : _ → a.R} (t : ∀ i, x (f i) = T.t i) : w377851 p (eval₂Hom T.j fun i => x (η (b.t i))) := by
  obtain ⟨-, δ, d1, -, d3⟩ := w694113 p _ _ T (w788783 κ.w644784 _)
  have k : ∀ f : Fin e.s.m → a.R, (of fun i l => δ i (x (f l))) = (of fun i l => δ i (x (a.t l))) * x.mapMatrix (of fun j l => a.d j (f l)) :=
    fun f => Matrix.ext fun i l => (w102136 ha T.pad.2.toIsHausdorff x _ _).trans (by simp [Matrix.mul_apply])
  refine d3 _ ?_
  rw [k, det_mul, ← x.map_det]
  exact (isUnit_det_of_right_inverse ((k f).symm.trans (Matrix.ext fun i l => (congrArg _ (t l)).trans ((d1 i).2 l)))).mul
    ((κ.v511422 ha hb o).map x)
omit κ ha hb o

theorem v814383 (w644784 : w460388) (w910061 : w748115) (e1 : w842124) (w694113 : w258687) : w350496 := (v457408 w644784).mono fun {D _ p _} e κ M w335936 a ha M' cM' b hb => by
  have w := w788783 w644784 e.toLoc
  refine ⟨fun η g β U x ⟨d, cd, h⟩ o nb => ⟨w092481 κ ha hb o, (w179757 (X.w174498 o) x).1, w384863 (X.w628838 o) x,
    (w990750.w305302 e ha).elim fun _ l => w261987 (w990750.w219399 e ha l) o U.pad x,
    fun B _ φ z G G' P l u v => κ.w955724 ha P l hb cd h o u v, fun z j => ?_⟩,
    fun β U V x x' y E E' z s z' s' ⟨d, cd, h⟩ nb w011662 u u' M₀ c₀ => ?_⟩
  · obtain ⟨y, E, u⟩ := nb.2 z j
    obtain ⟨E', u', v⟩ := X.w121208 κ.v371353 (dvd_mul_right _ _) o u
    exact ⟨y, E, E', u, u', v⟩
  have cN := (w335936.mul_left c₀).mul_left (cM'.mul_left (cd.pow_left 2))
  obtain ⟨c, m, η, g, η', g', ζ, E₁, o, o', t, t', v⟩ := w511153 κ (ξ := z.comp x) ha hb cM' cd h cN
    (mul_dvd_mul_left 3 ((dvd_mul_right _ _).mul_right _)) (dvd_mul_left _ _) u u'
  obtain ⟨B, y₀, w595534, q⟩ := v381367 (W := e.W) w910061 w.1 ⟨b.w589363, b.w619158⟩ b.w368920
  obtain ⟨π₀, ⟨rfl, j₀⟩, -⟩ := q _ V.j x' V.pad.2
  obtain ⟨B₁, _, i₁, y₁, P₁, f₁, k₁, r₁⟩ := w910061 p _ _ U.S η w.1 ⟨c.w589363, c.w619158⟩ (w092481 κ m ha o) x U.pad.1
  obtain ⟨w₁, ⟨rfl, rfl⟩, -⟩ := r₁ _ z ζ w.2.1.2 t
  obtain ⟨π₁, ⟨k, j₁⟩, -⟩ := q _ (i₁.comp U.j) (y₁.comp η') P₁.2
  obtain ⟨B₂, _, i₂, y₂, P₂, f₂, k₂, r₂⟩ := w910061 p _ _ B₁ π₀ w.1 V.pad ((w694113 p _ _ B w).1 V π₀
    ⟨j₀, fun i => (congrArg π₀ (w595534 i)).symm.trans (w011662.1 i)⟩) π₁ P₁.1
  obtain ⟨w₂, ⟨rfl, rfl⟩, -⟩ := r₂ _ w₁ z' w.2.1.2 ((q _ (.id _) ((z'.comp π₀).comp y₀) w.2.1.2).unique ⟨rfl, (congrArg z'.comp j₀).trans s'⟩
    ⟨(congrArg w₁.comp k).trans (RingHom.ext fun f => w671525 _ (DFunLike.congr_fun t' f)), (congrArg w₁.comp j₁).trans s⟩)
  obtain ⟨T, π, w₃, hm, w293545, rfl⟩ := v387518 (U := U.up _ P₂ (f₁.comp f₂)) w e1 w.2.1.2 w.2.2.1.isPrime w₂
  have k₁ := congrArg (π.comp i₂).comp k₁
  have k₃ := (congrArg (π.comp i₂).comp k).symm.trans (congrArg (fun f => (π.comp f).comp y₀) k₂).symm
  have t : ∀ i, (π.comp i₂).comp y₁ (η (a.t i)) = T.t i := fun i =>
    (DFunLike.congr_fun k₁ _).trans ((congrArg (π.comp (i₂.comp i₁)) (nb.1 i)).trans (hm.2 i))
  refine ⟨_, cN, (dvd_mul_left _ _).mul_right _, c, m, η, g, η', g', E₁, T, π.comp (i₂.comp i₁), π.comp y₂, (π.comp i₂).comp y₁, w₃,
    (hm.w403562 w₃).symm.trans s, o, o', hm, w293545, ?_, ?_, w622479 κ m m X.w320527 w694113 t, k₁, k₃, rfl, rfl, v⟩
  · exact (congrArg (π.comp y₂).comp j₀).symm.trans ((congrArg (fun f => (π.comp f).comp B.j) k₂).trans
      ((congrArg (π.comp i₂).comp j₁).trans hm.1))
  · convert w622479 κ m hb o' w694113 t using 3 with i
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (w011662.1 i))).symm

end w581521.w556393.N
