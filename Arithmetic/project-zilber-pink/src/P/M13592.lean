import P.M85855
import P.M86607
import P.M26411
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.N
open Matrix w380013 w380013.w559729 w380013.K
open w933418 (w940399 v159054 v083616 Over)
open MvPolynomial (eval₂Hom)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L L' L'' d : ℕ} {a : w873598 e L} {b : w873598 e L'} {c : w873598 e L''}
  {α β : w427199 D.n ℚ} {T : w110935 e} (κ : X.w613442 e)
include κ
variable (ha : a ∈ e.𝒜 L) (hb : b ∈ e.𝒜 L') {η g} (o : Over a b η g β)
include ha hb o
omit κ ha hb o
theorem w730742 (w644784 : w460388) (w910061 : w748115) (e1 : w842124) (w694113 : w258687) : w544598 := w581521.w380013.w786381.up ( (w422338 w644784).mono fun {D _ p _} e κ M w335936 a ha M' cM' b hb => by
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
    exact ((DFunLike.congr_fun k₃ _).trans (congrArg (π.comp y₂) (w011662.1 i))).symm)
end w581521.w556393.N
