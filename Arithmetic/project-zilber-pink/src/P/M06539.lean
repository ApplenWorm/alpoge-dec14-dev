import P.M46895
import P.M17148

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w474055
open Matrix w380013 w380013.w559729 w380013.K w380013.X w570399 IsLocalRing
open w443636 (w538806 w630387 w839970 w861308 w914631 w655783 w621459 w414433 w622489)
open Lie (v298013)
open w933418 (w940399 v159054 v083616 Over)
open w476069 (G T)
open Ideal (mem_span_singleton mem_span_singleton_self)

variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p}
theorem w234572 {n k : ℕ} {A : Type} [CommRing A] {g h : w427199 n A} (w450000 : 0 < k) (c : w686899 p k g h) : w686899 p 1 g h :=
  fun i j => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ w450000) (c i j)
theorem swap {N : Type} [Monoid N] {h t s c c' : N} (u : IsUnit (s * c')) (a : h * s * c' = s) (b : s * c = t * s) (d : c * c' = c' * c) :
    h * t = t * h := u.mul_right_cancel (by
  rw [mul_assoc t, ← mul_assoc h, a, mul_assoc, ← mul_assoc t, ← b, mul_assoc, d, ← mul_assoc, ← mul_assoc, a])
theorem w663732 {g h : w397618 e} (u : w364621 e g = w364621 e h) : g = h := Matrix.map_injective w253639 u
theorem w435897 {t} (h : t ∈ T e.H ⊤) (d) : t * w364621 e (diagonal d : w397618 e) = w364621 e (diagonal d) * t := by
  obtain ⟨_, rfl⟩ := w476069.w358790 h
  rw [show w364621 e (diagonal d) = _ from diagonal_map (map_zero (w707046 e)), commute_diagonal]
theorem w646903 {R : Type} [CommRing R] {x : R →+* e.W} {g : w427199 e.s.N R} {E E' : w387038 e} (h : E' = (g.map (e.ι.comp x)).map e.w.V.subtype * E) :
    E' = w364621 e (g.map x) * E := h.trans (congrArg (· * E) (Matrix.ext fun _ _ => rfl))
theorem w261621.w857745 (κ : w261621 e) (w874362 : w476069.w334230) (w255345 : w753542) (w292208 : w983227) {F t S α L} {a : w873598 e L} {ξ y E} {ε : w397618 e} (f : w862183 e F) (ht : t ∈ T e.H ⊤)
    (al : w933418.w788159 D e.r 3 S α) (ha : a ∈ e.𝒜 L) (o : a.w662836 ξ y E) (b : v298013 e.H.L ε) (u : w364621 e ε * E * v083616 α = t * w364621 e F) : w060560 e.H ε := by
  obtain ⟨⟨j, h⟩, q, -⟩ := al
  obtain ⟨g₁, m₁, e₁⟩ := B.w756070 w292208 e (B.w014646.1 (B.w431263 κ.v371353 w874362 w255345 (w803180 h) (q := ⟨⟨3, Nat.prime_three⟩, κ.v371353.ne⟩) (j := 1)
    one_lt_two fun i j => by
      rw [pow_one, ← w410623]
      exact w480588 e.w672876.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.w080042 (Eq.dvd (Eq.symm c))⟩)) o
  obtain ⟨g₀, m₀, e₀⟩ := f.w857745 _ a ha _ _ E o
  have : w364621 e ε * g₁ = t * g₀⁻¹ := v745273 o (by
    rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (w141970 (κ.v271234.w667625 m₀).1)]
    rfl)
  refine κ.w227644 (κ.v807956 b ?_)
  rw [← mul_nonsing_inv_cancel_right g₁ (w364621 e ε) (w141970 (κ.v271234.w667625 m₁).1), this]
  exact mul_mem (mul_mem (w476069.w202949 ht) (w790433 κ.v271234 m₀)) (w790433 κ.v271234 m₁)

def w588642 {X : Prop} {S : w218171} (_ : X = w820043 S) (e : w579524 D 𝒞 p) : Prop := S e
variable {M k : ℕ} {a : w873598 e (3 * M)} {φ : a.R →+* a.R} {U J : w110935 e} {S : w508236 D.n} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {t₀ : w427199 e.s.N ℂ}
  {y : w295602 D.n ℝ} {E : w387038 e} {P : w397618 e}
def w722469 (I : w958087 a J φ k) (S : w508236 D.n) (E₀ : w387038 e) : Set (J.S →+* e.W) := {z | z ∈ J.w380327 ∧ ∃ α E ε, w933418.w788159 D e.r 3 S α ∧
  a.w662836 ((e.ι.comp z).comp I.x) (v159054 α D.y₀) E ∧ w364621 e ε * E * v083616 α = E₀ ∧ w686899 p k (I.e.map z) ε}
namespace w261621
variable (κ : w261621 e)
include κ
theorem v638756 : p ≠ 2 := by have := κ.v371353; omega
theorem v738330 (w874362 : w476069.w334230) (w255345 : w753542) (w292208 : w983227) (el : w760503) (eps : w015664) (w410163 : w842124) (w694113 : w258687) (nb : w588642 (rfl : w375998 = w820043 _) e) (f : w862183 e F)
    (ht₀ : t₀ ∈ T e.H ⊤) (r : w816339 e (t₀ * w364621 e F)) (w335936 : M.Coprime p) (ha : a ∈ e.𝒜 _) (w384715 : w933418.Lift a φ) (rk : w933418.w014786 D.y₀ e.𝔱 S)
    (hy : y ∈ D.v460018 S D.y₀) {x₀} (o : a.w662836 (e.ι.comp x₀) y E) (hP : w394300 e a e.w836620 x₀ P) (w568150 : w925180 e.H e.μ P) (k : ℕ) :
    ∃ (U J : w110935 e) (I : w958087 a J φ k) (ϖ : U.S →+* J.S), ∃ x, ∃ z ∈ J.w380327, w763072 I ϖ x ∧ w219439 a J I.x ∧ z.comp I.x = x₀ ∧
      ∀ b, (∀ z ∈ w722469 I S (t₀ * w364621 e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b := by
  have w := w788783 κ.w644784 e.toLoc
  obtain ⟨-, ⟨U₀, x', n₀, un⟩, w074350⟩ := nb M w335936 a ha
  obtain ⟨y₁, ⟨rfl, s₁⟩, -⟩ := un _ (.id _) x₀ κ.w518100.2 ⟨_, _, _, o, fun c _ => ⟨x₀ c, rfl, rfl⟩⟩
  obtain ⟨U, π₁, hm, w347106, -, -, un⟩ := (w410163 p _ _ U₀ w).2.2.2.2.1 (w644965 e.H e.μ ((e.Φ a φ).map x'))
  obtain ⟨y₀, rfl, -⟩ := un _ y₁ κ.w518100.2 (w303627 y₁ ▸ w443636.w262128 w.1 κ.w518100 κ.v638756 (w990750.w219399 e ha w384715) (κ.w793426 ha κ.w518100 κ.w271016 hP w384715)
    (w685102 (w858843 e.tow681938) κ.w518100.1 (κ.w717462 ha κ.w518100 κ.w271016 hP) w568150))
  have pull : ∀ {U V : w110935 e} {x π}, w219439 a U x → w954675 U V π → w219439 a V (RingHom.comp π x) := fun h k =>
    ⟨fun i => (congrArg _ (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp _) ((k.w403562 z).trans u)⟩
  have n₁ := pull n₀ hm
  have s₀ : y₀ ∈ U.w380327 := (hm.w403562 y₀).symm.trans s₁
  obtain ⟨-, w807418, w684822⟩ := w074350 U _ n₁
  obtain ⟨J, I, ϖ, w684822⟩ := w684822 φ k w384715 (w303627 π₁ ▸ w347106 :)
  rw [RingHom.comp_assoc] at o ⊢
  generalize π₁.comp x' = x at o n₁ w807418 w684822 ⊢
  have w899098 := w684822.hm.2.1
  obtain ⟨z, sz, rfl, cl⟩ := v006164 w w410163 w694113 el w684822.hm.1 w684822.hm.2.2.1 (𝒪 := w722469 I S (t₀ * w364621 e F)) s₀ fun b v => by_contra fun c => by
    obtain ⟨α, E', z', al, w399938, o', w986091⟩ := w807418 S (.inr rk) y₀ s₀ y hy E b o (w113031 w.2.1 w.2.2.1 c)
    obtain ⟨x₁, ε₁, f1, f2, w207706, w816711, w337210⟩ := r.2 M w335936 a ha α _ E' (w385556 al) o'
    obtain ⟨z₁, s, rfl⟩ := w443636.w277735 el eps (κ.w644784.2 p e.toLoc).2.2.1 w w410163 (fun v => ((κ.w644784.2 p e.toLoc).2.2.2.2.2.2.1 v).imp
      fun _ => (X.w382937 _ _).2) w399938 fun i => (congrArg z' (n₁.1 i)).symm.trans (DFunLike.congr_fun f1 _)
    obtain rfl : z₁.comp x = x₁ := w538527 f1
    obtain ⟨P₁, h₁⟩ := κ.w901181 ha κ.w518100 κ.w271016 (z₁.comp x)
    obtain ⟨z₂, ⟨rfl, c₂⟩, -⟩ := w684822.un _ _ z₁ P₁ _ ε₁ κ.w518100 κ.w271016 (κ.w793426 ha κ.w518100 κ.w271016 h₁ w384715) (κ.w857745 w874362 w255345 w292208 f ht₀ al ha o' f2 w816711) w207706
      w621459 (w337210 _ h₁)
    exact κ.v253188 w986091 (v z₂ ⟨(w684822.hm.1.w403562 z₂).symm.trans s, α, E', ε₁, al, w899098 ▸ o', w816711, c₂⟩)
  exact ⟨U, J, I, ϖ, x, z, sz, w684822, w899098 ▸ pull n₁ w684822.hm.1, w899098 ▸ rfl, cl⟩
variable {I : w958087 a J φ k} {z : J.S →+* e.W} (sz : z ∈ J.w380327)
include sz
theorem w006465 {ϖ : U.S →+* J.S} {x} (w684822 : w763072 I ϖ x) (b : w664428 p e.H (e.v157470 a φ) e.w836620 (z.comp I.x) P) (w151872 : w697109 e.w836620 P (I.c.G.map z) (I.e.map z))
    {c} (m : c ∈ G e.H ⊤ ⊤) (f : w925180 e.H e.μ c) (cc : w697109 e.w836620 P P c) : ∃ h ∈ w619142 e.H e.μ e.w836620, w686899 p k (h * I.e.map z * c) (I.e.map z) := by
  have u := w141970 (κ.w942977.w667625 m).1
  rw [w684822.hm.2.1] at b
  obtain ⟨z₂, ⟨e₅, c₂⟩, -⟩ := w684822.un _ _ (z.comp ϖ) P _ _ κ.w518100 κ.w271016 b (κ.w227644 (mul_mem (κ.v807956 (w468587 I.fr.1.1 z) (I.fr.1.2 ℂ ((w707046 e).comp z)))
    (w790433 κ.w942977 m))) (w318516 (w384863 I.fr.2.1 z) (v165967 f u)) (w414433 z I.ok.2.2) (w051461 (w832757 (mul_nonsing_inv _ u) cc) w151872)
  obtain ⟨h, w005041, c₃⟩ := w684822.tr _ z z₂ κ.w518100 κ.w382937.isPrime e₅.symm
  rw [show z.comp J.j = _ from sz] at c₃
  exact ⟨h, w005041, w861308 (w655783 _ (w861308 (w839970 c₃) c₂)) (w630387 (nonsing_inv_mul_cancel_right _ _ u))⟩
theorem v054060 (w450000 : 0 < k) (ht₀ : t₀ ∈ T e.H ⊤) (cl : ∀ b, (∀ z ∈ w722469 I S (t₀ * w364621 e F), (p : e.W) ∣ z b) → (p : e.W) ∣ z b) {t θ} (ht : t ∈ w931492 e)
    (w583709 : w364621 e F * v083616 θ = w364621 e (t * F)) (w623347 : ∀ x ∈ D.v460018 S D.y₀, v159054 θ x = x) (w355749 : ∀ α, w933418.w788159 D e.r 3 S α → Commute α θ)
    (hy : y ∈ D.v460018 S D.y₀) (o : a.w662836 (e.ι.comp (z.comp I.x)) y E) (q : w161096 a (e.ι.comp (z.comp I.x)) θ) :
    ∃ c, E * v083616 θ = w364621 e c * E ∧ w686899 p 1 (I.e.map z * c) (t * I.e.map z) := by
  obtain ⟨ω, Γ, w046180, -, q⟩ := q
  have w := w788783 κ.w644784 e.toLoc
  have ev : ∀ z ∈ J.w380327, (I.e * Γ.map I.x - t.map J.j * I.e).map z = I.e.map z * Γ.map (z.comp I.x) - t * I.e.map z := fun z s => by
    rw [Matrix.map_sub _ (map_sub z), Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp,
      ← RingHom.coe_comp, show z.comp J.j = _ from s, RingHom.coe_id, Matrix.map_id]
  have h₂ : w686899 p 1 (I.e.map z * Γ.map (z.comp I.x)) (t * I.e.map z) := fun i j => by
    rw [pow_one, ← ev z sz]
    refine mem_span_singleton.2 (w443636.v780494 w.2.2.1.isPrime ((cl (I.x ω * (I.e * Γ.map I.x - t.map J.j * I.e) i j)
      fun z' ⟨s, α, E', ε', al, o', u, c⟩ => ?_).trans (map_mul z _ _).dvd) (κ.v253188 w046180))
    rw [map_mul]
    by_cases d : (p : e.W) ∣ z' (I.x ω)
    · exact d.mul_right _
    have h₃ := w646903 (q (e.ι.comp (z'.comp I.x)) _ _ o' (by
      rw [← w354353, ← (w355749 α al).eq, w354353, w623347 _ ⟨(w274052 e).elim fun _ c => c.1, (sub_self D.y₀).symm ▸ zero_mem _⟩])
      ((w113031 w.2.1 w.2.2.1 d).map e.ι))
    have h₄ : ε' * Γ.map (z'.comp I.x) = t * ε' := w663732 (v745273 o' (w525376 al.1.choose_spec (by
      obtain ⟨_, rfl⟩ := w476069.w358790 ht.1
      rw [w014189, w014189, Matrix.mul_assoc _ _ E', ← h₃, ← Matrix.mul_assoc, Matrix.mul_assoc _ (v083616 _), ← w728465, ← (w355749 α al).eq, w728465,
        ← Matrix.mul_assoc, u, Matrix.mul_assoc _ _ E', Matrix.mul_assoc _ _ (v083616 α), u, Matrix.mul_assoc, w583709, w014189, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, w435897 ht₀])))
    have := w234572 w450000 (w861308 (w655783 _ c) (w861308 (w630387 h₄) (w914631 t (w839970 c)))) i j
    rw [pow_one, ← ev z' s] at this
    exact (mem_span_singleton.1 this).mul_left _
  exact ⟨_, w646903 (q _ _ _ o (w623347 y hy) w046180), h₂⟩
omit sz in
theorem v821038 {h n π : w397618 e} {l j} (w902116 : n ∈ G e.H ⊤ ⊤) (w653472 : IsUnit (diagonal l)) (fj : w609625 e.H π j) (w177911 : IsUnit (l j ^ (2 * (p - 1)) - 1))
    (w319233 : w686899 p 1 (h * n * diagonal l) n) : ∃ (x : e.W) (v : w295602 e.s.N e.W), IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧
      π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j := by
  obtain ⟨b, hb⟩ := ((Pi.isUnit_iff.1 (isUnit_diagonal.1 w653472)) j).exists_left_inv
  refine ⟨b, n *ᵥ Pi.single j 1, ?_, ?_, by rw [mulVec_mulVec, (w481399 (κ.w507285 (.id _)).2 fj.2.1 w902116).eq, ← mulVec_mulVec, fj.2.2], fun a => ?_⟩
  · have := (((IsUnit.of_mul_eq_one _ hb).pow (2 * (p - 1))).mul w177911).neg
    rwa [mul_sub, ← mul_pow, hb, one_pow, mul_one, neg_sub] at this
  · obtain ⟨a, -, h⟩ := exists_of_isUnit_sum (s := Finset.univ) (f := fun a => n⁻¹ j a * n a j)
      (((congrFun₂ (nonsing_inv_mul _ (w141970 (κ.w942977.w667625 w902116).1)) j j).trans (one_apply_eq j)).symm ▸ isUnit_one :)
    exact ⟨a, by simpa using isUnit_of_mul_isUnit_right h⟩
  have := (mem_span_singleton.1 (w319233 a j)).mul_left b
  rw [pow_one, Matrix.sub_apply, mul_diagonal, mul_sub, mul_left_comm, hb, mul_one] at this
  rw [mulVec_mulVec]
  simpa using this
end w261621

theorem w848565 (k : w820043 w613442) (aut : w476069.w781405) (w874362 : w476069.w334230) (w255345 : w753542) (w292208 : w983227) (el : w760503) (eps : w015664) (w410163 : w842124) (w694113 : w258687) (w435575 : w943314)
    (nb : w375998) (w150603 : w794137) (w657326 : w779700) (w444312 : w774716) : w915286 := ((w776711 k aut).v873474 ((w358629 w435575).v873474 (w820043.v873474 nb (w820043.v873474 w150603 (w820043.v873474 w657326 w444312))))).mono
    fun {D _ p _} e 𝔥 k E₀ w450000 r i wi w898040 => by
  obtain ⟨κ, ⟨_, w435575⟩, nb, w150603, w657326, w444312⟩ := 𝔥
  replace w444312 := (w444312 k E₀ r).2.2
  obtain ⟨F, t₀, ht₀, f, rfl⟩ := r.1
  obtain ⟨S, θ', l, π, y, hy, g, hg, rk, w249014, sr, ⟨j, fj, w177911⟩, hθ⟩ := w150603 F f i wi w898040
  have w := w788783 κ.w644784 e.toLoc
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ w.1.ne_zero⟩
  let R : w427199 e.s.N (ZMod (p ^ 1)) → w427199 D.n ℚ → Prop := fun x θ => ∃ t ∈ w931492 e, v747052 D p θ ∧ w364621 e F * v083616 θ = w364621 e (t * F) ∧ w686899 p 1 t (w622489 _ x) ∧
    Commute θ θ' ∧ (∀ x ∈ D.v460018 S D.y₀, v159054 θ x = x) ∧ ∀ α, w933418.w788159 D e.r 3 S α → Commute α θ
  choose! ϑ w370961 using fun x (h : ∃ θ, R x θ) => h
  obtain ⟨M, w335936, a, ha, ξ, E, o, q⟩ := κ.deep eps ((e.w883369.dense.2 S rk).2 y hy) (((Set.toFinite {x | ∃ θ, R x θ}).image ϑ).insert θ')
    (Set.forall_mem_insert.2 ⟨⟨sr.1, sr.2.1⟩, Set.forall_mem_image.2 fun x h => let ⟨_, _, a, _, _, _, b, _⟩ := w370961 x h; ⟨a, b y hy⟩⟩)
  obtain ⟨g₁, m₁, e₁⟩ := f.w857745 _ a ha _ _ _ o
  have e₂ : g * g₁⁻¹ * E = g * w364621 e F := by rw [e₁, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (w141970 (κ.v271234.w667625 m₁).1)]
  obtain ⟨x₀, ε, t₁, ht₁, rfl, w814115, w228104, e₃, h⟩ := w657326 M w335936 a ha θ' y E l ξ _ (mul_mem hg (w790433 κ.v271234 m₁)) o (e₂ ▸ sr)
  obtain ⟨φ, w384715⟩ := w990750.w305302 e ha
  have ok := w990750.w219399 e ha w384715
  obtain ⟨P, hP⟩ := κ.w901181 ha κ.w518100 κ.w271016 x₀
  obtain ⟨u, w109143, w144888, du⟩ := h P hP
  have w568150 := w466390 w814115.1.1 w228104 (w318516 (w885129 _) (w443636.w283867 w109143)) w144888
  have w858668 := κ.w793426 ha κ.w518100 κ.w271016 hP w384715
  obtain ⟨U, J, I, ϖ, x, z, sz, w684822, w771071, rfl, cl⟩ := κ.v738330 w874362 w255345 w292208 el eps w410163 w694113 nb f ht₀ r w335936 ha w384715 rk hy o hP w568150 k
  have w151872 := w443636.w993498 w.1 κ.w518100 κ.v638756 ok I w858668 ((((w435575 _ _ _ ok _ rfl _ J w κ.w271016).2 k I).2 _ _ z P κ.w518100 κ.w271016 w858668).1 w568150)
  clear w435575 nb w150603 w657326 h
  obtain ⟨ω, Γ, w046180, w576628, hΓ⟩ := q θ' (.inl rfl)
  replace hΓ := w646903 (hΓ _ _ _ o sr.2.1 w046180)
  replace w576628 := (w179757 w576628 (z.comp I.x)).1
  generalize Γ.map (z.comp I.x) = c' at hΓ w576628
  have e₄ : ε * c' = diagonal l * ε := w663732 (v745273 o (by
    rw [w014189, w014189, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, e₃, Matrix.mul_assoc (w364621 e _), Matrix.mul_assoc t₁, e₂,
      Matrix.mul_assoc t₁, sr.2.2.2.1, ← Matrix.mul_assoc t₁, w435897 ht₁, Matrix.mul_assoc]))
  have w036358 := w141970 w814115.1.1
  have w653472 : v298013 e.H.L (diagonal l) := by
    rw [← mul_nonsing_inv_cancel_right ε (diagonal l) w036358, ← e₄]; exact w814493 (w814493 w814115.1 w576628) (w472369 w814115.1)
  have δ := (κ.w507285 (.id _)).2
  have w415404 := κ.v807956 w814115.1 (w814115.2 ℂ (w707046 e))
  have ge := κ.v807956 (w468587 I.fr.1.1 z) (I.fr.1.2 ℂ ((w707046 e).comp z))
  obtain rfl : ε⁻¹ * (diagonal l * ε) = c' := by rw [← e₄, nonsing_inv_mul_cancel_left _ _ w036358]
  obtain ⟨h, w005041, c₄⟩ := κ.w006465 sz w684822 w858668 w151872 (mul_mem (w790433 κ.w942977 w415404) (mul_mem (w476069.w202949 (tor δ w653472 w826329)) w415404))
    (w318516 (v165967 w228104 w036358) (w318516 (w885129 l) w228104)) (w051461 (w051461 w144888 (by
      rw [w697109, mul_assoc, ← du, ← mul_assoc, ← mul_assoc, w237790, commute_diagonal, diagonal_map (map_zero _)]; rfl))
      (w832757 (mul_nonsing_inv _ w036358) w144888))
  refine ⟨h, w444312 M w335936 a ha J φ I w384715 w771071 z ⟨sz, fun b v => cl b fun z' ⟨s, α, E, ε, al, o, u, c⟩ =>
    v z' ⟨s, α, E, ε, w385556 al, o, u, (one_mul ε).symm ▸ c⟩⟩ θ' y E _ h w005041 sr.1 sr.2.1 o hΓ c₄, π, w249014, fun ν v w595371 w743629 => ?_,
    κ.v821038 (mul_mem ge (w790433 κ.w942977 w415404)) w653472.1 fj w177911
      (w861308 (w630387 (by simp only [mul_assoc, mul_nonsing_inv _ w036358, mul_one])) (w655783 ε⁻¹ (w234572 w450000 c₄)))⟩
  obtain ⟨θ, s, hs, a1, a2, a3, w560602⟩ := hθ ν v w595371 w743629
  obtain ⟨n, hn⟩ := w443636.w609940 (k := 1) (f := s) w.1 κ.w518100 κ.w271016 (w858843 e.tow681938) w.2.2.1.isPrime w621459 w621459 (let ⟨_, z⟩ := w476069.w358790 hs.1; z ▸ w885129 _) (by
    obtain ⟨_, z⟩ := w476069.w358790 hs.1
    rw [w697109, hs.2, z]; exact commute_diagonal _ _)
  have ex : ∃ θ, R n θ := ⟨θ, s, hs, a1, a2, hn, w560602⟩
  obtain ⟨t, ht, -, w583709, w462446, w810668, w623347, w355749⟩ := w370961 n ex
  obtain ⟨c, h₁, h₂⟩ := κ.v054060 sz w450000 ht₀ cl ht w583709 w623347 w355749 hy o (q _ (.inr ⟨n, ex, rfl⟩))
  generalize ε⁻¹ * (diagonal l * ε) = c' at hΓ w576628 c₄
  have h₅ : c * c' = c' * c := w663732 (v745273 o (by
    rw [w014189, w014189, Matrix.mul_assoc, ← hΓ, ← Matrix.mul_assoc, ← h₁, Matrix.mul_assoc, ← w728465, w810668.eq, w728465, ← Matrix.mul_assoc,
      hΓ, Matrix.mul_assoc, h₁, Matrix.mul_assoc]))
  have h₆ := w538806.1 (w861308 (w839970 a3) (w861308 hn (w839970 w462446)))
  have h₇ := w538806.1 (w234572 w450000 c₄)
  replace h₂ := w538806.1 h₂
  rw [w538806, map_mul, map_mul, h₆]
  simp only [map_mul] at h₂ h₇
  exact swap (((κ.w942977.w667625 ge).1.map _).mul (w576628.1.map _)) h₇ h₂ (by rw [← map_mul, h₅, map_mul])

end w581521.w556393.w474055
