import P.M31649
import P.M05561

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w443636
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846 IsLocalRing
open Ideal (mem_span_singleton)
open w692049 (w555103)
open Lie (v298013)
open w933418 (w940399 v159054 v083616)

theorem w125884 : w280016 fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A], w590302 p A → w476069.w161820 H A := fun _ _ H s =>
  ⟨(w825663 H.L ℤ).det.natAbs + 3, by omega, fun _ p _ hp c _ A _ P => s.w113447 le_rfl (by
    obtain ⟨u, v, e⟩ : IsCoprime (p : A) _ := Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 fun d => (hp.dvd_factorial.1 d).not_gt c)
    exact isUnit_of_mul_isUnit_right (w324479 P.2 isUnit_one (b := v * _) ⟨-u, by linear_combination e⟩))⟩
section
variable {n l : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {A W : Type} [CommRing A] [CommRing W] {σ : W →+* W} {g g' : w427199 n W}
theorem w110250 (h : g ∈ w619142 H μ σ) (h' : g' ∈ w619142 H μ σ) : g * g' ∈ w619142 H μ σ := ⟨mul_mem h.1 h'.1, by rw [Matrix.map_mul, h.2, h'.2]⟩
theorem w051850 (h : w060560 H g) (h' : w060560 H g') : w060560 H (g * g') :=
  ⟨(w939312 (v599770 h.1) (v599770 h'.1)).1, fun F _ f => by rw [Matrix.map_mul]; exact mul_mem (h.2 F f) (h'.2 F f)⟩
theorem w305617 (h : w060560 H g) (z : W →+* A) : w060560 H (g.map z) := ⟨(w179757 (v599770 h.1) z).1, fun F _ f => h.2 F (f.comp z)⟩
variable (γ : w476069.w161820 H W) (h : g ∈ w619142 H μ σ)
include γ h
theorem w236193 : w231902 H (w476069.w095070 ⊤ μ) g := ⟨γ.w667625 h.1, fun i j => not_imp_comm.1 ((γ.w484050 h.1).2 i j)⟩
theorem w766002 : g⁻¹ ∈ w619142 H μ σ := let ⟨_, a, e, _⟩ := γ.w086024 h.1
  ⟨inv_eq_right_inv e ▸ a, by rw [w769529 (w433939 (w236193 γ h)), h.2]⟩
theorem w248300 : w060560 H g := ⟨γ.w667625 h.1, fun _ _ f => w476069.w558780 f γ.two (w476069.w359530 le_top h.1)⟩
end

variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D 𝒞 p)
def w588642 {Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop} (_ : w632955 Q) : Prop := ∃ c, Q e c
structure w947202 : Prop where
  w644784 : w460388
  w410163 : w842124
  w430807 : w703814
  el : w760503
  eps : w015664
  w213413 : w183076
  w435575 : w943314
  nb : w375998
  span : w350496
structure w613442 (𝔥 : w947202) : Prop where
  h3 : 3 < p
  w113447 : w476069.w161820 e.H e.W
  fb : w588642 e (toE (toP w581521.w568236.v795964))
  w213413 : w588642 e 𝔥.w213413
  w435575 : w588642 e (toE (toP 𝔥.w435575))
  nb : w588642 e 𝔥.nb
  span : w588642 e 𝔥.span
theorem v457408 (𝔥 : w947202) : w632955 fun e _ => w613442 e 𝔥 :=
  w722487 (toE (toP w125884)) <| w722487 (toE (toP w581521.w568236.v795964)) <| w722487 𝔥.w213413 <| w722487 (toE (toP 𝔥.w435575)) <| w722487 𝔥.nb <| w722487 𝔥.span <|
    w220504 fun _ _ p _ e _ h3 _ a _ b _ c _ d _ f _ g => ⟨h3, g _ (𝔥.w644784.2 p e.toLoc).2.1, ⟨0, f⟩, ⟨0, d⟩, ⟨0, c⟩, ⟨0, b⟩, ⟨0, a⟩⟩
structure w716763 (k : ℕ) where
  M : ℕ
  w335936 : M.Coprime p
  a : w873598 e (3 * M)
  ha : a ∈ e.𝒜 (3 * M)
  U : w110935 e
  φ : a.R →+* a.R
  I : w958087 a U φ k
  w384715 : w933418.Lift a φ
  nb : w219439 a U I.x
variable {e} {k : ℕ} {J J' : w716763 e k} {z : J.U.S →+* e.W} {z' : J'.U.S →+* e.W} {α β : w427199 D.n ℚ} {y : w295602 D.n ℝ} {E E' E₀ : w387038 e}
  {g g' c h s : w397618 e} {𝔥 : w947202}
abbrev w716763.w662836 (J : w716763 e k) (z : J.U.S →+* e.W) := J.a.w662836 ((e.ι.comp z).comp J.I.x)
theorem w716763.v482476 (J : w716763 e k) (z : J.U.S →+* e.W) : IsUnit (J.I.e.map z).det := w141970 (w305617 J.I.fr.1 z).1.1
theorem w663732 (u : w364621 e g = w364621 e g') : g = g' := Matrix.map_injective (Subtype.val_injective.comp (w671525 e.toLoc)) u
theorem w243675 : w364621 e (1 : w397618 e) = 1 := map_one (e.w.V.subtype.comp e.ι).mapMatrix
theorem w808056 : v747052 D p α → v747052 D p β → v747052 D p (α * β) := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul_left c, w138600 b d⟩
theorem w116634 : v747052 D p α → v747052 D p α⁻¹ := fun ⟨_, a, b⟩ => ⟨_, a, w991288 b⟩
theorem w177424 (h : w940399 D D 1 α) : v747052 D p α := ⟨1, Nat.coprime_one_left p, h⟩
theorem w033660 : z ∈ w131897 J.I E₀ ↔ z ∈ J.U.w380327 ∧ w056596 J.U (w649967 J.I E₀ 1) z :=
  and_congr_right' (forall_congr' fun _ => imp_congr_left ⟨fun h z _ o => h z o, fun h z o => h z o.1 o⟩)
theorem w408059 : g ∈ w357067 e k E₀ ↔ g ∈ w619142 e.H e.μ e.w836620 ∧ ∀ J : w716763 e k, ∀ z ∈ w649967 J.I E₀ g, w056596 J.U (w649967 J.I E₀ 1) z :=
  and_congr_right' ⟨fun h J _ o => (w033660.1 (h _ J.w335936 _ J.ha _ _ J.I J.w384715 J.nb o)).2, fun h M c a m U φ I l n z o =>
    (w033660 (J := ⟨M, c, a, m, U, φ, I, l, n⟩)).2 ⟨o.1, h ⟨M, c, a, m, U, φ, I, l, n⟩ z o⟩⟩

namespace w613442
variable (κ : w613442 e 𝔥) {A : Type} [CommRing A] {φ : A →+* A}
include κ
theorem v204373 : w371044 p e.W := w788783 𝔥.w644784 e.toLoc
theorem w384715 : Lift p e.w836620 := (𝔥.w644784.2 p e.toLoc).2.2.2.1
theorem v638756 : p ≠ 2 := by have := κ.h3; omega
theorem v014755 (J : w716763 e k) : (e.v157470 J.a J.φ).v364617 p e.H e.μ ⊤ := let ⟨_, h⟩ := κ.w213413; ((h _ _ J.ha).2 _ J.w384715).1
variable (P : w590302 p A) (l : Lift p φ)
include P l
theorem ex {R : Type} [CommRing R] {a : w151962 e.s.N e.s.m R} (o : a.v364617 p e.H e.μ ⊤) (x : R →+* A) :
    (∃ G, w664428 p e.H a φ x G) ∧ ∀ G, w664428 p e.H a φ x G → w102026 p e.H e.μ ⊤ G :=
  let ⟨_, h⟩ := κ.fb
  (h _ _ a o A φ x P l).imp (·.exists) fun h G b => (h G b).1
variable {v : J.U.S →+* A} {G G' ε : w427199 e.s.N A} (b : w664428 p e.H (e.v157470 J.a J.φ) φ (v.comp J.I.x) G) (u : IsUnit ε) (f : w925180 e.H e.μ ε)
  (t : w565168 p e.H e.μ k G') (o : w697109 φ G G' ε)
include b u f t o
theorem w067924 : w697109 φ G (J.I.c.G.map v) (J.I.e.map v) :=
  let ⟨_, h⟩ := κ.w435575
  w993498 κ.v204373.1 P κ.v638756 (κ.v014755 J) J.I b ((((h _ _ _ (κ.v014755 J) _ rfl _ J.U κ.v204373 κ.w384715).2 k J.I).2 A φ v G P l b).1 (w466390 u f (w320052 t) o))
theorem w510753 (q : (w584435 p A).IsPrime) : ∃ x : w427199 _ (ZMod (p ^ k)), w686899 p k (J.I.e.map v) (w622489 A x * ε) :=
  (w609940 κ.v204373.1 P l (w725154 e.tow681938) q t (w414433 v J.I.ok.2.2) (w318516 (w384863 J.I.fr.2.1 v) (v165967 f (w141970 u)))
    (w051461 (w832757 u o) (κ.w067924 P l b u f t o))).imp fun _ h =>
      w861308 (w630387 (nonsing_inv_mul_cancel_right _ _ (w141970 u)).symm) (w655783 ε h)
omit P l b u f t o

theorem trans (s : z ∈ J.U.w380327) (s' : z' ∈ J'.U.w380327) (hβ : v747052 D p β) (on : J.w662836 z y E) (w937026 : J'.w662836 z' (v159054 β y) E')
    (hc : E' * v083616 β = w364621 e c * E) (hh : w686899 p k (J'.I.e.map z' * c) (h * J.I.e.map z)) (hg : w686899 p k (h * g) g')
    (L : w449706 J.U (w649967 J.I E₀ g) z) : w449706 J'.U (w649967 J'.I E₀ g') z' := by
  obtain ⟨_, sp⟩ := κ.span
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨_, w292559⟩ := κ.w213413
  obtain ⟨_, cn⟩ := κ.w435575
  obtain ⟨M, w335936, -, b, hb, η, g₁, η', g₂, E₁, T, π, ρ, x, w, ws, o, o', hπ, w293545, w394990, t1, t2, w875381, w222899, rfl, rfl, w123209⟩ :=
    (sp _ J.w335936 _ J.ha _ J'.w335936 _ J'.ha).2 β _ _ _ _ y E E' z s z' s' hβ J.nb J'.nb on w937026 1 (Nat.coprime_one_left p)
  have nb : ∀ v : T.S →+* e.w.V, v.comp T.j = e.ι → ∃ y E, b.w662836 (v.comp x) y E := fun v j => b.ex _ _ _ _ w123209 fun r d => by
    obtain ⟨t, u⟩ := ((n M w335936 b hb).1 r d).2 T.S T.j x T.pad w293545
    exact (congrArg v u).symm.trans ((DFunLike.congr_fun j t).trans (congrArg e.ι ((DFunLike.congr_fun ws t).symm.trans (congrArg w u))))
  obtain ⟨-, ⟨u1, -⟩, f1, -, c1, -⟩ := (sp M w335936 b hb _ J.w335936 _ J.ha).1 η g₁ 1 ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x (w177424 w150567) o ⟨fun _ => rfl, nb⟩
  obtain ⟨-, ⟨w780697, -⟩, f2, -, c2, -⟩ := (sp M w335936 b hb _ J'.w335936 _ J'.ha).1 η' g₂ β ⟨T.S, T.j, x ∘ b.t, T.pad, t2⟩ x hβ o' ⟨fun _ => rfl, nb⟩
  obtain ⟨I, -, w674330, w399631, -⟩ := ((cn _ _ _ (κ.v014755 J) _ rfl _ J.U κ.v204373 κ.w384715).2 k J.I).1 T π hπ
  obtain ⟨G, fb, c0⟩ := I.fr.2.2.2
  have w384715 := I.ok.1.pad.2
  obtain ⟨⟨ψ, w968083⟩, ok⟩ := w292559 _ b hb
  obtain ⟨G₁, w152095⟩ := (κ.ex T.pad w384715 (ok ψ w968083).1 x).1
  obtain ⟨G₂, w808215⟩ := (κ.ex T.pad w384715 (κ.v014755 J') (ρ.comp J'.I.x)).1
  replace c1 : w697109 I.c.φ G₁ G (g₁.1.map x) := c1 _ _ (.id _) _ _ T.pad w384715 ⟨ψ, w968083, w152095⟩ ⟨_, J.w384715, by
    rw [w674330, ← w875381] at fb; exact fb⟩
  replace c2 : w697109 I.c.φ G₁ G₂ (g₂.1.map x) := c2 _ _ (.id _) _ _ T.pad w384715 ⟨ψ, w968083, w152095⟩ ⟨_, J'.w384715, by
    rw [← w222899] at w808215; exact w808215⟩
  replace w780697 : IsUnit (g₂.1.map x) := w780697
  obtain ⟨m, hm⟩ := κ.w510753 T.pad w384715 w808215 ((I.fr.1.1.1.mul u1).mul (isUnit_nonsing_inv_iff.2 w780697))
    (w318516 (w318516 I.fr.2.1 f1) (v165967 f2 (w141970 w780697))) I.ok.2.2 (w051461 (w832757 w780697 c2) (w051461 c1 c0)) w293545
  have w105579 := nonsing_inv_mul_cancel_right _ (g₁.1.map x) (w141970 w780697)
  rw [mul_assoc I.e, w399631] at hm
  generalize g₁.1.map x * (g₂.1.map x)⁻¹ = q at hm w105579
  have ev : ∀ v : T.S →+* e.W, w686899 p k (J'.I.e.map (v.comp ρ)) (w622489 _ m * (J.I.e.map (v.comp π) * q.map v)) := fun v => by
    have := w745825 v hm
    rwa [Matrix.map_mul, Matrix.map_mul, w384788] at this
  have pt : ∀ (v : T.S →+* e.W) y E, b.w662836 ((e.ι.comp v).comp x) y E → ∃ F F', J.w662836 (v.comp π) y F ∧ J'.w662836 (v.comp ρ) (v159054 β y) F' ∧
      w364621 e (q.map v) * (F' * v083616 β) = F := fun v y E a => by
    obtain ⟨F, a1, a2⟩ := w494168 κ.h3 (Dvd.intro M rfl) o a
    obtain ⟨F', a3, w560602⟩ := w494168 κ.h3 (Dvd.intro M rfl) o' a
    rw [RingHom.comp_assoc, w875381, w221738] at a1
    rw [RingHom.comp_assoc, w222899] at a3
    rw [w501138, Matrix.mul_one] at a2
    refine ⟨F, F', a1, a3, ?_⟩
    rw [a2, w560602, ← Matrix.mul_assoc]
    exact congrArg (· * E) ((w014189 _ ((g₂.1.map x).map v)).symm.trans (by rw [← Matrix.map_mul, w105579]; rfl))
  obtain ⟨F, F', a1, a2, a3⟩ := pt w _ _ w123209
  rw [w823089 κ.h3 (Dvd.intro _ rfl) a1 on, w823089 κ.h3 (Dvd.intro _ rfl) a2 w937026, hc, ← Matrix.mul_assoc, ← w014189] at a3
  have m1 : w686899 p k (w622489 _ m) h := by
    have := w655783 (J.I.e.map (w.comp π))⁻¹ (w861308 (w839970 (w655783 c (ev w))) hh)
    rwa [mul_assoc _ _ c, mul_assoc _ _ c, w663732 (w458016 on (a3.trans (by rw [w243675, Matrix.one_mul]))), mul_one,
      mul_nonsing_inv_cancel_right _ _ (J.v482476 _), mul_nonsing_inv_cancel_right _ _ (J.v482476 _)] at this
  refine push κ.v204373 𝔥.w410163 𝔥.w430807 (V := ⟨T.S, T.j, ρ ∘ J'.U.t, T.pad, t1⟩) ⟨w394990, fun _ => rfl⟩ w293545 ?_ (pull κ.v204373 𝔥.w410163 𝔥.w430807 hπ L)
  rintro (v : T.S →+* e.W) (s : v.comp T.j = _) ⟨-, β₀, E₂, ε, b₀, w442274, e₂, c₂⟩
  obtain ⟨y₂, E₃, w885844⟩ := nb (e.ι.comp v) (by rw [RingHom.comp_assoc, s, RingHom.comp_id])
  obtain ⟨F, F', a1, a2, a3⟩ := pt v _ _ w885844
  obtain ⟨γ, hγ, rfl, e₄⟩ := ((J.a.fr _ _ _ w442274).2.2 _ _).1 a1
  refine ⟨(congrArg v.comp w394990).trans s, β * (w430843 γ * β₀), F', ε * q.map v, w808056 hβ (w808056 (w177424 (w316940 hγ)) b₀), by
    rwa [w354353, w354353, w149260], ?_, w861308 (ev v) (w861308 (w655783 _ m1) (w861308 (w914631 h (w655783 _ c₂)) ?_))⟩
  · rw [← e₂, ← e₄, ← a3, ← w743427, w014189, w728465, w728465]
    simp only [Matrix.mul_assoc]
  rw [mul_assoc g, ← mul_assoc h]
  exact w655783 _ hg
end w613442

end w581521.w556393.w443636
