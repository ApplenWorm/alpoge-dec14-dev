import P.M53493

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w443636
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846 IsLocalRing
open Ideal (mem_span_singleton)
open Lie (v298013)
open w933418 (w940399 v159054 v083616)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {k : ℕ} {J J' : w716763 e k} {z : J.U.S →+* e.W}
  {z' : J'.U.S →+* e.W} {α β : w427199 D.n ℚ} {E E₀ : w387038 e} {g g' s ε : w397618 e} {𝔥 : w947202}
def v033979 (J : w716763 e k) (z : J.U.S →+* e.W) (ε : w397618 e) : Prop := v298013 e.H.L ε ∧ w925180 e.H e.μ ε ∧ ∃ G,
  w664428 p e.H (e.v157470 J.a J.φ) e.w836620 (z.comp J.I.x) G ∧ w697109 e.w836620 G (w237790 p e.H e.μ e.W) ε ∧ w697109 e.w836620 G (J.I.c.G.map z) (J.I.e.map z)
theorem w385556 {T} (h : w933418.w788159 D e.r 3 T α) : v747052 D p α := let ⟨j, h⟩ := h.1
  ⟨_, (((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.w672876.2.2.1)).symm).pow_left j, h⟩

namespace w613442
variable (κ : w613442 e 𝔥)
include κ
theorem w560527 (J : w716763 e k) : ∃ (V : w110935 e) (I : w958087 J.a V J.φ k), ∃ π, w763072 I π J.I.x ∧ w219439 J.a V I.x := by
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨G, b, c⟩ := J.I.fr.2.2.2
  obtain ⟨V, I, π, t⟩ := ((n _ J.w335936 _ J.ha).2.2 _ _ J.nb).2.2 J.φ k J.w384715 (w262128 κ.v204373.1 J.U.pad κ.v638756 (κ.v014755 J) b
    (w685102 (w725154 e.tow681938) J.U.pad.1 ((κ.ex J.U.pad J.I.ok.1.pad.2 (κ.v014755 J) _).2 G b)
      (w466390 J.I.fr.1.1.1 J.I.fr.2.1 (w320052 J.I.ok.2.2) c)))
  exact ⟨V, I, π, t, fun i => (I.w541791 i).1, fun v j => by
    rw [t.hm.2.1]; exact J.nb.2 (v.comp π) ((t.hm.1.w403562 v).trans j)⟩
variable (r : w816339 e E₀)
include r
theorem w022064 (b : v747052 D p β) (on : J.w662836 z (v159054 β D.y₀) E) : ∃ ε, w364621 e ε * E * v083616 β = E₀ ∧ v033979 J z ε := by
  obtain ⟨x, ε, e1, e2, w694113, w033666, w574061⟩ := r.2 _ J.w335936 _ J.ha β _ E b on
  obtain rfl : z.comp J.I.x = x := RingHom.ext fun f => w671525 e.toLoc (DFunLike.congr_fun e1 f)
  obtain ⟨G, f⟩ := (κ.ex κ.v204373.2.1 κ.w384715 (κ.v014755 J) (z.comp J.I.x)).1
  have c := w574061 G ⟨_, J.w384715, f⟩
  exact ⟨ε, w033666, e2, w694113, G, f, c, κ.w067924 κ.v204373.2.1 κ.w384715 f e2.1 w694113 w621459 c⟩
theorem v224196 (b : v747052 D p β) (on : J.w662836 z (v159054 β D.y₀) E) (u : w364621 e ε * E * v083616 β = E₀) : v033979 J z ε := by
  obtain ⟨ε', v, t⟩ := κ.w022064 r b on
  obtain ⟨d, -, b⟩ := b
  have := congrArg (fun x : w387038 e => x * v083616 β⁻¹) (v.trans u.symm)
  simp only [Matrix.mul_assoc, w233892 b, Matrix.mul_one] at this
  exact w663732 (w458016 on this) ▸ t
theorem w707494 (o : z ∈ w649967 J.I E₀ g) (o' : z' ∈ w649967 J'.I E₀ g') : w449706 J.U (w649967 J.I E₀ (g * s)) z → w449706 J'.U (w649967 J'.I E₀ (g' * s)) z' := by
  obtain ⟨s1, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨s2, β', E', ε', b', w937026, u', c'⟩ := o'
  have i := w141970 (κ.v224196 r b on u).1.1
  have i' := w141970 (κ.v224196 r b' w937026 u').1.1
  obtain ⟨d, -, hb⟩ := id b
  refine κ.trans (c := ε'⁻¹ * ε) (h := g' * ε * (J.I.e.map z)⁻¹) (E' := E') s1 s2 (w808056 b' (w116634 b)) on (by
    rwa [← w354353, mul_assoc, w840396 hb, mul_one]) ?_ (w861308 (w655783 _ c') (w630387 ?_))
    (w861308 (w630387 ?_) (w861308 (w914631 (g' * ε * (J.I.e.map z)⁻¹) (w655783 (ε⁻¹ * s) (w839970 c))) (w630387 ?_)))
  · rw [← Matrix.one_mul E', ← w243675, ← nonsing_inv_mul _ i', w014189, w014189, w728465, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * E'), u', ← u]
    simp only [Matrix.mul_assoc, w233892 hb, Matrix.mul_one]
  · rw [mul_assoc g', mul_nonsing_inv_cancel_left _ _ i', nonsing_inv_mul_cancel_right _ _ (J.v482476 z)]
  · rw [mul_assoc g, mul_nonsing_inv_cancel_left _ _ i]
  rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (J.v482476 z), mul_assoc, mul_nonsing_inv_cancel_left _ _ i]
theorem w059429 (J : w716763 e k) : J.U.w962158 {z | ∃ α E, w933418.w788159 D e.r 3 ⊤ α ∧ J.w662836 z (v159054 α D.y₀) E} := fun f v =>
  (𝔥.w410163 p _ _ J.U κ.v204373).2.2.2.1 f fun z s _ => by_contra fun a => by
    obtain ⟨_, n⟩ := κ.nb
    obtain ⟨-, -, P, -, -, -, sj, -⟩ := 𝔥.w644784.2 p e.toLoc
    obtain ⟨y, E, on⟩ := J.nb.2 (e.ι.comp z) (congrArg e.ι.comp s)
    obtain ⟨α, E', w, al, j, w937026, u⟩ := ((n _ J.w335936 _ J.ha).2.2 _ _ J.nb).2.1 ⊤ (.inl rfl) z s y ⟨w073508 (w238020 on), L.w889875⟩ E f on
      (w113031 κ.v204373.2.1 κ.v204373.2.2.1 a)
    obtain ⟨x, -, h, -⟩ := r.2 _ J.w335936 _ J.ha α _ E' (w385556 al) w937026
    obtain ⟨z₁, s₁, rfl⟩ := w277735 𝔥.el 𝔥.eps P κ.v204373 𝔥.w410163 (fun x => (sj x).imp fun a h u => by
      obtain ⟨t, q⟩ := IsUnit.exists_right_inv u
      refine (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.w285451 _).1 t.2)).ne ?_
      rw [← map_mul, ← map_one e.v.ν]
      exact congrArg (fun t : e.w.V => e.v.ν t.1) q) j fun i => (congrArg w (J.nb.1 i)).symm.trans (DFunLike.congr_fun h _)
    exact pm P (mem_span_singleton.2 (w669836 e.ι (v z₁ s₁ ⟨α, E', al, w937026⟩))) u
theorem self (o : z ∈ w649967 J.I E₀ g) : w449706 J.U (w649967 J.I E₀ g) z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ κ.v204373.1.ne_zero⟩
  obtain ⟨x, L⟩ := fin κ.v204373 𝔥.w410163 (𝒪 := fun x : w427199 _ (ZMod (p ^ k)) => w649967 J.I E₀ (w622489 _ x)) ((κ.w059429 r J).mono fun z s ⟨α, E, al, on⟩ =>
    let ⟨ε, u, a, f, _, b, c, _⟩ := κ.w022064 r (w385556 al) on
    (κ.w510753 κ.v204373.2.1 κ.w384715 b a.1 f w621459 c κ.v204373.2.2.1.isPrime).imp fun _ h => ⟨s, α, E, ε, w385556 al, on, u, h⟩) z
  obtain ⟨y, -, o', L'⟩ := (L.v510590 κ.v204373).v551651 L
  simpa only [mul_one] using κ.w707494 r (s := 1) o' o (by rwa [mul_one])
theorem v341924 (c : w056596 J.U (w649967 J.I E₀ g) z) : w449706 J.U (w649967 J.I E₀ g) z := c.v341924 κ.v204373 𝔥.w410163 fun _ _ => κ.self r
theorem w731930 (m : g ∈ w619142 e.H e.μ e.w836620) (o : z ∈ w649967 J.I E₀ g') : ∃ (J₁ : w716763 e k) (y : _), y ∈ w649967 J₁.I E₀ (g * g') := by
  obtain ⟨s, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨-, -, G, f, -, d⟩ := κ.v224196 r b on u
  obtain ⟨V, I, π, t, n⟩ := κ.w560527 J
  have a := w236193 κ.w113447 m
  obtain ⟨y, ⟨rfl, h⟩, -⟩ := t.un _ _ z G _ _ κ.v204373.2.1 κ.w384715 f (w051850 (w248300 κ.w113447 m) (w305617 J.I.fr.1 z)) (w318516 (w283867 a) (w384863 J.I.fr.2.1 z))
    (w411535 a (w414433 z J.I.ok.2.2)) (w051461 d (by rw [w697109, m.2, nonsing_inv_mul_cancel_right _ _ (w433939 a)]))
  exact ⟨⟨_, J.w335936, _, J.ha, V, _, I, J.w384715, n⟩, y, (t.hm.1.w403562 y).symm.trans s, β, E, ε, b, by rw [t.hm.2.1]; exact on, u,
    w861308 h (w861308 (w914631 g c) (w630387 (mul_assoc _ _ _).symm))⟩
theorem v233583 (m : g ∈ w619142 e.H e.μ e.w836620) (m' : g' ∈ w357067 e k E₀) (o : z ∈ w649967 J.I E₀ (g * g')) : w056596 J.U (w649967 J.I E₀ g) z := by
  obtain ⟨J₁, y, q⟩ := κ.w731930 r (w766002 κ.w113447 m) o
  have i := w433939 (w236193 κ.w113447 m'.1)
  rw [nonsing_inv_mul_cancel_left _ _ (w433939 (w236193 κ.w113447 m))] at q
  have := κ.w707494 r (s := g'⁻¹) q o (by rw [mul_nonsing_inv _ i]; exact κ.v341924 r ((w408059.1 m').2 J₁ y q))
  rw [mul_nonsing_inv_cancel_right _ _ i] at this
  exact this.v510590 κ.v204373
end w613442

theorem w444312 (w644784 : w460388) (w410163 : w842124) (w430807 : w703814) (el : w760503) (eps : w015664) (w213413 : w183076) (w435575 : w943314) (nb : w375998) (span : w350496) (w164094 : w593892) : w774716 :=
  w722487 w164094 <| w722487 (v457408 ⟨w644784, w410163, w430807, el, eps, w213413, w435575, nb, span⟩) <| w220504 fun D _ p _ e _ _ _ κ _ w164094 k E₀ r => by
  refine ⟨fun g m g' m' => w408059.2 ⟨w110250 m.1 m'.1, fun J z o f v => κ.v233583 r m.1 m' o f fun y _ u => (w408059.1 m).2 J y u f v⟩,
    fun g m h => w408059.2 ⟨m, fun J z ⟨s, β, E, ε, b, on, u, c⟩ f v => v z s ⟨s, ?_⟩⟩, fun M w335936 a ha U φ I w384715 n z o θ y E c g m b t on u h => ?_⟩
  · obtain h | h := h
    · exact ⟨β, E, ε, b, on, u, w861308 c (w655783 ε h)⟩
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨θ, t', ht', b', q, w, h⟩ := (w164094 F f).1 k g ⟨h, m.2⟩
    obtain ⟨d, -, hb⟩ := id b'
    refine ⟨β * θ⁻¹, E, t' * ε, w808056 b (w116634 b'), by rwa [← q, ← w354353, mul_assoc, w840396 hb, mul_one], ?_,
      w861308 c (w861308 (w655783 ε (w839970 h)) (w630387 (one_mul _).symm))⟩
    obtain ⟨t, rfl⟩ := w300525 ht
    obtain ⟨t', rfl⟩ := w300525 ht'.1
    have cm : w364621 e (diagonal t') * diagonal t = diagonal t * w364621 e (diagonal t') := by
      rw [show w364621 e (diagonal t') = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
      exact commute_diagonal _ _
    rw [w014189, w728465, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ E, Matrix.mul_assoc _ _ (v083616 β), u, ← Matrix.mul_assoc, cm,
      Matrix.mul_assoc _ _ (w364621 e F), ← w014189, ← w]
    simp only [Matrix.mul_assoc, w233892 hb, Matrix.mul_one]
  let J : w716763 e k := ⟨M, w335936, a, ha, U, φ, I, w384715, n⟩
  obtain ⟨s, o⟩ := (w033660 (J := J)).1 o
  have i := w433939 (w236193 κ.w113447 m)
  obtain ⟨x, -, q, L⟩ := o.v551651 (κ.trans (J := J) (J' := J) (h := g⁻¹) (g' := 1 * g⁻¹) s s b on (t.symm ▸ on) u
    (w861308 (w630387 (by rw [mul_assoc g, nonsing_inv_mul_cancel_left _ _ i])) (w914631 g⁻¹ h)) (w630387 (by rw [mul_one, one_mul])) (κ.v341924 r o))
  exact w408059.2 ⟨m, fun J' z' o' => mul_nonsing_inv _ i ▸ (κ.w707494 r q o' L).v510590 κ.v204373⟩

end w581521.w556393.w443636
