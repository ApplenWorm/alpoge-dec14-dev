import P.M73265
import P.M11612
import P.M76765

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.N
open Matrix w380013 w380013.w559729 IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L : ℕ} {a : w873598 e L} {A : Type} [CommRing A] {U : w110935 e}

def w881715 (a : w873598 e L) : Subring a.R where
  carrier := {c | ∀ i, a.d i c = 0}
  mul_mem' h k i := by simp [h i, k i]
  one_mem' i := by simp
  add_mem' h k i := by simp [h i, k i]
  zero_mem' i := map_zero _
  neg_mem' h i := by simp [h i]
theorem v762676 {z} (h : z ∈ U.w380327) : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp h
theorem v457408 (w : w460388) : X.w820043 X.w613442 := X.v457408 w581521.w568236.v685860 w581521.w568236.v284890 w581521.w568236.w656176 w581521.w568236.v795964 w
variable (ha : a ∈ e.𝒜 L)
include ha
theorem w102136 (h : IsHausdorff (w584435 p A) A) (x : a.R →+* A) (δ : w927134 A) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  let ⟨_, l⟩ := w990750.w305302 e ha; (w581521.w568236.w254398 (w990750.w219399 e ha l)).v113546 pm δ f
theorem v130047 (x : a.R →+* U.S) {c} (h : ∀ i, a.d i c = 0) (δ : w927134 U.S) : δ (x c) = 0 :=
  (w102136 ha U.pad.2.toIsHausdorff x δ c).trans (by simp [h])
theorem w355349 {n ε z} (h : w686899 U (n := n) ε z) (x : a.R →+* U.S) {i} {y y' : U.S →+* e.w.V} (u : y (ε i) = 1) (u' : y' (ε i) = 1)
    (j : y'.comp U.j = y.comp U.j) {s E} (o : a.w662836 (y.comp x) s E) : ∃ s E, a.w662836 (y'.comp x) s E :=
  a.ex _ _ s E o fun _ k => (h.at u' (v130047 ha x k)).trans (j ▸ (h.at u (v130047 ha x k)).symm)
theorem w857745 (κ : X.w613442 e) (e1 : w842124) (inc : ∀ (A : Type) [CommRing A] [IsDomain A] (g : w427199 _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
    Lie.v298013 e.H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ w476069.G e.H ⊤ (⊤ : Subring F) → w060560 e.H g) {φ k} (l : w933418.Lift a φ)
    (I : w958087 a U φ k) (u) (w012213 : I.c.G = w237790 p e.H e.μ U.S * u) : w060560 e.H u := by
  obtain ⟨u', a', -, e'⟩ := I.ok.2.2
  obtain rfl := w771491 U.pad.1 (w012213.symm.trans e')
  obtain ⟨w674330, -, -, _, ⟨Y, t, rfl⟩, cm⟩ := I.fr
  obtain ⟨w680947, w223984⟩ := κ.w609755 ha (κ.v592540 U.pad) t.1 (X.w102200 t)
  refine ⟨a'.1, fun F _ f => ?_⟩
  obtain ⟨𝔪, m1, w066881⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨z, s, rfl⟩ := (e1 p _ _ U (w788783 κ.w644784 _)).2.2.1 𝔪 m1
  have w707046 : ∀ {A : Type} [CommRing A], w590302 p A → (p : A) ∈ (⊥ : Ideal A).jacobson := fun h => (h.2.le_jacobson_bot _) pm
  have iY := inc _ _ (w707046 κ.w518100) (w179757 w680947 z).1 _ (residue _) (by
    rw [show (Y.map z).map (residue _) = (1 : w427199 _ _).map ((residue _).comp z) from Matrix.ext fun i j =>
      Ideal.Quotient.eq.2 (map_sub z _ _ ▸ κ.w894606.ge (w487574 z pm (w223984 i j))), Matrix.map_one _ (map_zero _) (map_one _)]
    exact one_mem _)
  let τ := e.w.V.subtype.comp e.ι
  have w542239 := inc _ _ (w707046 κ.w518100) (w179757 a' z).1 ℂ τ (by
    obtain ⟨g, hg, eg⟩ := e.w369873.inr L a ha φ ((e.ι.comp z).comp I.x) l
    obtain ⟨-, -, g', hg', w022793⟩ := κ.rel ℂ ⊤ τ (fun _ => trivial) _ (w674330.2 ℂ (τ.comp z))
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 K.v387606.ne_zero
    have v := congrArg (·.map (τ.comp z)) cm
    simp only [w012213, Matrix.map_mul, w449680] at v
    have t : e.H.w857491 e.μ (Units.mk0 _ p0) * w237790 p e.H e.μ ℂ = (p : ℂ) • 1 := by
      rw [w692049.w555103.w857491, w237790, diagonal_mul_diagonal, smul_one_eq_diagonal]
      refine congrArg _ (funext fun i => ?_)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (w725154 e.tow681938 i)).2),
        ← zpow_add₀ p0, add_sub_cancel, zpow_one]
    have hT : e.H.w857491 e.μ (Units.mk0 _ p0) ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ) :=
      Submonoid.mem_sup_left (S := w476069.T e.H ⊤) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)
    convert mul_mem hT
      (mul_mem (mul_mem (w674330.2 ℂ ((τ.comp z).comp I.c.φ)) (mul_mem (iY.2 ℂ τ) hg)) hg') using 1
    refine smul_right_injective _ p0 ?_
    simp only []
    rw [← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm, ← eg]
    refine Eq.trans ?_ (congrArg (fun s => _ * (s * g')) v)
    rw [mul_assoc, w022793, mul_one, ← mul_assoc, t, smul_one_mul]
    rfl)
  have := RingHom.ker_isPrime f
  exact (inc (U.S ⧸ RingHom.ker f) _ (Ideal.mem_jacobson_bot.2 fun r => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simpa using (Ideal.mem_jacobson_bot.1 (w707046 U.pad) r).map (mk (RingHom.ker f))) (w179757 a' (mk (RingHom.ker f))).1 _
    (Ideal.Quotient.lift _ ((residue _).comp z) fun _ v => (residue_eq_zero_iff _).2 (κ.w894606.ge (w066881 v))) (w542239.2 _ (residue _))).2 F f.kerLift
omit ha

theorem o097893 (w644784 : w460388) (el : w760503) (w910061 : w748115) (eps : w015664) (e1 : w842124) (e2 : w914625) (w694113 : w258687) (inc : w976962) (w435575 : w943314) (w544316 : w505211) : w375998 :=
  ((v457408 w644784).v873474 ((X.w358629 inc).v873474 ((X.w358629 w435575).v873474 (X.w358629 w544316)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, w435575⟩, _, w544316⟩ M w335936 a ha => by
  classical
  have w := w788783 w644784 e.toLoc
  obtain ⟨-, -, w119351, -, w723868, -, w592866, -⟩ := w644784.2 p e.toLoc
  obtain ⟨B, y, w595534, b⟩ := v381367 (W := e.W) w910061 w.1 ⟨a.w589363, a.w619158⟩ a.w368920
  obtain ⟨n, ε, z, h⟩ := w220534 w e1 e2 w694113 B
  have w456038 : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (w584435 p A) A → w915899 A → ∀ c ∈ w881715 a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (v918387 h.1 q v).elim fun i t => ⟨_, (h.at t (v130047 ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => w456038 _ _ x w119351.2 w948241 c k, fun A _ j x P q => w456038 A j x P.2 (w217656 P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.w662836 ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (w595534 i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨w545084, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact w355349 ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((w948241.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.w403562 v).trans j).trans (v762676 (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, w606797⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι w545084 w119351.2
      obtain ⟨i₀, t⟩ := v918387 h.1 w948241 v₀
      have t : ∀ c ∈ w881715 a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (v130047 ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ w881715 a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.w609940 w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.w369873.phi _ a ha).1) κ.w271016 w723868.1 h (w881715 a) (fun _ => v130047 ha y)
            (fun c k i => a.w589363.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := w671525 _ (q.trans (t c m))
        refine ((w113031 w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (v130047 ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.w403562 r).symm⟩, fun r' ⟨q, q'⟩ => u _ (w606797 _ ⟨q, (h1.w403562 _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := w220534 w e1 e2 w694113 U
    obtain ⟨i, t⟩ := v918387 h.1 (w217656 c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (v762676 (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (v130047 ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : w954675 B U π := ⟨j, fun i => (congrArg π (w595534 i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) w119351.2 (u.map e.ι)
    obtain ⟨r, w036286, k⟩ := up w119351.2 el eps w e1 w694113 (fun c m => (X.w861245 _ w119351.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (w592866 c).imp fun _ => (X.w382937 _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using w669836 ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, w937026, u'⟩ := e.w369873.w561042 M w335936 a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (w324479 w119351.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp w036286) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.w403562 _).trans (v762676 s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ w119351.2
    obtain ⟨z', rfl⟩ := k ζ j' (w324479 w119351.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.w403562 _).symm.trans j', w937026, h2.map z'⟩
  · have ok := w990750.w219399 e ha l
    obtain ⟨I, rfl⟩ := (w435575 _ _ _ ok _ rfl _ U w κ.w271016).1 x nb.1 hu
    exact w544316 _ _ _ ok _ rfl _ U w κ.w271016 I k (w857745 ha κ e1 inc l I)

end w581521.w556393.N
