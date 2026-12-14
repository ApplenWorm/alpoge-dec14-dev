import P.M09883
import P.M86607
import P.M93128
import P.M79009
import P.M01517
import P.M07310
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.N
open Matrix w380013 w380013.w559729 IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L : ℕ} {a : w873598 e L} {A : Type} [CommRing A] {U : w110935 e}
theorem w422338 (w : w460388) : X.w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) X.w613442 := X.w422338 w581521.w568236.w742225 w581521.w568236.w558112 w581521.w568236.w035795 w581521.w568236.w081747 w
variable (ha : a ∈ e.𝒜 L)
include ha
omit ha
theorem w612227 (w644784 : w460388) (el : w760503) (w910061 : w748115) (eps : w015664) (e1 : w842124) (e2 : w914625) (w694113 : w258687) (inc : w204675) (w435575 : w500482) (w544316 : w335568) : w976151 := w581521.w380013.w786381.up (
  ((w422338 w644784).v873474 ((X.w919610 inc).v873474 ((X.w919610 w435575).v873474 (X.w919610 w544316)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, w435575⟩, _, w544316⟩ M w335936 a ha => by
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
    exact w544316 _ _ _ ok _ rfl _ U w κ.w271016 I k (w857745 ha κ e1 inc l I))
end w581521.w556393.N
