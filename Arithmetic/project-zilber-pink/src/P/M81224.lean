import P.M71532
import P.M86607
import P.M93128
import P.M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w101995
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open w933418 (w940399 v159054 v083616 w846758 w253276 w263970)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L N k : ℕ} {a a' : w873598 e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (w427199 D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : w427199 e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : w427199 e.s.N S)
variable {ι ι' c x x' Γ}
open MvPowerSeries in
theorem w249752 (w644784 : w460388) : w766973 := fun D 𝒞 g _ => (w056184 g.hH.1).v817128 fun c h => ⟨h.1, by
  rintro p _ e rfl l M w335936 a m a' m' N κ
  have := (e.w369873.phi _ a m).1
  have := a.w619158
  have := v202846 a.w589363
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, w929197 (3 * M) (w342685 p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.w369873.tg M w335936 a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := v185148 ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.w589363.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := w632515 (k := k) t
  obtain ⟨z, -, w617143, w020316, rfl⟩ := (T.w715738 _ _ c').2 ⟨α, (v500975 (w708056 w335936) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : v692636 (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp w617143.symm, congrArg e.w.V.subtype.comp w020316.symm, c2.symm, (Nat.cast_ne_zero.2 v387606.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact w841299 o' t1 t⟩
  have v := @w684590 e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, v692636 (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := v791119 T ((h.2 p _ v387606 l (w990750.w569586 e.tow681938)).2 _ _ a.w619158 (Ideal.mem_span_singleton_self _)) m m'
      (w442963.v758983 (w644784.2 p e.toLoc).2.1) f fl (v219475 (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((w920964 s _ (v219475 (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩
end w581521.w556393.w101995
