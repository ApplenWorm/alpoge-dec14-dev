import P.M29731
import P.M03439
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w141886
open w380013
open Ideal.Quotient (mk mk_surjective)

variable {p : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
theorem w384715 (el : w760503) (hp : p.Prime) (h : w590302 p S) {η : R →+* S} (e : w377851 p η) : w925012 p η :=
  w038074 fun B _ c => el p R S B η hp h e _ c (Ideal.mem_span_singleton_self _)

theorem w896011 {η : R →+* S} {q : S →+* K} (s : Function.Surjective q) (k : RingHom.ker q = w584435 p S) {f : R ⧸ w584435 p R →+* K} (e : f.Etale)
    (c : q.comp η = f.comp (mk _)) : w377851 p η :=
  w322365 mk_surjective mk_surjective rfl s mk_surjective (k.trans Ideal.mk_ker.symm) ⟨f, e, c.symm⟩

theorem up (el : w760503) (ex : w870515) (hp : p.Prime) (h : w590302 p R) {φ : R →+* R} (l : Lift p φ) {f : R ⧸ w584435 p R →+* K} (e : f.Etale) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : R →+* T) (q : T →+* K), w733712 p φ ψ i ∧ Function.Surjective q ∧
      RingHom.ker q = w584435 p T ∧ q.comp i = f.comp (mk _) := by
  obtain ⟨T, _, i, q, pa, s, k, c⟩ := ex p R K f h.1 e
  obtain ⟨ψ, a, b⟩ := v034202 hp (w384715 el hp pa (w896011 s k e c)) s k pa.2 l
  exact ⟨T, _, ψ, i, q, ⟨pa, k ▸ RingHom.ker_isMaximal_of_surjective q s, a, b, w896011 s k e c⟩, s, k, c⟩

theorem w420516 (el : w760503) (ex : w870515) : w494866 := by
  refine ⟨fun p R S O _ _ _ η hp pa w368920 φ x Q o hq h => ?_, fun p O S _ _ φ ψ i u hp o a h => ?_⟩
  · have := o.2.1
    let := Ideal.Quotient.field (w584435 p O)
    obtain ⟨f, e, c⟩ := id w368920
    have w349351 : RingHom.ker ((mk (w584435 p O)).comp x) = (w584435 p O).comap x := by rw [← RingHom.comap_ker, Ideal.mk_ker]
    obtain ⟨K, _, i₀, y₀, e₀, c₀, rfl⟩ := w250429 e c ((mk (w584435 p O)).comp x) Q (h.trans w349351.symm) (fun _ u => w349351.ge (v653279 x u))
      ((Ideal.span_singleton_le_iff_mem _).2 (by
        rw [← map_natCast η]; exact h.ge (v653279 x (Ideal.mem_span_singleton_self _))))
    obtain ⟨T, _, ψ, i, q, u, s, k, d⟩ := up el ex hp o.1 o.2.2.1 e₀
    obtain ⟨y, ⟨rfl, y2⟩, -⟩ := w384715 el hp pa w368920 q s k u.1.2 (i.comp x) y₀ (by rw [c₀, ← RingHom.comp_assoc, ← d]; rfl)
    exact ⟨T, _, ψ, i, y, u, y2, by rw [← k, RingHom.comap_ker]⟩
  have := o.2.1
  have := a.2.1
  let := Ideal.Quotient.field (w584435 p O)
  let := Ideal.Quotient.field (w584435 p S)
  refine v467982 i o.1.2.toIsPrecomplete (by rw [map_natCast]; exact a.1.2.toIsHausdorff) {u | ∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T),
    w733712 p ψ χ γ → w733712 p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u} (fun ⟨u, h⟩ => ?_) ⟨u, h⟩
  obtain ⟨f, e, c⟩ := a.2.2.2.2
  have l := w384715 el hp a.1 a.2.2.2.2
  obtain ⟨b, hb⟩ : mk _ u ∈ f.range := by
    by_contra n
    obtain ⟨K, _, i₀, y₀, e₁, e₂, c₀, ne⟩ := v224196 e n
    obtain ⟨T, _, χ, γ, q, v, s, k, d⟩ := up el ex hp a.1 a.2.2.1 e₁
    obtain ⟨γ', ⟨g1, g2⟩, -⟩ := l q s k v.1.2 (γ.comp i) (y₀.comp (mk _)) (by
      rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, c₀, RingHom.comp_assoc, c, ← RingHom.comp_assoc, ← d]; rfl)
    have w : (χ.comp γ').comp i = (γ'.comp ψ).comp i := by
      rw [RingHom.comp_assoc, g2, ← RingHom.comp_assoc, v.2.2.2.1, RingHom.comp_assoc, RingHom.comp_assoc, a.2.2.2.1,
        ← RingHom.comp_assoc, ← RingHom.comp_assoc, g2]
    exact ne ((RingHom.congr_fun d u).symm.trans ((congrArg q (h T χ γ γ' v
      ⟨v.1, v.2.1, v.2.2.1, w067924 l v.1.2 a.2.2.1 v.2.2.1 w, w896011 s k e₂ g1⟩ g2.symm)).trans (RingHom.congr_fun g1 u)))
  obtain ⟨b, rfl⟩ := mk_surjective b
  obtain ⟨v, w573381⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (hb.symm.trans (RingHom.congr_fun c b)))
  refine ⟨b, ⟨v, fun T _ χ γ γ' g g' t => g.1.1.left ?_⟩, by rw [map_natCast]; exact eq_add_of_sub_eq' w573381⟩
  have t1 := congrArg γ w573381
  have t2 := congrArg γ' w573381
  have w823203 : γ (i b) = γ' (i b) := RingHom.congr_fun t b
  simp only [map_sub, map_mul, map_natCast] at t1 t2
  change (p : T) * _ = p * _
  rw [← t1, ← t2, w823203, h T χ γ γ' g g' t]

end w581521.w556393.w141886
