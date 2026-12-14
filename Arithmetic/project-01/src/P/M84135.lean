import P.M52151
import P.M83381
import P.M01198

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497 CategoryTheory AlgebraicGeometry
open scoped Polynomial AlgebraicGeometry

namespace w384642

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {m g k : ℕ} {c : w874488 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))} {Z : w890608 c u k}

theorem w877427 {X : w544855 g k (w807688.v050344 (e '' K))} (hX : Z.w408901 X) {σ : w807688.v050344 (e '' K)}
    {s : v419327 K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : w207321 A, n • P = 0 → s • P = P)
    (y : w811617 (Fin g) ⧸ X.lattice) (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  have tor : n • Z.cover (v382633 b) = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← w882731, ← (hX.periods _)]
    exact w544855.w030019.2 ⟨_, (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy), rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, w300491.map A e rfl P = Z.cover (v382633 b) :=
    v790910.w996960 (A := w357067.w664428.w321856 A) (v790910.w491231 w123946.v490912) rfl n₀ tor
  have fixed : s • P = P := h P (v790910.w350878 (w357067.w664428.w321856 A) e rfl
    ((map_nsmul (w300491.map A e rfl) n P).trans ((congrArg (n • ·) hP).trans (tor.trans (map_zero (w300491.map A e rfl)).symm))))
  refine (hX.action σ b b).2 ?_
  change (Z.cover (v382633 b)).v207258 = w756521 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover (v382633 b)).v207258
  rw [← hP]
  conv_lhs => rw [← fixed]
  change w756521 e ≫ w756521 (s.1 : w340002 →+* w340002) ≫ P.v207258 = w756521 (σ.1 : ℂ →+* ℂ) ≫ w756521 e ≫ P.v207258
  symm
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (w756521 · ≫ P.v207258) (RingHom.ext hs)

end w384642

theorem w398147 : w384642 := by
  intro K _ A e m c U t u hu k Z X hX
  refine ⟨fun n n₀ => (v790910.w209888.w962414 (v790910.w209888.w115726 w123946.v490912 (w357067.w664428.w321856 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E γ σ good frob hs n y hn hy => ?_⟩
  · obtain ⟨s, hs⟩ := w239205.T.w488465 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact w384642.w877427 hX hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · have n₀ : n ≠ 0 := by
      rintro rfl
      exact hn (dvd_zero _)
    exact w384642.w877427 hX hs n₀ (fun P hP => good γ ⟨E, frob⟩ n P (fun d => hn ((w093269 E n).1 d)) hP) y hy

end w595962.v274497
