import P.M09421
import P.M32016
import P.M95260
import P.M79231
import P.M94629
import P.M33288

namespace w595962

open w807688 w242173.K CategoryTheory AlgebraicGeometry Matrix

variable {K : w870640} [NumberField K] {A : w589644 K} {e : w340002 →+* ℂ} {g k : ℕ} {ι : Type} {F : w683817 A e g}
  {X : v748001 g k (w300491 A (e.comp (algebraMap K w340002))) (w807688.v050344 (e '' K))}

private theorem w683817.v372544.w877427 (cover : F.v372544 X) {σ : w807688.v050344 (e '' K)} {s : v419327 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : w207321 A, n • P = 0 → s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, w300491.map A e rfl P = y :=
    v790910.w996960 (A := w357067.w664428.w321856 A) (v790910.w491231 w123946.v490912) rfl n₀ hy
  refine w300491.ext ?_
  conv_rhs => rw [← h P (v790910.w350878 (w357067.w664428.w321856 A) e rfl
    ((map_nsmul (w300491.map A e rfl) n P).trans (hy.trans (map_zero (w300491.map A e rfl)).symm)))]
  rw [cover.2]
  change w756521 (σ.1 : ℂ →+* ℂ) ≫ w756521 e ≫ P.v207258 = w756521 e ≫ w756521 (s.1 : w340002 →+* w340002) ≫ P.v207258
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (w756521 · ≫ P.v207258) (RingHom.ext hs)

private theorem w683817.v372544.w701717 [Fintype ι] (cover : F.v372544 X) {ψ : ι → V (Fin g) → ℂ}
    (s : X.w528823 ψ) : ∃ (B : w589644 K) (c : w874488 B.X ι) (u : V (Fin g) →+ w300491 B (e.comp (algebraMap K w340002))),
      w926949 A B ∧ Function.Surjective u ∧ ∀ a, c.w375031 (u a).v207258 (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.w039242
  have w363672 (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ := w985020 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.w192247
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).w293580 n₀ (fun y => cover.w877427 (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) w363672
  obtain ⟨B, c, u, hu⟩ := tor.w493826 K fun σ hσ =>
    h.w998937 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((w700985 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.w499241.w867373
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (w443008 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.w255389, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom, w842965.w563291 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := w239205.T.w141057 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.w670872 (g := γ) hσ (hQ'.trans ha') _).2 (h.v251235 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (w300491.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change w756521 (σ : ℂ →+* ℂ) ≫ w756521 e ≫ Q.v207258 = w756521 e ≫ w756521 (γ.1 : w340002 →+* w340002) ≫ Q.v207258
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (w756521 · ≫ Q.v207258) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).smul.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem w596424 : w254040 := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := w121812 A e
  obtain ⟨Y, law⟩ := X.w361651
  have fix {σ : w807688.v050344 (e '' K)} {s : v419327 K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : w207321 A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) : Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.w751708 σ a a).2 (cover.w877427 hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← w882731, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ => (v790910.w209888.w962414 (v790910.w209888.w115726 w123946.v490912 (w357067.w664428.w321856 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := w239205.T.w488465 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : v419327 K := ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1
        ((v790910.v200799.w093269 ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form w223354 fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, w069986, co⟩ := w683817.v372544.w701717 (F := F) (X := X.v563462 t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [w371225, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.w175774 t₀ form w223354 fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, w069986.comp fun a => ⟨_, w067903 t₀ a⟩, fun a => ?_⟩
  change c.w375031 (u (t • a)).v207258 _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), w067903 s₀] using co (t • a)

end w595962
