import P.M51688
import P.M79515
import P.M85867
import P.M28293
import P.M99828

namespace w595962

open w242173.K w217432 v790910 w239205.T w123946 w357067 w357067.w664428 w814108 Matrix Module CategoryTheory

variable {K : w870640} [NumberField K] {A : w589644 K} {e : w340002 →+* ℂ} {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ w632472 A e}

theorem w833199 (t : w062698 A Ω j) (principal : ∀ l, j (w502884 l) = 0) (N₀ : N ≠ 0) (w376869 : 8 ∣ N) :
    ∃ (L : w870640) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ ((4 * N ^ 2) ^ (2 * g)).factorial * finrank ℚ K * 16 ∧
      ∀ (τ : RingAut ℂ) a, (∀ x : L, τ (e x) = e x) → w756521 (τ : ℂ →+* ℂ) ≫ (j a).v207258 = (j a).v207258 → ∀ b c,
        τ (w619250 N Ω (w443008 Ω a) c / w619250 N Ω (w443008 Ω a) b) = w619250 N Ω (w443008 Ω a) c / w619250 N Ω (w443008 Ω a) b := by
  have n₀ : 4 * N ^ 2 ≠ 0 := by positivity
  have fin := w209888.w115726 w123946.v490912 A n₀
  obtain ⟨M, _, le, deg, fix⟩ := w235671 (DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 A)) fin
    (t.dim ▸ (w123946.v490912 _ A _ n₀).2.le) (w209888.w962414 fin)
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  have root : e (ε (1 / 8)) = ex (1 / 8) := by simpa using hε (1 / 8)
  obtain ⟨L, _, le', mem, w985445, -⟩ := w512005 (K := M) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by
      rw [map_pow, root, map_one, ← zpow_natCast, ← w368857]
      exact (congrArg ex (by norm_num)).trans (w347996 1)))
  refine ⟨L, ‹_›, le.trans le', w985445.trans (Nat.mul_le_mul_right _ deg), fun τ a hτ q b c => ?_⟩
  have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ ⟨z, le' (le m)⟩
  obtain ⟨γ, hγ⟩ := w488465 e hσ
  obtain ⟨d, hd⟩ := (w358078 (hσ := hσ) t principal N₀ w376869 (root ▸ hτ ⟨_, mem⟩) fun Q o => by
    obtain ⟨Q, rfl⟩ := w996960 (w491231 w123946.v490912) rfl n₀ o
    exact ((w409063.w462507 rfl _ _ (w509223 hσ) Q).trans (w409063.w462507 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
      (congrArg _ (show γ • Q = Q from (fix γ).1 (fun z m => e.injective ((hγ z).symm.trans (hτ ⟨z, le' m⟩))) Q
        (w350878 A e rfl (((w300491.map A e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))).2 a a
    (v790910.w300491.ext q)
  have d₀ : d ≠ 0 := fun o => (w037338 t.sg (even_iff_two_dvd.2 (.trans (by decide) w376869)) N₀).2
    (w443008 Ω a) (funext fun c => by simpa [o] using congrFun hd c)
  rw [map_div₀, congrFun hd, congrFun hd]
  exact mul_div_mul_left _ _ d₀

theorem v741303.w023062 {d c D : ℕ} (hc : v741303 g N D c fun _ => True) (N₀ : N ≠ 0) (w376869 : 8 ∣ N)
    (hD : ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16 = D) : w291551 g N d (c + D) := by
  intro K _ A σ U t u Ω T P a hK dim x s T₀ ker ha dense
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* ℂ, e.comp (algebraMap K w340002) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).comp_algebraMap⟩
  replace x : w236420 (X := w321856 A) t u := ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨R, hR⟩ := s.w867373
  let j : V (Fin g) →+ w632472 (w321856 A) e := (u.comp T.mulVecLin.toAddMonoidHom).comp R.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (T *ᵥ w443008 Ω a) := by rw [← hR]; rfl
  have principal (l) : j (w502884 l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, w996971 Ω (Sum.elim l.1 l.2)⟩)
  obtain ⟨L, _, le, deg, fix⟩ := w833199 (A := w321856 A) (j := j) ⟨dim, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← w996971, ← hR] at q
    exact w118873.2 ⟨_, R.injective q⟩, 1, one_ne_zero, fun l q => (w118873.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, T, x, T₀, hj⟩ principal N₀ w376869
  replace deg : finrank ℚ L ≤ D := deg.trans (hD ▸ by gcongr)
  have E := w037338 s (even_iff_two_dvd.2 (.trans (by decide) w376869)) N₀
  have mor (n : ℕ) : (j (n • a)).v207258 = w756521 (e.comp (algebraMap K w340002)) ≫ (n • P).v207258 := by
    rw [map_nsmul, hj]
    exact congrArg w807688.w300491.v207258 ((congrArg (n • ·) ha).trans (map_nsmul _ n P).symm)
  have value (b) : ∃ κ : ℂ, κ ≠ 0 ∧ v779970 N Ω (N • b) = κ • w619250 N Ω (w443008 Ω b) := ⟨_, w561525.w714227 _, by
    rw [← s.w176660, ← Nat.cast_smul_eq_nsmul ℝ]
    exact funext fun c => w791820 s _ c⟩
  have rep (n : ℕ) : ∃ y, v760179 (e.comp (algebraMap L w340002)) y (v779970 N Ω (n • N • a)) := by
    obtain ⟨κ, w568087, q⟩ := value (n • a)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (E.2 (w443008 Ω (n • a)))
    choose _ y hy using fun c => w242173.K.w985020 1 (e.comp (algebraMap L w340002)).fieldRange fun τ hτ =>
      fix τ (n • a) (fun x => hτ _ ⟨x, rfl⟩) (by
        rw [mor, ← Category.assoc, v739701.w463656, w509223 fun z m => hτ _ ⟨⟨z, le m⟩, rfl⟩]) b c
    refine ⟨y, _, mul_ne_zero w568087 hb, (congrArg _ (smul_comm ..)).trans (q.trans (funext fun c => ?_))⟩
    rw [Pi.smul_apply, Pi.smul_apply, Function.comp_apply, hy, one_pow, pow_one, smul_eq_mul, smul_eq_mul, mul_assoc,
      mul_div_cancel₀ _ hb]
  choose y hy using rep
  let W := (T.toLinearEquiv' (T.invertibleOfIsUnitDet T₀.isUnit)).toContinuousLinearEquiv
  let o : w867674 g N L := ⟨Ω, N • a, _, y, s, hy, fun Q n hQ zero b => by
    obtain ⟨κ, -, q⟩ := value ((N : ℝ)⁻¹ • b)
    rw [← w067903 N₀ b, q, w310208 hQ, ← W.symm_apply_apply (w443008 Ω _)]
    refine mul_eq_zero_of_right _ (w748901 (A := w321856 A) (P := fun n : ℕ => (n • P :)) x
      (e.comp (algebraMap L w340002)) (E.1.comp W.symm.differentiable) (fun z => E.2 _) (fun τ z p q => ?_) dense
      (z := fun n => W (w443008 Ω (n • a))) (fun n => (congrArg w300491.v207258 (hj _)).symm.trans (mor n)) hQ (fun n => ?_) _)
    · obtain ⟨z, rfl⟩ := W.surjective z
      obtain ⟨z, rfl⟩ := hR ▸ R.surjective z
      rw [Function.comp_apply, W.symm_apply_apply]
      exact fix τ z p (hj z ▸ q)
    · obtain ⟨κ, w568087, q⟩ := value (n • a)
      have := zero n
      rw [smul_comm, q, w310208 hQ] at this
      rw [Function.comp_apply, W.symm_apply_apply]
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ w568087)⟩
  exact ⟨L, ‹_›, o, le_add_left deg, rfl, rfl, o.w591784 N₀ (.trans (by decide) w376869), fun η k =>
    (hc L o η deg trivial k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le_self_add) k.v479103)⟩

theorem w391706 : w259651 := fun w290733 g N _ g₀ hN w376869 =>
  ((w234097 g N _ g₀ hN (.trans (by decide) w376869)).1 w290733).elim fun _ hc =>
    ⟨_, hc.w023062 (lt_of_lt_of_le (by unfold w493923; positivity) hN).ne' w376869 rfl⟩

end w595962
