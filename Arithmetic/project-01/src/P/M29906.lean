import P.M01233
import P.M87384
import P.M95308
import P.M26467
import P.M32043
import P.M95260

namespace w595962

open w807688 w242173.K MvPolynomial CategoryTheory AlgebraicGeometry Matrix NumberField

open private w836993.w027430 from P.M95260 in
theorem w683817.w926447 {K : w870640} [NumberField K] {A : w589644 K} {e g} (F : w683817 A e g) {χ}
    (hχ : w063272 χ) : ∃ E k, k ≠ 0 ∧ w223412 F.complex E k ∧ ∀ s, w403993 (F.law s) (χ s) E E := by
  obtain rfl := F.dim_eq
  have x : v790910.w236420 (X := w357067.w664428.w321856 A) F.parameter F.exp := ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
  obtain ⟨H, pos, int⟩ := w239205.T.w199792 x (v790910.w413205 _ _ _ _ _ _ x)
  have mem (a) : F.exp (F.period.col a) = 0 := (F.kernel _).2 ⟨Pi.single a 1, (mulVec_single_one _ a).symm.trans
    (congrArg _ (funext fun i => by simp [Pi.single_apply]))⟩
  obtain ⟨E, hE⟩ := w836993.w027430 F.w154870 pos fun a b => int _ (mem a) _ (mem b)
  exact (w800117 K A e _ F χ hχ E 0 hE).w926447

theorem w443046 : w192353 := by
  refine ⟨fun g hg => ⟨16 * w493923 g, hg, by omega, dvd_mul_right _ _⟩, fun K _ A e => ?_⟩
  obtain ⟨⟨χ, hχ⟩, h⟩ := w700985 K
  obtain ⟨F⟩ := (h A e).1
  obtain ⟨D, k, k₀, hD, inv⟩ := F.w926447 hχ
  exact ⟨k, fun N => w823400 K A e _ F χ D k N hχ hD k₀ inv⟩

variable {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {e : w340002 →+* ℂ} {g k N m : ℕ}

private theorem v708928 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {i : K →+* R} {i' : K →+* R'}
    {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''} (w : ψ'.comp ψ = χ) (h : ψ.comp i = i')
    (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : w300491 A i) :
    w300491.map A ψ' h' (w300491.map A ψ h P) = w300491.map A χ h'' P := w357067.w409063.w462507 (A := w357067.w664428.w321856 A) w h h' h'' P

private theorem v776495 (P : w300491 A σ) : w300491.map A (RingHom.id ℂ) σ.id_comp P = P := w300491.ext (by
  change w756521 (RingHom.id ℂ) ≫ P.v207258 = _
  simp [w756521])

private theorem w095571.w024466 (X : w095571 A σ g k N m) {τ : ℂ →+* ℂ} {h : τ.comp σ = σ} {x x'}
    (move : w300491.map A τ h (X.v738330 x) = X.v738330 x') {Q : MvPolynomial (Fin m) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    eval (X.form · x') (map τ Q) = 0 ↔ eval (X.form · x) Q = 0 := by
  obtain ⟨κ, w568087, q⟩ := (X.w372333 τ h (P := X.v738330 x) (X.w817967 x) x').1 move
  rw [q, w310208 (hQ.map τ), mul_eq_zero_iff_left (pow_ne_zero n w568087), ← map_eval, map_eq_zero]

open private v623826 from P.M64154 in
private theorem w095571.w839942 [NumberField K] (X : w095571 A (e.comp (algebraMap K w340002)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {P : w300491 A (RingHom.id K)} (off : w884953 P) : w127876 P := by
  intro O w848696
  obtain ⟨a, ha⟩ := X.w977968 (w300491.map A _ (RingHom.comp_id _) P)
  let c := X.w961102
  refine (v623826 ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (u := fun x => (X.v738330 x).hom)
    X.w977968 X.w817967 (z := (· • a)) (fun Q n hQ zero w => by_contra fun ne => ?_) w848696).imp fun j hj => ?_
  swap
  · rw [map_nsmul, ha, ← map_nsmul] at hj
    exact fun x _ => Subsingleton.elim (w756521 (e.comp (algebraMap K w340002)) default) x ▸
      hj (Set.mem_univ (default : Spec (.of ℂ)))
  have n₀ : n ≠ 0 := by
    rintro rfl
    have e (x) : eval x Q = eval 0 Q := by simpa using (w310208 hQ 0 x).symm
    exact ne ((e _).trans ((e _).symm.trans (zero 0)))
  let S := (fun Q x => eval (X.form · x) Q) '' {Q | Q.IsHomogeneous n ∧ ∀ j : ℕ, eval (X.form · (j • a)) Q = 0}
  have fix (τ : ℂ →+* ℂ) (h) : w300491.map A τ h (X.v738330 a) = X.v738330 a := by
    rw [ha]
    exact v708928 h _ _ _ P
  have key {τ : ℂ →+* ℂ} {h x x'} (move : w300491.map A τ h (X.v738330 x) = X.v738330 x') (z : ∀ F ∈ S, F x' = 0) :
      ∀ F ∈ S, F x = 0 := by
    rintro _ ⟨G, ⟨hG, G₀⟩, rfl⟩
    exact (X.w024466 move hG).1 (z _ ⟨_, ⟨hG.map τ, fun j => (X.w024466 (h := h)
      (by rw [map_nsmul, map_nsmul, fix]) hG).2 (G₀ j)⟩, rfl⟩)
  have k₀ := X.ne_zero
  have w512847 (x) : X.v738330 x ∈ X.v738330 '' {x | ∀ F ∈ S, F x = 0} ↔ ∀ F ∈ S, F x = 0 :=
    ⟨fun ⟨_, z, q⟩ => key ((v776495 _).trans q.symm) z, fun z => ⟨x, z, rfl⟩⟩
  obtain ⟨p, δ, hp, p₁, δ₀, w129731, ⟨x, hx⟩, w050415⟩ := w357435 X.w499241 (even_two_mul k)
    (by positivity) (S := S) (q := n * N ^ 2) (by
      rintro _ ⟨G, hG, rfl⟩
      exact w884518.w004672 X.v262091 hG.1) (by positivity) ⟨_, ⟨Q, ⟨hQ, zero⟩, rfl⟩, Function.ne_iff.2 ⟨w, ne⟩⟩
    (a := a) (by
      rintro _ ⟨G, hG, rfl⟩
      exact hG.2) X.w977968 (fun l => by
      rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, X.w764974, smul_zero]) w512847
  obtain ⟨B, φ, sub, lt, mem⟩ := X.w845864 N₀ hN hp p₁ δ₀ w129731 fun τ h => by
    have h' : (τ.symm : ℂ →+* ℂ).comp _ = _ := RingHom.ext fun z => τ.symm_apply_eq.2 (RingHom.congr_fun h z).symm
    have left (y) := (v708928 (A := A) τ.symm_comp h h' _ y).trans (v776495 y)
    refine w050415 ((w300491.map A _ h).toAddEquiv (w300491.map A _ h') (AddMonoidHom.ext left) (AddMonoidHom.ext fun y =>
      (v708928 τ.comp_symm h' h _ y).trans (v776495 y))) (fix _ h) fun y => ?_
    obtain ⟨y, rfl⟩ := X.w977968 y
    obtain ⟨y', q⟩ := X.w977968 (w300491.map A _ h (X.v738330 y))
    rw [AddMonoidHom.toAddEquiv_apply, ← q, w512847, w512847]
    exact ⟨key q.symm, key ((congrArg (w300491.map A _ h') q).trans (left _))⟩
  exact off B φ δ sub (lt.trans_eq X.dim_eq.symm) δ₀ (mem _ x (by rw [v708928 rfl _ _ (RingHom.comp_id _), map_nsmul, ← ha, hx]))

theorem w273067 : w124729 := by
  intro K _ A P
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)
  refine ⟨fun off => ?_, fun simple infinite B φ n sub lt n₀ ⟨Q, hQ⟩ => ?_⟩
  · obtain ⟨k, h⟩ := w443046.2 K A e
    obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
    exact X.w839942 (by decide) (by decide) off
  obtain ⟨U, t, u, hu⟩ := w939134 B (e.comp (algebraMap K w340002))
  have : IsEmpty (Fin (dim B)) := simple B φ sub lt ▸ inferInstance
  obtain rfl : Q = 0 := v790910.w350878 (w357067.w664428.w321856 B) e rfl (hu.surj.subsingleton.elim _ _)
  exact infinite (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n₀.bot_lt, v790910.w350878 (w357067.w664428.w321856 A)
    (algebraMap K w340002) rfl (hQ.symm.trans ((map_zero φ).trans (map_zero _).symm))⟩)

open v531393 in
theorem w203919 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w313156.w299671 e C) {b n : ℕ} [NumberField K]
    (deg : Module.finrank ℚ K ≤ min b n) (w739387 : (discr K).natAbs ≤ n) (good : w205631 b n A) (i : w340002 →+* ℂ)
    (N₀ : N ≠ 0) (hN : 16 ∣ N) : ∃ m, Nonempty (w095571 A (i.comp (algebraMap K w340002)) (dim A)
      (w657636 b (w385343 b n (w072227 e C b))).factorial N m) := by
  obtain ⟨⟨χ, hχ⟩, frames⟩ := w700985 K
  obtain ⟨F⟩ := (frames A i).1
  obtain ⟨E, hE, inv⟩ := (w124117 e C h b n _ le_rfl).w692453 K A i _ F (le_min_iff.1 deg).1 good.1
    ⟨(le_min_iff.1 deg).2, w739387⟩ good.2 χ hχ
  exact w823400 K A i _ F χ E _ N hχ hE (Nat.factorial_ne_zero _) inv N₀ hN

end w595962
