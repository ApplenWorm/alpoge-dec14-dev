import P.M83250
import P.M94056
set_option autoImplicit false

noncomputable section
namespace w249175.P.w963519
open CategoryTheory AlgebraicGeometry w217432 Additive
open w439130.w611278 (w864268)
open w439130.w611278.w864268 (w331436)
section
variable {R R' : Type} [Field R] [Field R'] {Y : Scheme} (P : Spec (.of R) ⟶ Y) {U : Y.Opens}
theorem w912272 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : w331436 P U s = ev P h s := by
  unfold w331436
  rw [dif_pos h, w250033]
theorem w550042 (h : ¬ ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : w331436 P U s = 0 := by
  unfold w331436
  rw [dif_neg h]
theorem w587731 (ψ : R →+* R') (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : w331436 (Spec.map (CommRingCat.ofHom ψ) ≫ P) U s = ψ (w331436 P U s) := by
  rw [w912272 _ ((v501117 P ψ).2 h), w912272 _ h, w201548 P ψ h]
theorem w347307 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : w331436 P U s ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s := by
  rw [w912272 P h]
  exact w584159 P h s
theorem w691518 (π : Y ⟶ Spec (.of R')) {m n : ℕ} (σ : Fin m → Γ(Y, U)) (p : (Fin n → Fin m) → R') : ∃ O ≤ U, ∀ (R : Type) [Field R] (e : R' →+* R) (P : Spec (.of R) ⟶ Y),
    P ≫ π = Spec.map (CommRingCat.ofHom e) → ⊤ ≤ P ⁻¹ᵁ U → (∑ w, e (p w) * ∏ s, w331436 P U (σ (w s)) ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ O) := by
  obtain ⟨κ, hκ⟩ := w220534 π U
  refine ⟨Y.basicOpen (∑ w, κ (p w) * ∏ s, σ (w s)), Y.basicOpen_le _, fun R _ e P w h => ?_⟩
  rw [← w584159 P h]
  simp only [map_sum, map_mul, map_prod, hκ R e P h w, w912272 P h]
end
variable {K : w186652} {A : w864268 K} {m : ℕ} (c : v106995 A m) {R : Type} [Field R] {e : K →+* R}
def w743629 (P : A.v566686 e) (j : Fin m) : Fin m → R := fun i => w331436 (toMul P).left _ (c.s j i)
theorem v122109 {P : A.v566686 e} {j : Fin m} (h : v251885 P (c.U j)) : w743629 c P j j = 1 := by
  unfold w743629
  rw [c.self, w912272 _ h, map_one]
theorem v477196 {P : A.v566686 e} {i j : Fin m} (h : v251885 P (c.U i)) (h' : v251885 P (c.U j)) : ∃ a : R, a ≠ 0 ∧ w743629 c P j = a • w743629 c P i :=
  ⟨w743629 c P j i, left_ne_zero_of_mul_eq_one ((c.mul R e P i j j h h').symm.trans (v122109 c h')), funext fun k => c.mul R e P i j k h h'⟩
theorem w448952 {P : A.v566686 e} {i j : Fin m} (h : v251885 P (c.U j)) (n : w743629 c P j i ≠ 0) : v251885 P (c.U i) :=
  mono (toMul P).left ((c.inf i j).ge.trans inf_le_right) ((w347307 (toMul P).left h (c.s j i)).1 n)
theorem w112340 (P : v542217 A) (U : A.toOver.left.Opens) : v251885 (A := A) (i := algebraMap K Q) (up A P) U ↔ v251885 P U := v501117 (toMul P).left (algebraMap K Q)
theorem w377325 {P : v542217 A} {j : Fin m} (h : v251885 P (c.U j)) : w743629 (e := algebraMap K Q) c (up A P) j = algebraMap K Q ∘ w743629 c P j :=
  funext fun i => w587731 (toMul P).left (algebraMap K Q) h (c.s j i)
theorem w237795 (s : v419327 K) (P : w207321 A) (U : A.toOver.left.Opens) : v251885 (A := A) (i := algebraMap K Q) (s • P : w207321 A) U ↔ v251885 (A := A) (i := algebraMap K Q) P U :=
  v501117 P.v207258 (s.1 : Q →+* Q)
theorem w224356 (s : v419327 K) {P : w207321 A} {j : Fin m} (h : v251885 (A := A) (i := algebraMap K Q) P (c.U j)) :
    w743629 (e := algebraMap K Q) c (s • P : w207321 A) j = s.1 ∘ w743629 (e := algebraMap K Q) c P j :=
  funext fun i => w587731 P.v207258 (s.1 : Q →+* Q) h (c.s j i)
theorem inj {P P' : A.v566686 e} {i j : Fin m} (h : v251885 P (c.U i)) (h' : v251885 P' (c.U j)) {a : R} (q : w743629 c P i = a • w743629 c P' j) : P = P' := by
  have u := w448952 c h' (right_ne_zero_of_mul_eq_one ((congrFun q i).symm.trans (v122109 c h)))
  obtain ⟨b, -, r⟩ := v477196 c u h'
  rw [r, smul_smul] at q
  have t := congrFun q i
  rw [Pi.smul_apply, v122109 c h, v122109 c u, smul_eq_mul, mul_one] at t
  rw [← t, one_smul] at q
  exact c.inj R e P P' i h u (congrFun q)
theorem v489398 (j : Fin m) {n : ℕ} (p : (Fin n → Fin m) → K) : ∃ O ≤ c.U j, ∀ (R : Type) [Field R] (e : K →+* R) (P : A.v566686 e), v251885 P (c.U j) →
    (∑ w, e (p w) * ∏ s, w743629 c P j (w s) ≠ 0 ↔ v251885 P O) := by
  obtain ⟨O, l, h⟩ := w691518 A.toOver.hom (c.s j) p
  exact ⟨O, l, fun R _ e P => h R e (toMul P).left (Over.w (toMul P))⟩
end w249175.P.w963519

open w249175.P.w963519 in
theorem w249175.P.w074208 (he : w249175.v931748) : w249175.w974965 := by
  intro K _ A m c
  refine ⟨?_, fun P P' q => ?_, fun y hy => ?_⟩
  · choose j hj using fun P : w207321 A => w511153 P.v207258 c.cover
    exact ⟨fun P => w743629 (e := algebraMap K Q) c P (j P), fun P => ⟨j P, hj P, rfl⟩⟩
  · obtain ⟨j, h⟩ : ∃ j, v251885 P (c.U j) := w511153 (Additive.toMul P).left c.cover
    have h' : v251885 P' (c.U j) := (w112340 P' _).1 ((congrArg (fun Z : w207321 A => v251885 (A := A) (i := algebraMap K Q) Z (c.U j)) q).mp ((w112340 P _).2 h))
    have := (w377325 c h).symm.trans ((congrArg (fun Z : w207321 A => w743629 (e := algebraMap K Q) c Z j) q).trans (w377325 c h'))
    exact c.inj _ _ P P' j h h' fun i => (algebraMap K Q).injective (congrFun this i)
  replace hy : ∀ P : w207321 A, ∃ j, v251885 (A := A) (i := algebraMap K Q) P (c.U j) ∧ y P = w743629 (e := algebraMap K Q) c P j := hy
  choose j w353001 w626790 using hy
  refine ⟨fun P z => one_ne_zero ((w963519.v122109 c (w353001 P)).symm.trans (congrFun ((w626790 P).symm.trans z) _)), fun P P' ⟨a, _, q⟩ => ?_, fun s P => ?_, fun P => ?_,
    fun S hS P n p h => ?_⟩
  · exact inj c (w353001 P) (w353001 P') ((w626790 P).symm.trans (q.trans (congrArg (a • ·) (w626790 P'))))
  · obtain ⟨a, a0, q⟩ := v477196 c ((w237795 s P _).2 (w353001 P)) (w353001 (s • P))
    exact ⟨a, a0, (w626790 _).trans (q.trans (congrArg (a • ·) ((w224356 c s (w353001 P)).trans (congrArg (s.1 ∘ ·) (w626790 P).symm))))⟩
  · have h := (w112340 P _).1 (w353001 (up A P))
    have e1 : y (up A P) = algebraMap K Q ∘ w743629 c P (j (up A P)) := (w626790 _).trans (w377325 c h)
    have e2 := v479243 (w743629 c P) (j (up A P)) fun i => (em (v251885 P (c.U i))).elim (fun u => .inr (v477196 c h u))
      fun u => .inl (funext fun k => w550042 (Additive.toMul P).left u (c.s i k))
    rw [e1, he, ← e2]
    unfold v106995.v319926 w743629
    first | rfl | congr!
  · refine v975481 (K := K) p _ fun φ => by_contra fun z => ?_
    rw [w626790] at z
    obtain ⟨O, l, hO⟩ := v489398 c (j P) fun w => φ (p w)
    obtain ⟨a, w536034, w654381⟩ := hS O (v221347 P.v207258 ((hO Q (algebraMap K Q) P (w353001 P)).1 z))
    have w934057 : v251885 a (c.U (j P)) := mono (Additive.toMul a).left l w654381
    obtain ⟨t, t0, q⟩ := v477196 c ((w112340 a _).2 w934057) (w353001 (up A a))
    have e1 : y (up A a) = t • (algebraMap K Q ∘ w743629 c a (j P)) := (w626790 _).trans (q.trans (congrArg (t • ·) (w377325 c w934057)))
    have := h _ ⟨a, w536034, rfl⟩
    rw [e1] at this
    exact (hO K (RingHom.id K) a w934057).2 w654381 (v804236 p t0 this φ)
