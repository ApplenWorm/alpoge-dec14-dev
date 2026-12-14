import P.M80614
import P.M50092
import P.M81211

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w560388.w846893.w270500 (w405203 w195429 w023259 w682818
  w772912 w221478)
open w357961.w080701 (w702044)

section Renaming

variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {w103486 : κ → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem w652207 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) (z : w300491 p ι S) :
    ev K w103486 (fun k => z (φ k)) = (ev K dep z).comp (rename (w405203 φ h)) :=
  MvPolynomial.algHom_ext fun _ => by simp only [AlgHom.comp_apply, rename_X, w695311]; rfl

private theorem w550806 (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : v129527 K w103486} (hQ : Q ∈ w360719 p w103486 K (fun k => ω (φ k)) γ) :
    rename (w405203 φ h) Q ∈ w360719 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ v957260 p ω _
  rw [w772912]
  exact hQ (mem_support_iff.2 hb)

end Renaming

private theorem w355351 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (w439130.v896959.v574918 r) ℤ) :
    w199037 p (w732678 r m) K (map (Int.castRingHom K) f) =
      (aeval (w317477 p (w732678 r m) K) f).coeff 0 ^ p ^ m := by
  have : CharP (v129527 K (w732678 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (v129527 K (w732678 r m)) p := ExpChar.prime Fact.out
  have h : (w199037 p (w732678 r m) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (v129527 K (w732678 r m)) p m).comp
        (WittVector.constantCoeff.comp (aeval (w317477 p (w732678 r m) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast C a, map_intCast, map_intCast]) fun l => by
      simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, w199037, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, iterateFrobenius_def] at this
  exact this

theorem w016003 (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7) (hk : 1 ≤ k) :
    w199037 p (w732678 r m) (w702044 p) (map (Int.castRingHom _) (w439130.v896959.rel r j)) ∈
      w433691 p (w702044 p) r m k := by
  have : CharP (w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w702044 p)).injective p
  let v : v973332 fun _ : Fin 7 => m + 1 := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : v129527 (w702044 p) fun _ : Fin 7 => m + 1).support =
      {Finsupp.single v (p ^ m)} :=
    support_X_pow v _
  have w795580 : v957260 p 1 (Finsupp.single v (p ^ m)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    rw [w221478, w269440]
    simp [v, pow_succ]
    field_simp
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (w910113 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, w795580]
  · refine (w606670 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    rw [ha, w795580]
    exact_mod_cast hk
  · rw [w355351, AlgHom.toLinearMap_apply, map_pow, w695311]
    rfl

section Copy

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ) (i : Fin d)

omit [Fact p.Prime] in
private theorem w029887 :
    w126839 p K d r m i = rename (w405203 (fun y : w439130.v896959.v574918 r => (y, i)) (w103486 := w732678 r m)
      (dep := w463384 d r m) fun _ => rfl) :=
  w195429 (p := p) _

private theorem w174701 (y : w439130.v896959.v574918 r) :
    WittVector.map (w126839 p K d r m i).toRingHom (w317477 p (w732678 r m) K y) =
      w317477 p (w463384 d r m) K (y, i) := by
  rw [w029887]
  exact w023259 _ y

private theorem w312994 :
    w300491.map (w126839 p K d r m i : v129527 K (w732678 r m) →+* v129527 K (w463384 d r m))
      (w601466 p K r m) = fun j => w413468 p K d r m (j, i) := by
  funext j
  unfold w300491.map w601466 w413468
  rw [aeval_def, aeval_def, eval₂_comp_left,
    RingHom.ext_int ((WittVector.map _).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
  congr 1
  funext y
  exact w174701 p K d r m i y

end Copy

theorem w345415 (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d) :
    (w433691 p (w702044 p) r m k).map (w126839 p (w702044 p) d r m i).toLinearMap ≤
      w873457 p (w702044 p) d r m k := by
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  let φ := w405203 (fun j : Fin 7 => (j, i)) (w103486 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) fun _ => rfl
  refine ⟨rename φ A, ⟨w550806 (ω := 1) _ _ hA.1, w682818 (ω := 1) _ hA.2⟩, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, w968919,
    w312994, w652207 (w103486 := fun _ : Fin 7 => m + 1)
    (dep := fun _ : Fin 7 × Fin d => m + 1) (fun j : Fin 7 => (j, i)) (fun _ => rfl),
    AlgHom.comp_apply]

theorem w224726 (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d)
    (f : MvPolynomial (w439130.v896959.v574918 r) (w702044 p)) :
    w126839 p _ d r m i (w199037 p (w732678 r m) _ f) =
      w199037 p (w463384 d r m) _ (rename (fun y => (y, i)) f) := by
  have key : (w126839 p (w702044 p) d r m i).comp (w199037 p (w732678 r m) _) =
      (w199037 p (w463384 d r m) _).comp (rename fun y => (y, i)) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w199037, w199037, aeval_X, aeval_X, map_pow,
      ← w174701 p _ d r m i y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

theorem w186019 (p : ℕ) [Fact p.Prime] (d r m : ℕ) (i : Fin d) (τ : w439130.v896959.v574918 r → ℝ) (x :
    ℝ)
    (Q : v129527 (w702044 p) (w732678 r m)) (hQ : Q ∈ w271546 p (w732678 r m) _ τ x) :
    w126839 p _ d r m i Q ∈ w271546 p (w463384 d r m) _ (fun y => τ y.1) x := by
  rw [w029887]
  exact w682818 (ω := fun y : w439130.v896959.v574918 r × Fin d => τ y.1) _ hQ

end w403962.w278415
