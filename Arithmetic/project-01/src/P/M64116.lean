module
public import P.M47525
public import P.M47356
public import P.M88644

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 w439130.w056416 w439130.w611278 Fintype
open scoped Nat

variable {g : ℕ}

section Laws

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w510795 {σ : Type} {g : ℕ} (m : ℕ) (hm : m ≤ 2 ^ g) :
    v992012 g (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.2.2.1 m (by simpa using hm)

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using w510795 (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem w558296 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w018077 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem w883984 {σ τ : Type} {g : ℕ} (S : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ j ∈ S, v992012 g (f j)) : v992012 (g + S.card) (∑ j ∈ S, f j) :=
  ((w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S f hf).1

private theorem w687016 {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ a b, v992012 g (M a b)) :
    v992012 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hle : g ≤ g') : w854558 g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, w586498 hle hb, he⟩

private theorem w104209 {R S Λ : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : Λ → R)
    (P : MvPolynomial Λ ℤ) : f (aeval w P) = aeval (fun l => f (w l)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

end Laws

section w057328

variable {G : ℕ → ℕ} (hG : w767388 G) (s : ℕ)
include hG

private theorem w250630 {i x : ℕ} (h : x ≤ (G^[i] s + 2) ^ (G^[i] s + 2)) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact h.trans (hG.2 _)

private theorem w496146 {i j : ℕ} (hij : i ≤ j) : G^[i] s ≤ G^[j] s := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (w250630 hG s ?_)
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

private theorem v119957 {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) : x ≤ G^[j] s :=
  hx.trans (w496146 hG s hij)

private theorem w466590 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x ^ y ≤ G^[i + 1] s :=
  w250630 hG s ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem w289975 {i x : ℕ} (hx : x ≤ (G^[i] s + 2) ^ 2) : x ≤ G^[i + 1] s :=
  w250630 hG s (hx.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem w877084 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x + y ≤ G^[i + 1] s :=
  w289975 hG s (by nlinarith)

private theorem w475500 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x * y ≤ G^[i + 1] s :=
  w289975 hG s (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))

private theorem w974561 {i x : ℕ} (hx : x ≤ G^[i] s) : x ! ≤ G^[i + 1] s :=
  (Nat.factorial_le_pow x).trans (w466590 hG s hx hx)

private theorem w607200 {i : ℕ} (hi : 1 ≤ i) : 2 ≤ G^[i] s := by
  refine v119957 hG s (i := 1) ?_ hi
  rw [Function.iterate_one]
  exact (Nat.le_add_left 2 s).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))

end w057328

section w956067

private theorem w678069 {B B' J C : Type} [CommRing B] [CommRing B'] [Algebra ℚ B'] [Algebra B B']
    [Finite C] (v : J → C → B) {r N₀ : ℕ} (hN₀ : 0 < N₀)
    (h : ∀ (A : Type) [Field A] (x : B →+* A), (N₀ : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b j => x (v (β b) j)) :
    Ideal.span (Set.range fun p : (Fin r → J) × (Fin r → C) =>
      algebraMap B B' (Matrix.of fun a b => v (p.1 b) (p.2 a)).det) = ⊤ := by
  classical
  by_contra w713276
  obtain ⟨𝔪, w944744, hle⟩ := Ideal.exists_le_maximal _ w713276
  let x : B →+* 𝔪.ResidueField := (algebraMap B' 𝔪.ResidueField).comp (algebraMap B B')
  have hN : (N₀ : 𝔪.ResidueField) ≠ 0 := by
    rw [← map_natCast ((algebraMap B' 𝔪.ResidueField).comp (algebraMap ℚ B')) N₀]
    exact (map_ne_zero _).mpr (by exact_mod_cast hN₀.ne')
  obtain ⟨β, hβ⟩ := h _ x hN
  obtain ⟨γ, hγ⟩ := w486278 (fun b j => x (v (β b) j)) hβ
  apply hγ
  have hmem : algebraMap B B' (Matrix.of fun a b => v (β b) (γ a)).det ∈ 𝔪 :=
    hle (Ideal.subset_span ⟨(β, γ), rfl⟩)
  have h0 := (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mpr hmem
  rw [← RingHom.comp_apply, RingHom.map_det] at h0
  exact h0

private theorem w787899 {B A J C : Type} [CommRing B] [Field A] (x : B →+* A)
    (v : J → C → B) {r : ℕ} (β : Fin r → J) (γ : Fin r → C)
    (h : x (Matrix.of fun a b => v (β b) (γ a)).det ≠ 0) :
    LinearIndependent A fun b j => x (v (β b) j) := by
  rw [RingHom.map_det] at h
  have hcols := Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  refine LinearIndependent.of_comp (LinearMap.funLeft A A γ) ?_
  have e : (LinearMap.funLeft A A γ) ∘ (fun b j => x (v (β b) j)) =
      fun b => Matrix.transpose (x.mapMatrix (Matrix.of fun a b => v (β b) (γ a))) b := by
    funext b a
    rfl
  rw [e]
  exact hcols

end w956067

section Hull

variable {R K Λ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] (w : Λ → R) (h : R)

private abbrev w874826 : Option Λ → K := fun o => o.elim (algebraMap R K h)⁻¹ fun l => algebraMap R K (w l)

private theorem w067525 (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    (a : R) :
    algebraMap R K a ∈ w978860 (w874826 (K := K) w h) := by
  obtain ⟨P, rfl⟩ := hw a
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp =>
    simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (f := w874826 (K := K) w h) (some l)))

private theorem w159191 {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) :
    (algebraMap R K d)⁻¹ ∈ w978860 (w874826 (K := K) w h) := by
  rw [hd, mul_inv, ← map_natCast (algebraMap ℚ K), ← map_inv₀]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_range_self (f := w874826 (K := K) w h) none))

private theorem w204287 (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) (z : w201531 (v108557 K d) K) :
    (z : K) ∈ w978860 (w874826 (K := K) w h) := by
  have hB : ∀ b : v108557 K d, (b : K) ∈ w978860 (w874826 (K := K) w h) := by
    rintro ⟨b, hb⟩
    change b ∈ _
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact w159191 w h hd
    | algebraMap a => exact w067525 w h hw a
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨z, hz⟩ := z
  change z ∈ _
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    change ((m : K))⁻¹ ∈ _
    rw [← map_natCast (algebraMap ℚ K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  | algebraMap b => exact hB b
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end Hull

theorem w032004 {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : w767388 G) (hA : w247482 G) {s : ℕ}
    (w240261 : w786004 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, v992012 s (H i)) (w152520 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (w595136 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hN' : N ∣ (G^[25] s)!) (i : κ) {ν : Type} [Fintype ν] (hgs : g ≤ s) (hν : Fintype.card ν ≤ s)
    (P : w126505 (v108557 K (D i)) ν g y)
    (P' : w126505 (w201531 (v108557 K (D i)) K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f)
    (hc : P'.w526046 = P.w526046) (w573381 : P'.volume = P.volume) (c₀ : ι) (hf : P'.v577474 c₀)
    [LinearOrder ι] (w480449 : w164717 (w201531 (v108557 K (D i)) K) y)
    (hg' : w371276 (w201531 (v108557 K (D i)) K) y)
    (w114966 : ∀ 𝔪 : Ideal (w201531 (v108557 K (D i)) K), 𝔪.IsMaximal →
      ∃ s' : Algebra.adjoin (w201531 (v108557 K (D i)) K) (Set.range y) →ₐ[w201531 (v108557 K (D i)) K]
        w201531 (v108557 K (D i)) K, s' ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (w307406 : ∀ (B' : Type) [CommRing B'] [Algebra (v108557 K (D i)) B'] (q m : ℕ), G^[20] s ≤ m →
      v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := v108557 K (D i)) y)) (Unit →₀ B'))
      (v100749.w058857 (RingHom.ker (aeval (R := v108557 K (D i)) y)) (Unit →₀ B')) q m)
    (hp : Module.Projective (v108557 K (D i)) (w189907 (v108557 K (D i)) y (G^[20] s))) {r L : ℕ}
    (hr : Module.finrank (v108557 K (D i)) (w189907 (v108557 K (D i)) y (G^[20] s)) = r + 1)
    (l : Fin L → w189907 (v108557 K (D i)) y ((G^[20] s) + 2) →ₗ[v108557 K (D i)] v108557 K (D i))
    (V : Fin L → (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ) (w068228 : L ≤ G^[40] s)
    (hVs : ∀ j γ, v992012 (G^[40] s) (V j γ))
    (w965019 : ∀ j γ, l j ⟨w383236 y γ, w378628 _ _ _⟩ = algebraMap R (v108557 K (D i)) (aeval w (V j γ)))
    (hsplit : ∃ t : Fin L → w189907 (v108557 K (D i)) y ((G^[20] s) + 2), ∀ u, u = ∑ j, l j u • t j)
    (w291879 : ∀ (E : Fin g → ν) (j : Fin g) (β : Fin (G^[20] s) → ι), ∃ (C : (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ)
      (e m' : ℕ), (∀ γ, v992012 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m' ∧ m' ∣ (G^[10] s)! ∧
      algebraMap R K ((m' : R) * aeval w (H i)) ^ e *
        (y c₀ ^ ((G^[20] s) + 2) * P.field E j (w383236 y β / y c₀ ^ (G^[20] s))) =
        ∑ γ, algebraMap R K (aeval w (C γ)) * w383236 y γ) :
    ∃ w757149 : ℕ, 0 < w757149 ∧ w757149 ∣ (G^[60] s)! ∧ ∀ (A : Type) [Field A] (x : v108557 K (D i) →+* A), (w757149 : A) ≠ 0 →
      ∃ β : Fin r → Fin (G^[20] s) → ι, LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l j.2.2
        ⟨_, P.w772129 hy j.1 j.2.1 c₀ (w378628 _ y (β b))⟩) := by
  classical
  obtain ⟨τ, _, yb, hind, hτ, hcard, hsize⟩ := w240261
  rw [Fintype.card_sum] at hcard
  have w495512 : IsDomain R := hinj.isDomain _
  have hHK : algebraMap R K (aeval w (H i)) ≠ 0 := fun h0 => w152520 i (hinj (by rw [h0, map_zero]))
  have w076243 : (N : K) ≠ 0 := by exact_mod_cast w595136.ne'
  have w730030 : algebraMap R K (D i) = N * algebraMap R K (aeval w (H i)) := by rw [hD, map_mul, map_natCast]
  have hD0 : D i ≠ 0 := fun h0 => mul_ne_zero w076243 hHK (by rw [← w730030, h0, map_zero])
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ (aeval w).toRingHom hw
  have : IsLocalization.Away (D i) (v108557 K (D i)) := w407581 hinj hD0
  have : IsNoetherianRing (v108557 K (D i)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (D i)) _ inferInstance
  obtain ⟨N₀, hN₀, w836963⟩ := w598783 hy P P' hd hc w573381 c₀ hf w480449 hg' w114966 (n₀ := G^[20] s)
    (fun B' _ _ q m hm => w656628 y (fun B'' _ _ => w307406 B'' q m hm) B') le_rfl hp hr l hsplit
  set val : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → v108557 K (D i) := fun β j => l j.2.2
    ⟨_, P.w772129 hy j.1 j.2.1 c₀ (w378628 _ y β)⟩ with w107972
  have htop := w678069 (B' := w201531 (v108557 K (D i)) K) val hN₀ w836963
  obtain ⟨c, hc1⟩ := Ideal.mem_span_range_iff_exists_fun.mp (htop ▸ Submodule.mem_top :
    (1 : w201531 (v108557 K (D i)) K) ∈ _)
  choose w201609 e m' hC he w227465 hm' heq using w291879
  have hentry : ∀ β (j : (Fin g → ν) × Fin g × Fin L),
      algebraMap R (v108557 K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β * val β j =
        ∑ γ, algebraMap R (v108557 K (D i)) (aeval w (w201609 j.1 j.2.1 β γ)) *
          algebraMap R (v108557 K (D i)) (aeval w (V j.2.2 γ)) := by
    intro β j
    have hpc : algebraMap R (v108557 K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β •
        (⟨_, P.w772129 hy j.1 j.2.1 c₀ (w378628 _ y β)⟩ :
          w189907 (v108557 K (D i)) y (G^[20] s + 2)) =
        ∑ γ, algebraMap R (v108557 K (D i)) (aeval w (w201609 j.1 j.2.1 β γ)) •
          (⟨w383236 y γ, w378628 _ _ _⟩ : w189907 (v108557 K (D i)) y (G^[20] s + 2)) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      simp only [Submodule.coe_smul, Algebra.smul_def, map_pow]
      exact heq j.1 j.2.1 β
    have := congrArg (l j.2.2) hpc
    simp only [map_smul, map_sum, w965019, smul_eq_mul] at this
    exact this
  let w271337 : MvPolynomial Λ ℤ := MvPolynomial.C (((G^[10] s)! : ℕ) : ℤ) * H i
  let Q : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → MvPolynomial Λ ℤ := fun β j =>
    w271337 ^ (G^[30] s - e j.1 j.2.1 β) * MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) *
      ∑ γ, w201609 j.1 j.2.1 β γ * V j.2.2 γ
  have hQ : ∀ β j, algebraMap R (v108557 K (D i)) (aeval w w271337) ^ G^[30] s * val β j =
      algebraMap R (v108557 K (D i)) (aeval w (Q β j)) := by
    intro β j
    obtain ⟨q, hq⟩ := hm' j.1 j.2.1 β
    obtain ⟨k, hk⟩ : ∃ k, G^[30] s = k + e j.1 j.2.1 β := ⟨_, (Nat.sub_add_cancel (he _ _ _)).symm⟩
    have w157548 : (G^[10] s)! / m' j.1 j.2.1 β = q := by rw [hq, Nat.mul_div_cancel_left _ (w227465 _ _ _)]
    have h1 := hentry β j
    simp only [Q, w271337]
    rw [w157548, hk, Nat.add_sub_cancel, hq]
    simp only [map_mul, map_pow, map_sum, Nat.cast_mul, map_natCast] at h1 ⊢
    linear_combination ((((m' j.1 j.2.1 β : ℕ) : v108557 K (D i)) * (q : v108557 K (D i)) *
      algebraMap R (v108557 K (D i)) (aeval w (H i))) ^ k * (q : v108557 K (D i)) ^ e j.1 j.2.1 β) * h1
  let w013848 := (Fin r → Fin (G^[20] s) → ι) × (Fin r → (Fin g → ν) × Fin g × Fin L)
  let minor : w013848 → v108557 K (D i) := fun p => (Matrix.of fun a b => val (p.1 b) (p.2 a)).det
  let w446829 : w013848 → MvPolynomial Λ ℤ := fun p => (Matrix.of fun a b => Q (p.1 b) (p.2 a)).det
  have w346771 : ∀ p, algebraMap R (v108557 K (D i)) (aeval w w271337) ^ (G^[30] s * r) * minor p =
      algebraMap R (v108557 K (D i)) (aeval w (w446829 p)) := by
    intro p
    have e1 : ((algebraMap R (v108557 K (D i))).comp (aeval w).toRingHom).mapMatrix
        (Matrix.of fun a b => Q (p.1 b) (p.2 a)) =
        (algebraMap R (v108557 K (D i)) (aeval w w271337) ^ G^[30] s) • Matrix.of fun a b => val (p.1 b) (p.2 a) := by
      refine Matrix.ext fun a b => ?_
      exact (hQ (p.1 b) (p.2 a)).symm
    have e2 := congrArg Matrix.det e1
    rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin, ← pow_mul] at e2
    exact e2.symm
  have hΛ : Fintype.card Λ ≤ s := by omega
  have hι : Fintype.card ι ≤ s := by omega
  have w711671 : ∀ l', w854558 s yb (algebraMap R K (w l')) := fun l' => hsize (Sum.inl l')
  have w775088 := hA.1.1.2.1
  have w834792 := hA.2.2.2.1
  have w858070 : r + 1 ≤ Fintype.card ι ^ G^[20] s := by
    have hpc : w189907 (v108557 K (D i)) y (G^[20] s) =
        Submodule.span (v108557 K (D i)) (Set.range fun β : Fin (G^[20] s) → ι => w383236 y β) :=
      le_antisymm (w451074 y _)
        (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact w378628 _ y β))
    rw [← hr, hpc]
    exact (finrank_range_le_card (R := v108557 K (D i)) fun β : Fin (G^[20] s) → ι => w383236 y β).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  set w045403 := G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s +
    (G^[30] s + G^[40] s + Fintype.card (Fin (G^[20] s + 2) → ι)) with w298011
  have w667760 : v992012 ((G^[10] s)! + s) w271337 :=
    w558296 (w510795 _ Nat.lt_two_pow_self.le) (hH i)
  have hQb : ∀ β j, v992012 w045403 (Q β j) := by
    intro β j
    have h1 := w586498 (Nat.mul_le_mul_right _ (Nat.sub_le (G^[30] s) (e j.1 j.2.1 β)))
      (w018077 w667760 (G^[30] s - e j.1 j.2.1 β))
    have h2 : v992012 ((G^[10] s)! ^ G^[30] s)
        (MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) : MvPolynomial Λ ℤ) := by
      have hle : ((G^[10] s)! / m' j.1 j.2.1 β) ^ e j.1 j.2.1 β ≤ 2 ^ ((G^[10] s)! ^ G^[30] s) :=
        ((Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans
          (Nat.pow_le_pow_right (Nat.factorial_pos _) (he _ _ _))).trans Nat.lt_two_pow_self.le
      have := w510795 (σ := Λ) _ hle
      rwa [Nat.cast_pow] at this
    have h3 := w883984 Finset.univ (fun γ => w201609 j.1 j.2.1 β γ * V j.2.2 γ)
      (fun γ _ => w558296 (hC j.1 j.2.1 β γ) (hVs j.2.2 γ))
    rw [Finset.card_univ] at h3
    exact w558296 (w558296 h1 h2) h3
  set w991681 := r * (w045403 + r) + s with w247319
  have w123639 : ∀ p, v992012 w991681 (w446829 p) := fun p => by
    have := w687016 (Matrix.of fun a b => Q (p.1 b) (p.2 a)) fun a b => hQb _ _
    rw [Fintype.card_fin] at this
    exact w586498 (Nat.le_add_right _ _) this
  let E : w198150 := w198150.mk K τ yb hind
  have w217157 : s ≤ w991681 := Nat.le_add_left _ _
  have w144868 : ∀ p, w854558 (G w991681) yb (aeval (fun l' => algebraMap R K (w l')) (w446829 p)) := fun p =>
    (w775088 E w991681 Λ).1 (fun l' => algebraMap R K (w l')) _ (fun l' => w968506 (w711671 l') w217157)
      ⟨w446829 p, 1, w123639 p, w002415 w991681, by simp, by simp⟩
  have w169195 : aeval (fun l' => algebraMap R K (w l')) (H i) = algebraMap R K (aeval w (H i)) :=
    (w104209 _ _ _).symm
  have w691960 : w854558 (G s) yb (algebraMap R K (aeval w (H i)))⁻¹ :=
    (w775088 E s Λ).1 (fun l' => algebraMap R K (w l')) _ w711671
      ⟨1, H i, w002415 s, hH i, by rw [w169195]; exact hHK, by rw [w169195, mul_inv_cancel₀ hHK, map_one]⟩
  have w547712 : w854558 (G s) yb (1 : K) :=
    (w775088 E s Λ).1 (fun l' => algebraMap R K (w l')) _ w711671
      ⟨1, 1, w002415 s, w002415 s, by simp, by simp⟩
  set g' := G w991681 + G s + Fintype.card w013848 + s + 1 with hg'
  have w391614 : s ≤ G s := (Nat.le_add_right s 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))
  have w946226 : algebraMap R K (aeval w w271337) = ((G^[10] s)! : ℕ) * algebraMap R K (aeval w (H i)) := by
    simp [w271337]
  have w934207 : algebraMap R K (aeval w w271337) ≠ 0 := by
    rw [w946226]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') hHK
  have w118537 : ∀ p, aeval (fun l' => algebraMap R K (w l')) (w446829 p) =
      algebraMap R K (aeval w w271337) ^ (G^[30] s * r) * (minor p : K) := by
    intro p
    rw [← w104209, show algebraMap R K (aeval w (w446829 p)) =
      ((algebraMap R (v108557 K (D i)) (aeval w (w446829 p)) : v108557 K (D i)) : K) from rfl, ← w346771 p]
    rfl
  have w982931 : ∑ p, (c p : K) * (minor p : K) = 1 := by
    have := congrArg (fun z : w201531 (v108557 K (D i)) K => (z : K)) hc1
    simpa using this
  obtain ⟨w757149, a, w533442, w651969, -, w704869⟩ := w834792 E g' (Option Λ) w013848 Unit
    (w874826 (K := K) w (aeval w (H i))) (fun q => aeval (fun l' => algebraMap R K (w l')) (w446829 q.1))
    (fun _ => (1 : K))
    ⟨hτ.trans (by omega), by simp [Fintype.card_option]; omega, fun o => by
      cases o with
      | none => exact w968506 w691960 (by omega)
      | some l' => exact w968506 (w711671 l') (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun q => w968506 (w144868 q.1) (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun _ => w968506 w547712 (by omega)⟩ (by omega)
    ⟨fun p => ⟨(c p : K) * (algebraMap R K (aeval w w271337) ^ (G^[30] s * r))⁻¹,
      mul_mem (w204287 w _ hw w730030 (c p))
        (by rw [← inv_pow]; exact pow_mem (w159191 w _ w946226) _)⟩, fun _ => by
      simp only [w118537]
      rw [← w982931]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp⟩
  have w378092 : g' ≤ G^[51] s := by
    have L' := fun {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) => v119957 hG s hx hij
    have hs0 : s ≤ G^[0] s := le_rfl
    have w646646 : (G^[10] s)! ≤ G^[11] s := w974561 hG s le_rfl
    have w003901 : (G^[10] s)! + s ≤ G^[12] s := w877084 hG s w646646 (L' hs0 (by norm_num))
    have hA1 : G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s ≤ G^[32] s :=
      w877084 hG s (w475500 hG s le_rfl (L' w003901 (by norm_num)))
        (w466590 hG s (L' w646646 (by norm_num)) le_rfl)
    have hn2 : G^[20] s + 2 ≤ G^[21] s := w877084 hG s le_rfl (w607200 hG s (by norm_num))
    have hγ : Fintype.card (Fin (G^[20] s + 2) → ι) ≤ G^[22] s := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact w466590 hG s (L' (hι.trans hs0) (by norm_num)) hn2
    have w140668 : w045403 ≤ G^[43] s :=
      w877084 hG s (L' hA1 (by norm_num))
        (w877084 hG s (w877084 hG s (L' le_rfl (by norm_num)) le_rfl) (L' hγ (by norm_num)))
    have hβ : Fintype.card ι ^ G^[20] s ≤ G^[21] s := w466590 hG s (L' (hι.trans hs0) (by norm_num)) le_rfl
    have hr' : r ≤ G^[21] s := by omega
    have w484620 : w991681 ≤ G^[46] s :=
      w877084 hG s (w475500 hG s (L' hr' (by norm_num))
        (w877084 hG s w140668 (L' hr' (by norm_num)))) (L' hs0 (by norm_num))
    have w622283 : G w991681 ≤ G^[47] s := by
      rw [Function.iterate_succ_apply']
      exact hG.1 w484620
    have w567277 : G s ≤ G^[47] s := L' (by rw [Function.iterate_one]) (by norm_num)
    have hMI : Fintype.card w013848 ≤ G^[44] s := by
      simp only [w013848, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have w856366 : Fintype.card ν ^ g ≤ G^[1] s := w466590 hG s (hν.trans hs0) (hgs.trans hs0)
      have w977443 : g * L ≤ G^[41] s := w475500 hG s (L' (hgs.trans hs0) (by norm_num)) w068228
      have hcol : Fintype.card ν ^ g * (g * L) ≤ G^[42] s := w475500 hG s (L' w856366 (by norm_num)) w977443
      exact w475500 hG s (w466590 hG s (L' hβ (by norm_num)) (L' hr' (by norm_num)))
        (w466590 hG s hcol (L' hr' (by norm_num)))
    exact w877084 hG s (w877084 hG s (w877084 hG s (w877084 hG s w622283 w567277)
      (L' hMI (by norm_num))) (L' hs0 (by norm_num)))
      (L' (i := 1) (one_le_two.trans (w607200 hG s le_rfl)) (by norm_num))
  refine ⟨w757149, w533442, Nat.dvd_factorial w533442 (w651969.trans ?_), fun A _ x hx => ?_⟩
  · calc G g' ≤ G (G^[51] s) := hG.1 w378092
      _ = G^[52] s := (Function.iterate_succ_apply' G 51 s).symm
      _ ≤ G^[60] s := w496146 hG s (by norm_num)
  by_contra w264725
  have w579418 : ∀ p : w013848, x (minor p) = 0 := fun p => by
    by_contra hp
    exact w264725 ⟨p.1, w787899 x val p.1 p.2 hp⟩
  let w925080 : v108557 K (D i) := (N : v108557 K (D i)) *
    ⟨(algebraMap R K (D i))⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let w812121 : Option Λ → v108557 K (D i) := fun o => o.elim w925080 fun l' => algebraMap R (v108557 K (D i)) (w l')
  have hwB : (fun o => algebraMap (v108557 K (D i)) K (w812121 o)) = w874826 (K := K) w (aeval w (H i)) := by
    funext o
    cases o with
    | none =>
      change (N : K) * (algebraMap R K (D i))⁻¹ = (algebraMap R K (aeval w (H i)))⁻¹
      rw [w730030]
      field_simp
    | some l' => rfl
  have w052930 : (w757149 : v108557 K (D i)) = ∑ p : w013848, aeval w812121 (a p) *
      (algebraMap R (v108557 K (D i)) (aeval w w271337) ^ (G^[30] s * r) * minor p) := by
    apply FaithfulSMul.algebraMap_injective (v108557 K (D i)) K
    have := w704869 ()
    rw [mul_one] at this
    rw [map_natCast, map_sum, this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, w104209, hwB, w118537 p]
    rfl
  apply hx
  rw [← map_natCast x, w052930, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_mul, map_mul, w579418 p, mul_zero, mul_zero]

end w439130.w611278.w808686
