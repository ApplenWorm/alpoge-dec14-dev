import P.M93339
import P.M81211

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w080701 (w702044)

theorem w095608 (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (i : Fin d) :
    w298893 K d r h i =
      rename (fun y => (y, i))
        (aeval (![X w439130.v896959.v574918.a, X w439130.v896959.v574918.c - X w439130.v896959.v574918.a]  :
          Fin 2 → MvPolynomial (w439130.v896959.v574918 r) K)
          h) := by
  rw [w298893, comp_aeval_apply]
  exact congrArg (fun f => aeval f h) (funext fun j => by fin_cases j <;> simp)

section w059736

variable {p : ℕ} {K : Type} [Field K] {r m : ℕ}

private def w871386 (K : Type) [Field K] (r : ℕ) : Fin 2 → MvPolynomial (w439130.v896959.v574918 r) K :=
  ![X w439130.v896959.v574918.v599770 ^ r * X w439130.v896959.v574918.v604374, X w439130.v896959.v574918.v641011 ^ r * X
      w439130.v896959.v574918.w277002]

private theorem w744804 (y : w439130.v896959.v574918 r) :
    w199037 p (w732678 r m) K (X y) = (w317477 p (w732678 r m) K y).coeff 0 ^ p ^ m := by
  rw [w199037, aeval_X, Nat.add_sub_cancel]

private theorem w523075 {ι S : Type} [CommRing S] [Algebra K S] (ζ : w300491 p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (w199037 p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (w317477 p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [w317477, WittVector.coeff_mk]
  rw [w199037, aeval_X, this, map_pow, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (w695311 (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem w018057 [Fact p.Prime] (h : MvPolynomial (Fin 2) K) :
    ev K (w158898 2 (m + 1)) (w921325 p K r m) (w199037 p (w158898 2 (m + 1)) K h) =
      w199037 p (w732678 r m) K (aeval (w871386 K r) h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, w523075]
  fin_cases i <;>
    simp only [w921325, w871386, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_pow, w744804,
      ← WittVector.constantCoeff_apply] <;>
    ring

private theorem w613268 [Fact p.Prime] (j : Fin 2) :
    w199037 p (w732678 r m) K ((![X w439130.v896959.v574918.a, X w439130.v896959.v574918.c - X w439130.v896959.v574918.a] :
            Fin 2 → MvPolynomial (w439130.v896959.v574918 r) K) j) ∈
      w271546 p (w732678 r m) K 1 1 := by
  have hj : ((![X w439130.v896959.v574918.a, X w439130.v896959.v574918.c - X w439130.v896959.v574918.a] : Fin 2 →
      MvPolynomial (w439130.v896959.v574918 r) K) j).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
  simpa using w811878 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem w443784 [Fact p.Prime] (j : Fin 2) :
    w199037 p (w732678 r m) K (w871386 K r j) ∈ w271546 p (w732678 r m) K 1 ((r : ℝ) + 1) := by
  have hj : (w871386 K r j).IsHomogeneous (1 * r + 1) := by
    fin_cases j <;> exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  simpa using w811878 (p := p) (fun _ => Nat.le_add_left 1 m) hj

private theorem w618990 [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (h : MvPolynomial (Fin 2) (w702044 p)) {δ : ℕ} (hh : h.totalDegree ≤ δ) :
    w199037 p (w732678 r m) _
              (aeval (![X w439130.v896959.v574918.a, X w439130.v896959.v574918.c - X w439130.v896959.v574918.a] : Fin 2 →
                  MvPolynomial (w439130.v896959.v574918 r) (w702044 p)) h) -
            w199037 p (w732678 r m) _ (aeval (w871386 (w702044 p) r) h) ∈
      w433691 p (w702044 p) r m k * w271546 p (w732678 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have e₀ : (![X w439130.v896959.v574918.a, X w439130.v896959.v574918.c - X w439130.v896959.v574918.a] 0 : MvPolynomial
      (w439130.v896959.v574918 r) (w702044 p)) - w871386 (w702044 p) r 0 =
      map (Int.castRingHom _) (w439130.v896959.rel r 2) := by
    simp [w439130.v896959.rel, w871386]
  have e₁ : (![X w439130.v896959.v574918.a, X w439130.v896959.v574918.c - X w439130.v896959.v574918.a] 1 : MvPolynomial
      (w439130.v896959.v574918 r) (w702044 p)) - w871386 (w702044 p) r 1 =
      map (Int.castRingHom _) (w439130.v896959.rel r 4) + map (Int.castRingHom _) (w439130.v896959.rel r 3) :=
          by
    simp [w439130.v896959.rel, w871386]
    ring
  rw [comp_aeval_apply, comp_aeval_apply]
  refine w755583 _ (by positivity) _ _
    (fun j => w282860 (w613268 j) (le_add_of_nonneg_left r.cast_nonneg))
    w443784 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) h δ hh <;>
    refine w665658 _ ?_ <;> rw [← map_sub]
  · rw [e₀]
    exact w016003 p r m k 2 hk
  · rw [e₁, map_add]
    exact add_mem (w016003 p r m k 4 hk)
      (w016003 p r m k 3 hk)

private theorem w251128 [Fact p.Prime] {Q : v129527 K (w732678 r m)}
    (τ : w439130.v896959.v574918 r → ℝ) (hτ : ∀ x, 0 ≤ τ x) {A B : ℝ}
    (h₁ : Q ∈ w271546 p (w732678 r m) K (w502878 {w439130.v896959.v574918.v604374}) A)
    (h₂ : Q ∈ w271546 p (w732678 r m) K (w502878 {w439130.v896959.v574918.w277002}) A)
    (h₃ : Q ∈ w271546 p (w732678 r m) K (w502878 {w439130.v896959.v574918.v599770}) B)
    (h₄ : Q ∈ w271546 p (w732678 r m) K (w502878 {w439130.v896959.v574918.v641011}) B)
    (h₅ : Q ∈ w271546 p (w732678 r m) K (w502878 ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002,
        w439130.v896959.v574918.v599770, w439130.v896959.v574918.v641011}ᶜ)) 0) :
    Q ∈ w271546 p (w732678 r m) K τ (τ w439130.v896959.v574918.v604374 * A + τ w439130.v896959.v574918.w277002 * A + τ
        w439130.v896959.v574918.v599770 * B + τ w439130.v896959.v574918.v641011 * B) := by
  set S := ∑ y, τ y
  have hS : 0 ≤ S := Finset.sum_nonneg fun y _ => hτ y
  set w : w439130.v896959.v574918 r → ℝ :=
      fun x => τ w439130.v896959.v574918.v604374 * w502878 {w439130.v896959.v574918.v604374} x + τ w439130.v896959.v574918.w277002 * w502878 {w439130.v896959.v574918.w277002} x +
    τ w439130.v896959.v574918.v599770 * w502878 {w439130.v896959.v574918.v599770} x + τ w439130.v896959.v574918.v641011 * w502878 {w439130.v896959.v574918.v641011}
        x + S * w502878 {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002, w439130.v896959.v574918.v599770, w439130.v896959.v574918.v641011}ᶜ x
    with hw
  have hle : ∀ x, τ x ≤ w x := by
    intro x
    by_cases h : x ∈ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002, w439130.v896959.v574918.v599770,
        w439130.v896959.v574918.v641011} : Finset (w439130.v896959.v574918 r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [hw, w502878]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      have hx : τ x ≤ S := Finset.single_le_sum (fun y _ => hτ y) (Finset.mem_univ x)
      simpa [hw, w502878, h₁, h₂, h₃, h₄] using hx
  refine w606670.2 fun a ha => (w946431 hle a).trans ?_
  have e : v957260 p w a = τ w439130.v896959.v574918.v604374 * v957260 p (w502878 {w439130.v896959.v574918.v604374}) a + τ
      w439130.v896959.v574918.w277002 * v957260 p (w502878 {w439130.v896959.v574918.w277002}) a +
      τ w439130.v896959.v574918.v599770 * v957260 p (w502878 {w439130.v896959.v574918.v599770}) a + τ w439130.v896959.v574918.v641011 * v957260 p (w502878
          {w439130.v896959.v574918.v641011}) a +
      S * v957260 p (w502878 ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002, w439130.v896959.v574918.v599770,
          w439130.v896959.v574918.v641011}ᶜ)) a := by
    simp only [hw, w412098, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left (w606670.1 h₁ a ha) (hτ w439130.v896959.v574918.v604374),
    mul_le_mul_of_nonneg_left (w606670.1 h₂ a ha) (hτ w439130.v896959.v574918.w277002),
    mul_le_mul_of_nonneg_left (w606670.1 h₃ a ha) (hτ w439130.v896959.v574918.v599770),
    mul_le_mul_of_nonneg_left (w606670.1 h₄ a ha) (hτ w439130.v896959.v574918.v641011),
    mul_le_mul_of_nonneg_left (w606670.1 h₅ a ha) hS]

private theorem w615156 [Fact p.Prime] (j : Fin 2) :
    w548559.w265716 (w100584 p (w732678 r m) (w702044 p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (w921325 p (w702044 p) r m j) := by
  have hu (y : w439130.v896959.v574918 r) : w548559.w265716 (w100584 p (w732678 r m) (w702044 p) (m + 1) Finset.univ) 1 m
      (w317477 p (w732678 r m) (w702044 p) y) :=
    (w278581 Finset.univ y m).v712382 (by simp)
  fin_cases j
  · exact (((hu w439130.v896959.v574918.v599770).pow r).mul (hu w439130.v896959.v574918.v604374)).v712382 (by push_cast; ring)
  · exact (((hu w439130.v896959.v574918.v641011).pow r).mul (hu w439130.v896959.v574918.w277002)).v712382 (by push_cast; ring)

private theorem w927655 [Fact p.Prime] {s l k : ℕ} (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : w420626 r s l m ≤ k) (τ : w439130.v896959.v574918 r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : v129527 (w702044 p) (w158898 2 (m + 1))}
    (hx : x ∈ w693388 p (w702044 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (w702044 p) (w158898 2 (m + 1)) (w921325 p _ r m) x ∈
      Submodule.span (w702044 p) (w444281 p r s l m k τ) *
        w271546 p (w732678 r m) _ 1 (2 * w685544 r s l m + ((r : ℝ) + 1) * δ) := by
  suffices w693388 p (w702044 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (w702044 p) (w444281 p r s l m k τ) *
        w271546 p (w732678 r m) _ 1 (2 * w685544 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (w702044 p) (w158898 2 (m + 1)) (w921325 p _ r m)).toLinearMap from this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, A, hA, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
  obtain ⟨w300491, hE, h₁, h₂, h₃, h₄, h₅⟩ := w746216 p r s l m P hr hl hp hP
  have w795580 : (r + 1) * (2 * w439130.v896959.w355979 m * (l + s)) ≤ w420626 r s l m :=
    Nat.mul_le_mul_right _ (by have := Nat.le_self_pow (by norm_num : 4 ≠ 0) r; omega)
  have w462405 : w300491 ∈ w444281 p r s l m k τ :=
    ⟨w031943 p r s l m k P w300491 hr hl hp hk hP hE,
      w282860 (w503740 p r s l m w300491 hr hl h₁ h₂ h₃ h₄ h₅).1
        (by exact_mod_cast w795580),
      w251128 τ hτ h₁ h₂ h₃ h₄ h₅⟩
  have hX (y : w439130.v896959.v574918 r) : w426601 p (w702044 p) r m y ∈ w271546 p (w732678 r m) (w702044 p) 1 1 :=
      by
    unfold w426601
    simpa using w811878 (p := p) (fun _ => Nat.le_add_left 1 m)
      (isHomogeneous_X (w702044 p) y)
  have w397073 := w270500.w435199 (fun _ => le_rfl) (w615156 (r := r)) hA
  rw [hE, mul_assoc, mul_left_comm]
  refine Submodule.mul_mem_mul (Submodule.subset_span w462405)
    (w282860 (w294710 (w539713 (w294710 (hX _) (hX _)) _) w397073) (le_of_eq ?_))
  push_cast
  ring

end w059736

theorem w244708 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    w199037 p (w732678 r m) K (aeval (![X w439130.v896959.v574918.a, X w439130.v896959.v574918.c - X
            w439130.v896959.v574918.a] : Fin 2 → MvPolynomial (w439130.v896959.v574918 r) K)
            h) ∈
      w271546 p (w732678 r m) K 1 δ := by
  rw [comp_aeval_apply]
  simpa using w206469 zero_le_one _ w613268 h δ hh

theorem w221173 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : w420626 r s l m ≤ k) (τ : w439130.v896959.v574918 r → ℝ)
    (hτ : ∀ x, 0 ≤ τ x) (h : MvPolynomial (Fin 2) (w702044 p)) (δ : ℕ) (hh : h.totalDegree ≤ δ)
    (w632393 : w199037 p _ (w702044 p) h ∈ w693388 p (w702044 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    w199037 p (w732678 r m) _
            (aeval (![X w439130.v896959.v574918.a, X w439130.v896959.v574918.c - X w439130.v896959.v574918.a] : Fin 2 →
                MvPolynomial (w439130.v896959.v574918 r) (w702044 p)) h) ∈
      Submodule.span _ (w444281 p r s l m k τ) *
          w271546 p (w732678 r m) _ 1 (2 * w685544 r s l m + ((r : ℝ) + 1) * δ) ⊔
        w433691 p _ r m k * w271546 p (w732678 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  have hk₁ : 1 ≤ k := le_trans (Nat.mul_pos (by positivity) (Nat.mul_pos
    (by unfold w439130.v896959.w355979; positivity) (by omega))) hk
  have hE := w927655 hr hl hp hk τ hτ δ w632393
  rw [w018057] at hE
  have hsum := add_mem (Submodule.mem_sup_right (w618990 hk₁ h hh))
    (Submodule.mem_sup_left hE)
  rwa [sub_add_cancel] at hsum

end w403962.w278415
