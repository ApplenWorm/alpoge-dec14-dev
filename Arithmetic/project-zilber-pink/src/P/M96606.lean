import P.M21365

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace w047994

theorem w043921 {D : ℕ} {B : v460876 g ℤ} (h : w217070 D B 0) : ∃ B' : v460876 g ℤ, B = (D : ℤ) • B' := by
  choose z hz using h
  exact ⟨Matrix.of z, by ext i j; simpa using hz i j⟩
theorem w747918 {D N : ℕ} (hD : 0 < D) {A B : v460876 g ℤ} (h : w217070 (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    w217070 N A B := fun i j => by
  have := h i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 hD.ne') this
theorem w075692 (D : ℕ) (A : v460876 g ℤ) : w217070 D ((D : ℤ) • A) 0 := fun i j => by
  rw [sub_zero, Matrix.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
theorem w310276 {N : ℕ} {u v : v460876 g ℤ} (h : w217070 N (v * u) 1) : w217070 N (u * v) 1 := by
  rw [w343131, map_mul, map_one] at *
  exact mul_eq_one_comm.1 h
theorem w258714 {D N : ℕ} (hD : 0 < D) {u₁ w188269 v A C : v460876 g ℤ} (w573381 : w217070 D (u₁ * v) 1)
    (h : w217070 (D * N) (w188269 * ((D : ℤ) • A)) (C * u₁)) : ∃ B, C = (D : ℤ) • B ∧ w217070 N (w188269 * A) (B * u₁) := by
  have a := w904567 (w628060 (Dvd.intro N rfl) h) (w696348 D v)
  have b := w904567 (w696348 D C) w573381
  rw [mul_one, ← mul_assoc] at b
  rw [mul_smul_comm, smul_mul_assoc] at a
  obtain ⟨B, rfl⟩ := w043921 (w944662 (w828437 b) (w944662 (w828437 a) (w075692 _ _)))
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact ⟨B, rfl, w747918 hD h⟩
theorem w805287 {u₁ w188269 : ℕ → v460876 g ℤ} (c₁ : ∀ N N', 0 < N' → N ∣ N' → w217070 N (u₁ N) (u₁ N'))
    (c₂ : ∀ N N', 0 < N' → N ∣ N' → w217070 N (w188269 N) (w188269 N')) (i₁ : ∀ N, 0 < N → ∃ v, w217070 N (u₁ N * v) 1)
    {A : v460876 g ℤ} {β : v460876 g ℚ} (h : w502244 u₁ w188269 (v886128 A) β) :
    ∃ B, v886128 B = β ∧ ∀ N, 0 < N → w217070 N (w188269 N * A) (B * u₁ N) := by
  obtain ⟨D, A', C, hD, eA, w164545, c⟩ := h
  obtain rfl : A' = (D : ℤ) • A := w423111 (by rw [eA, w475960, Int.cast_natCast])
  have k : ∀ N, 0 < N → ∃ B, v886128 B = β ∧ w217070 N (w188269 N * A) (B * u₁ N) := fun N hN => by
    have p := Nat.mul_pos hD hN
    obtain ⟨v, w573381⟩ := i₁ _ p
    obtain ⟨B, rfl, hB⟩ := w258714 hD (w628060 (Dvd.intro N rfl) w573381) (c _ p)
    rw [w475960, Int.cast_natCast] at w164545
    exact ⟨B, smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') w164545,
      w944662 (w904567 (c₂ N _ p (Dvd.intro_left D rfl)) (w696348 _ _))
        (w944662 hB (w904567 (w696348 _ _) (w828437 (c₁ N _ p (Dvd.intro_left D rfl)))))⟩
  obtain ⟨B, hB, -⟩ := k 1 one_pos
  refine ⟨B, hB, fun N hN => ?_⟩
  obtain ⟨B', hB', h⟩ := k N hN
  rwa [w423111 (hB.trans hB'.symm)]

theorem v130047 (h2 : v972529) (g2 : w353010) (w731638 : w035968) : v458626 := by
  have w894045 : ∀ g σ (u u' : ℕ → v460876 g ℤ) N, 0 < N → w217070 N (u N * u' N) 1 → ∀ x x', w202300 σ u N x x' →
      w202300 σ.symm u' N x' x := by
    rintro g σ u u' N hN c x x' ⟨v, mv, w321856⟩
    obtain ⟨v', w998745, w605449⟩ := (w731638 g σ x x' v mv).1
    refine ⟨v', w998745, ?_⟩
    have a := w904567 (w696348 N (v' N)) (w944662 (w904567 w321856 (w696348 N (u' N))) c)
    have b := w904567 (w605449 N hN) (w696348 N (u' N))
    rw [mul_one, ← mul_assoc] at a
    rw [one_mul] at b
    exact w944662 (w828437 a) b
  intro g σ τ τ' u mk
  obtain ⟨u', mk', c⟩ := (w731638 g σ τ τ' u mk).1
  refine ⟨⟨u', mk', fun N hN => ⟨c N hN, w310276 (c N hN), fun x x' =>
    ⟨w894045 g σ u u' N hN (w310276 (c N hN)) x x', w894045 g σ.symm u' u N hN (c N hN) x' x⟩⟩⟩, fun γ τ'' u'' m => ?_⟩
  rw [w411693 h2] at m
  obtain ⟨β, hβ, w265582, e⟩ := g2 g σ τ τ' τ'' u u'' _ ((h2 g).2.1 γ).1 mk m
  obtain ⟨B, rfl, hB⟩ := w805287 mk.w555095 m.w555095 (fun N hN => ⟨u' N, w310276 (c N hN)⟩) w265582
  have j : v886128 (J (Fin g) ℤ) = J (Fin g) ℚ := v690283 (Int.castRingHom ℚ)
  refine ⟨⟨B, SymplecticGroup.mem_iff.2 (w423111 ?_)⟩, by rw [w411693 h2]; exact e, hB⟩
  rw [w231131, w231131, j]
  exact SymplecticGroup.mem_iff.1 hβ

theorem w510272 : w223325 := by
  intro κ κ' _ _ L
  classical
  let f : (κ → ℚ) →ₗ[ℚ] κ' → ℚ := (L.map (Int.cast : ℤ → ℚ)).mulVecLin
  obtain ⟨s₁, h₁⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s₂, h₂⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hs : ∀ x, f (s₁ (s₂ (f x))) = f x := fun x => by
    have a : s₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun h₂ (f.rangeRestrict x)
    rw [a]; exact congrArg Subtype.val (LinearMap.congr_fun h₁ (f.rangeRestrict x))
  have cf : ∀ x : κ → ℤ, f (fun j => x j) = fun i => (((L *ᵥ x) i : ℤ) : ℚ) := fun x => by
    funext i; simp [f, Matrix.mulVec, dotProduct]
  obtain ⟨D, hD, r, hr⟩ := w004446 fun p : κ × κ' => s₁ (s₂ (Pi.single p.2 1)) p.1
  refine ⟨D, hD, fun N x hx => ?_⟩
  choose w hw using hx
  refine ⟨fun j => x j - N * ∑ i, r (j, i) * w i, ?_, fun j => by simp⟩
  have e : f (fun j => x j) = ∑ i, ((N : ℚ) * w i * D) • Pi.single i 1 := by
    rw [cf]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw i]
    push_cast; ring
  have e' : (fun j => ((x j - N * ∑ i, r (j, i) * w i : ℤ) : ℚ)) = (fun j => (x j : ℚ)) - s₁ (s₂ (f fun j => x j)) := by
    funext j
    rw [e, map_sum, map_sum, Pi.sub_apply, Finset.sum_apply]
    push_cast
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← hr]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have z := cf fun j => x j - N * ∑ i, r (j, i) * w i
  rw [e', map_sub, hs, sub_self] at z
  funext i
  exact Int.cast_eq_zero.1 (congrFun z i).symm

theorem w006813 {U : Submodule ℚ (v460876 g ℚ)} {N : ℕ} {u v A B : v460876 g ℤ} (w573381 : w217070 N (u * v) 1)
    (hB : v886128 B ∈ U) (c : w217070 N (u * A) (B * u)) :
    ∃ Z : v460876 g ℤ, ((1 : ℕ) : ℚ) • LinearMap.id (R := ℚ) (v886128 (u * A * v)) - (N : ℚ) • v886128 Z ∈ U := by
  have b := w904567 (w696348 N B) w573381
  rw [mul_one, ← mul_assoc] at b
  obtain ⟨Z, w512847⟩ := w017108 (w944662 (w904567 c (w696348 N v)) b)
  exact ⟨Z, by rw [Nat.cast_one, one_smul, LinearMap.id_apply, w512847]; exact hB⟩
theorem v037707 {u : ℕ → v460876 g ℤ} (w555095 : ∀ N N', 0 < N' → N ∣ N' → w217070 N (u N) (u N')) {N N' : ℕ} (p : 0 < N')
    (d : N ∣ N') {v A C : v460876 g ℤ} (w573381 : w217070 N' (u N' * v) 1) (c : w217070 N (u N' * A * v) C) :
    w217070 N (u N * A) (C * u N) := by
  have a := w904567 (w904567 (w828437 (w555095 N _ p d)) (w696348 N A)) (w628060 d (w310276 w573381))
  rw [mul_one, ← mul_assoc] at a
  exact w944662 (w828437 a) (w904567 c (w828437 (w555095 N _ p d)))
theorem w020790 {U : Submodule ℚ (v460876 g ℚ)} {A : v460876 g ℚ}
    (h : ∀ N : ℕ, 0 < N → ∃ Z : v460876 g ℤ, A - (N : ℚ) • v886128 Z ∈ U) : A ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun l hl => ?_
  obtain ⟨F, hF, r, hr⟩ := w648475 l
  have k : ∀ N : ℕ, 0 < N → ∃ z : ℤ, (F : ℚ) * l A = N * z := fun N hN => by
    obtain ⟨Z, w512847⟩ := h N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ w512847
    rw [map_sub, map_smul, smul_eq_mul] at z
    exact ⟨_, by rw [← hr Z]; linear_combination (F : ℚ) * z⟩
  obtain ⟨z, hz⟩ := k 1 one_pos
  obtain ⟨w, hw⟩ := k (z.natAbs + 1) (by omega)
  have : z = ((z.natAbs + 1 : ℕ) : ℤ) * w := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_natCast, ← hw, hz, Nat.cast_one, one_mul])
  have z0 : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨w, this⟩ (by simp only [Int.natAbs_natCast]; omega)
  rw [z0, Int.cast_zero, mul_zero] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hF.ne')

def w887997 (τ : w300491 g) : Submodule ℚ (v460876 g ℚ) where
  carrier := {A | w040329 τ * toR A = toR A * w040329 τ}
  add_mem' := fun {A B} a b => by
    have : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_add, add_mul, a, b]
  zero_mem' := by
    have : toR (0 : v460876 g ℚ) = 0 := by ext i j; simp [toR]
    simp [this]
  smul_mem' := fun c A a => by
    have : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_smul_comm, smul_mul_assoc, a]

theorem w858088 (w731638 : w035968) (c0 : v458626) (w510272 : w223325) : w600746 := by
  rintro g σ τ τ' u mk ⟨-, t, st, ht⟩
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have w265582 : ∀ A : v460876 g ℤ, v886128 A ∈ w887997 τ → ∃ B, v886128 B ∈ w887997 τ' ∧ ∀ N, 0 < N → w217070 N (u N * A * u' N) B := by
    intro A hA
    obtain ⟨φ, l, hφ⟩ := (w731638 g σ τ τ' u mk).2 _ hA
    obtain ⟨B, rfl, hB⟩ := w805287 mk.w555095 mk.w555095 (w020860 c0 mk) l
    refine ⟨B, hφ, fun N hN => ?_⟩
    have b := w904567 (w696348 N B) (hu' N hN).2.1
    rw [mul_one, ← mul_assoc] at b
    exact w944662 (w904567 (hB N hN) (w696348 _ _)) b
  have w287225 : ∀ {D : ℕ} {A : v460876 g ℚ} {T : v460876 g ℤ}, v886128 T = (D : ℚ) • A → w238469 A → w238469 T := fun {D A T} e h => by
    have : w798515 g (v886128 T) = 0 := by rw [e, map_smul, show w798515 g A = 0 from h, smul_zero]
    exact w894666.1 this
  obtain ⟨D, hD, T, eT⟩ := v817523 t
  obtain ⟨T', -, w908345⟩ := w265582 T (eT ▸ (w887997 τ).smul_mem _ (ht t st rfl))
  refine ⟨mk.tgt, v886128 T', ?_, fun A w975141 w929975 => ?_⟩
  · refine w020790 (U := ⊥) (A := w798515 g (v886128 T')) fun N hN => ?_
    have := w881726 (w343131.1 (w908345 N hN) ▸ w145598 mk hN (hu' N hN).2.1 (w287225 eT st))
    rwa [Nat.cast_one, one_smul] at this
  · obtain ⟨E, hE, A₀, eA⟩ := v817523 A
    have w308423 : A₀ * T' = T' * A₀ := w423111 (by rw [w231131, w231131, eA, mul_smul_comm, smul_mul_assoc, w929975])
    obtain ⟨F, hF, h⟩ := w305471 w510272 {(w798515 g, ⊥), (w059037 (v886128 T), ⊥)} (fun K => u' K * A₀ * u K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => w881726 (w145598 mk' hK (hu' K hK).1 (w287225 eA w975141))⟩
      · refine ⟨1, one_pos, fun K hK => ?_⟩
        have : w217070 K (u' K * A₀ * u K * T - T * (u' K * A₀ * u K)) 0 := by
          have e1 := w343131.1 (w908345 K hK)
          have e2 := w343131.1 (hu' K hK).1
          have w694113 := congrArg (fun z => w293067 K (u' K) * w293067 K z * w293067 K (u K)) w308423
          rw [w343131]
          simp only [map_mul, map_one, map_sub, map_zero] at *
          have w033666 : ∀ z, w293067 K (u' K) * (w293067 K (u K) * z) = z := fun z => by rw [← mul_assoc, e2, one_mul]
          simp only [← e1, mul_assoc, e2, w033666, mul_one] at w694113
          simp only [mul_assoc, w694113, sub_self]
        obtain ⟨Z, w512847⟩ := w017108 this
        refine ⟨Z, ?_⟩
        rw [w660840, w231131 _ T, w231131 T] at w512847
        rw [Nat.cast_one, one_smul, w476304, w512847, Submodule.mem_bot]
        ext i j; simp [v886128])
    refine w913620 (U := w887997 τ') hE (eA ▸ w020790 fun N hN => ?_)
    obtain ⟨B, hB, w010438⟩ := h N hN
    have w747348 : w238469 (v886128 B) := hB _ (Or.inl rfl)
    have w583709 : w059037 (v886128 T) (v886128 B) = 0 := hB _ (Or.inr rfl)
    rw [w476304, eT, mul_smul_comm, smul_mul_assoc, ← smul_sub] at w583709
    obtain ⟨B', hB', w187691⟩ := w265582 B (ht _ w747348 (sub_eq_zero.1
      ((smul_eq_zero.1 w583709).resolve_left (Nat.cast_ne_zero.2 hD.ne'))))
    have a := w904567 (w696348 N (u N)) (v037707 mk'.w555095 (Nat.mul_pos hF hN) (Dvd.intro_left F rfl)
      (hu' _ (Nat.mul_pos hF hN)).1 w010438)
    have b := w904567 (hu' N hN).2.1 (w696348 N A₀)
    rw [← mul_assoc, ← mul_assoc] at a
    rw [one_mul] at b
    obtain ⟨Z, w512847⟩ := w017108 (w944662 (w828437 b) (w944662 a (w187691 N hN)))
    exact ⟨Z, w512847 ▸ hB'⟩

end w047994
end w810138
