module
public import P.M60411

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

private theorem w414466 {R K σ : Type} [CommRing R] [CommRing K]
    [Algebra R K] {x : σ → Kˣ} {c : σ} {v : K} (w573381 : v ∈ w709580 R x c) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ H : MvPolynomial σ R,
      H.IsHomogeneous N ∧ aeval (fun a => (x a : K)) H = (x c : K) ^ N * v := by
  induction w573381 using Algebra.adjoin_induction with
  | mem v w573381 =>
    obtain ⟨a, rfl⟩ := w573381
    refine ⟨1, fun N hN => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    refine ⟨X a * X c ^ k, (isHomogeneous_X R a).mul (isHomogeneous_X_pow c k), ?_⟩
    have h := (x c).mul_inv
    simp only [map_mul, map_pow, aeval_X, Units.val_mul]
    linear_combination (-((x a : K) * (x c : K) ^ k)) * h
  | algebraMap r =>
    refine ⟨0, fun N _ => ⟨C r * X c ^ N, isHomogeneous_C_mul_X_pow r c N, ?_⟩⟩
    rw [map_mul, map_pow, aeval_X, aeval_C, mul_comm]
  | add u w _ _ hu hw =>
    obtain ⟨N₁, h₁⟩ := hu
    obtain ⟨N₂, h₂⟩ := hw
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    obtain ⟨H₁, hH₁, e₁⟩ := h₁ N (le_of_max_le_left hN)
    obtain ⟨H₂, hH₂, e₂⟩ := h₂ N (le_of_max_le_right hN)
    exact ⟨H₁ + H₂, hH₁.add hH₂, by rw [map_add, e₁, e₂, mul_add]⟩
  | mul u w _ _ hu hw =>
    obtain ⟨N₁, h₁⟩ := hu
    obtain ⟨N₂, h₂⟩ := hw
    refine ⟨N₁ + N₂, fun N hN => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    obtain ⟨H₁, hH₁, e₁⟩ := h₁ N₁ le_rfl
    obtain ⟨H₂, hH₂, e₂⟩ := h₂ (N₂ + k) (Nat.le_add_right _ _)
    refine ⟨H₁ * H₂, by simpa only [add_assoc] using hH₁.mul hH₂, ?_⟩
    rw [map_mul, e₁, e₂]
    ring

private theorem w235245 {R A C : Type} [CommRing R] [CommRing A] [Algebra R A]
    [LinearOrder C] (t : C → A) (J : Finset C) :
    v100749.w540970 (fun c => LinearMap.mulLeft R (t c)) J =
      LinearMap.mulLeft R (((J.sort (· ≤ ·)).map t).prod) := by
  rw [v100749.w540970]
  induction J.sort (· ≤ ·) with
  | nil => simp [Module.End.one_eq_id]
  | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]

theorem w848324 : w247953 := by
  classical
  intro R K ι _ _ _ _ _ _ 𝔞 x m hx hV z hz
  choose N₀ hN₀ using fun c => w414466 (hz c)
  set N := ∑ c, N₀ c
  have hG : ∀ c, ∃ H : MvPolynomial ι R,
      H.IsHomogeneous (m + N) ∧ aeval (fun a => (x a : K)) H = (x c : K) ^ N * z := by
    intro c
    obtain ⟨H, hH, e⟩ := hN₀ c (m + N)
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
        (Nat.le_add_left _ _))
    refine ⟨H, hH, e.trans ?_⟩
    have h : ((x c : K) * ((x c)⁻¹ : Kˣ)) ^ m = 1 := by rw [Units.mul_inv, one_pow]
    linear_combination ((x c : K) ^ N * z) * h
  choose G w941003 w860779 using hG
  let ev : MvPolynomial ι R ⧸ 𝔞 →+* K :=
    Ideal.Quotient.lift 𝔞 (aeval fun a => (x a : K)).toRingHom hx.aeval_eq_zero
  have w454389 (p : MvPolynomial ι R) : ev (Ideal.Quotient.mk 𝔞 p) = aeval (fun a => (x a : K)) p :=
    Ideal.Quotient.lift_mk _ _ _
  let w120822 : Finset ι → MvPolynomial ι R := fun I => ∑ a ∈ I, G a
  have w655619 (I : Finset ι) : (w120822 I).IsHomogeneous (m + N) :=
    IsHomogeneous.sum _ _ _ fun a _ => w941003 a
  have hmem : ∀ I : Finset ι, I.card = 1 → Ideal.Quotient.mk 𝔞 (w120822 I) ∈
      LinearMap.range ((Ideal.Quotient.mkₐ R 𝔞).toLinearMap ∘ₗ
        (homogeneousSubmodule ι R (m + 1 * N)).subtype) :=
    fun I _ => ⟨⟨w120822 I, by rw [one_mul, mem_homogeneousSubmodule]; exact w655619 I⟩, rfl⟩
  let y : ι → Module.End R (MvPolynomial ι R ⧸ 𝔞) :=
    fun c => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X c))
  let w017187 : Finset ι → MvPolynomial ι R := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * w120822 (J.erase j))
  have w764983 (J : Finset ι) :
      v100749.w587209 y N (fun I => Ideal.Quotient.mk 𝔞 (w120822 I)) J =
        Ideal.Quotient.mk 𝔞 (w017187 J) := by
    simp [y, w017187, v100749.w587209, LinearMap.pow_mulLeft, map_sum]
  have w286148 (a b : ι) (hab : a < b) : aeval (fun a => (x a : K)) (w017187 {a, b}) = 0 := by
    simp [w017187, w120822, Finset.sum_pair hab.ne, w860779, Finset.filter_insert,
      Finset.filter_singleton, hab, hab.not_gt, hab.ne, hab.ne']
    ring
  have w812574 (J : Finset ι) (w513829 : J.card = 1 + 1) : ∃ N', (v100749.w540970 y J ^ N')
      (v100749.w587209 y N (fun I => Ideal.Quotient.mk 𝔞 (w120822 I)) J) = 0 := by
    have hF : (w017187 J).IsHomogeneous (N + (m + N)) := IsHomogeneous.sum _ _ _ fun j _ =>
      (mem_homogeneousSubmodule _ _).1 (zsmul_mem ((mem_homogeneousSubmodule _ _).2
        ((isHomogeneous_X_pow j N).mul (w655619 _))) _)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 w513829
    have hF0 : aeval (fun a => (x a : K)) (w017187 {a, b}) = 0 := by
      rcases hab.lt_or_gt with h | h
      · exact w286148 a b h
      · rw [Finset.pair_comm]
        exact w286148 b a h
    obtain ⟨k, hk⟩ := hx.w649057 _ _ hF hF0 a
    refine ⟨k, ?_⟩
    obtain ⟨u, hu⟩ := List.dvd_prod (List.mem_map_of_mem (f := fun c => Ideal.Quotient.mk 𝔞 (X c))
      ((Finset.mem_sort (r := (· ≤ ·))).2 (Finset.mem_insert_self a {b})))
    rw [w764983, w235245, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, hu, mul_pow,
      mul_right_comm, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hk, zero_mul]
  obtain ⟨N', b, hb, w322550⟩ := hV N (fun I => Ideal.Quotient.mk 𝔞 (w120822 I)) hmem w812574
  obtain ⟨⟨G₀, hG₀⟩, e₀⟩ := hb ∅ (by simp)
  have e : Ideal.Quotient.mk 𝔞 G₀ = b ∅ := e₀
  obtain ⟨a⟩ := ‹Nonempty ι›
  have key : (x a : K) ^ N' * ((x a : K) ^ N * z) =
      (x a : K) ^ (N + N') * aeval (fun a => (x a : K)) G₀ := by
    simpa [w235245, v100749.w587209, LinearMap.pow_mulLeft, ← e, w454389, w120822, w860779,
      Finset.filter_singleton] using congrArg ev (w322550 {a} (Finset.card_singleton a))
  refine ⟨G₀, by simpa [mem_homogeneousSubmodule] using hG₀, ?_⟩
  exact ((x a).isUnit.pow (N + N')).mul_left_cancel (by rw [← key]; ring)

end w439130.w611278.v160468
