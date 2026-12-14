import P.M08226

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma w543882 (hS : v748001.w800262) (a b : ℝ) :
    w714333 p K n x a * w714333 p K n x b ≤ w714333 p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma w653778 (hS : v748001.w800262) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * w714333 p K n x a) (hz : z ∈ w714333 p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * w714333 p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((w543882 hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma w356307 {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem w841717 : v748001.w800262 → w966617 → w331467 →
    w596013 → w442952 := by
  intro hS w351038 hBe w132871 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk hQ w736504 hδ
    ht hx w573381 hu hxs w336925 w285542 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have w181343 : w705243 p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, w736504, hδ, ht, hx, w573381, hu, hxs, w336925⟩
  obtain ⟨M, hsum, hidx, hw, w619423⟩ := w351038 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w w181343 hu₁
  have w800715 := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 w181343 hu₁ w285542
  have w796801 := w132871 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 w181343 hu₁ w800715
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have w624311 : N + δ ≤ k + 1 := by omega
  have w054873 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have w244328 : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    w356307 (by omega) (by norm_num) (by norm_num)
  have w640576 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    w356307 (by omega) (by norm_num) (by norm_num)
  have w755456 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    w356307 (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases w513829 : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := w800715 J w513829
    have h2 := hw J I (N + δ) w624311
    rw [mul_left_comm]
    exact w653778 hS h1 h2 (by exact_mod_cast w244328)
  · push_neg at w513829
    have h1 := w796801 J (lt_of_le_of_lt hJI hI)
    have h2 := w619423 J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (w653778 hS ha h2 (by exact_mod_cast w755456))
      (w653778 hS hb h3 (by exact_mod_cast w640576))

end w439130.w078010
