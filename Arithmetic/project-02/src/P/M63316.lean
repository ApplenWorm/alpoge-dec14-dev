import P.M90605
import P.M46707
import P.M94796

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial w387988.w430892 w439130.V.w618655

namespace w902828

variable {K : w186652} {A : w864268 K} {r m : ℕ} {c : A.w874488 (r + 1)}
  {ρ : Fin m → MvPolynomial (Fin (r + 1)) K} {ω : w473788 ρ} {G₁ : ω.w606158}
  {f : Additive (A.v294081 (algebraMap K v864631)) ≃+ G₁.v294081 v864631}

theorem w968506 {τ L : Type} [CommRing L] {a a' : ℕ} {y : τ → L} {x : L} (h : a ≤ a')
    (hx : w854558 a y x) : w854558 a' y x := by
  obtain ⟨H, hH, hb, w000881⟩ := hx
  exact ⟨H, hH, w838756.w586498 h hb, w000881⟩

theorem w687779 (hf : ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x) {a a' : ℕ} (ha : a ≤ a')
    {H : AddSubgroup (G₁.v294081 v864631)} (hH : G₁.w635951 a H) :
    c.w635951 a' (w827606.v576004 f H) := by
  obtain ⟨L, _, _, _, _, δ, o, b, T, hδ, hbo, hind, hsize, hmem⟩ := hH
  refine ⟨L, inferInstance, inferInstance, o, b, T, hbo, hind, fun l => w968506 ha (hsize l),
    fun P y hy => ?_⟩
  rw [w827606.w901920, hmem]
  have hP := (hf P y).2 hy
  refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => ?_
  rw [w838756.w321208 hδ hq, w838756.w321208 hP hq]

theorem w660725 {κ : Type} {σ : κ → MvPolynomial (Fin (r + 1)) K} (hσ : v178736 σ)
    (hf : ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x) {P : A.v294081 (algebraMap K v864631)}
    {x : Fin (r + 1) → v864631} (hx : c.w806029 P x) : (f (.ofMul P)).w662836 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => by
    obtain ⟨e, he⟩ := hσ i
    exact w838756.w321208 ((hf P x).2 hx) he

end w902828

open w902828 w838756 in
theorem w115483 : w902828 := by
  intro w290048 presentation w634787 G G' w513829 resize w112022 g K _ θ A r c hc κ σ hσ w619246 F _ w345919 P x n z hPx w507174
    hn hz
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, w270241, w947525, hgen, hf⟩ :=
    v028541 w290048 presentation w634787 resize hc
  letI : Algebra K F := (IntermediateField.inclusion w345919).toRingHom.toAlgebra
  haveI : IsScalarTower K F v864631 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have w408410 : (f (.ofMul P)).w662836 σ := (w660725 hσ hf hPx).2 w507174
  have w683593 : (n • f (.ofMul P)).v753664 fun l => algebraMap F v864631 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F'', _, y, hsize, hQ, hPQ, hcos, w795580, w774704⟩ :=
    w112022 (G g) K θ r (Fin m) κ ρ hρ ω G₁ span closed hΛ w270241 (w281304 (v190449 w513829 g) w947525) L o ζ
      hgen σ hσ (fun i => w587752 (v190449 w513829 g) (w619246 i)) F v864631 (f (.ofMul P)) n z w408410 hn w683593
  have hrank : finrank ℚ F * finrank F F'' = finrank ℚ (F''.restrictScalars ℚ) := Module.finrank_mul_finrank ℚ F F''
  refine ⟨w827606.v576004 f H, (f.symm Q).toMul, F''.restrictScalars ℚ, ‹NumberField F''›, y,
    w687779 hf (w074352 w513829 g _) hsize, fun t ht => F''.algebraMap_mem ⟨t, ht⟩,
    (hf _ _).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hQ), ?_, fun b hb w hw => ?_, ?_, ?_⟩
  · rw [w827606.w901920, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, AddEquiv.apply_symm_apply,
      neg_add_eq_sub]
    exact hPQ
  · have h1 := hcos _ ((w827606.w901920 f H b).1 hb)
    rw [← AddEquiv.apply_symm_apply f Q, ← map_add, ← ofMul_toMul (f.symm Q), ← ofMul_mul] at h1
    exact (w660725 hσ hf hw).1 h1
  · rw [← hrank]
    exact (Nat.mul_le_mul_left _ w795580).trans (w546054 w513829 g _)
  · refine w774704.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w074352 w513829 g _) ?_)
    linarith [w439130.V.v878938.w441119 F]

end w630365
