import P.M81994
import P.M88561

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.v074069
open Matrix w581521 w581521.L w175273.S
open w810138 (v460876 w238469)
open w228282 (v602622 w601501 low w819929 w772616 w599178)
variable {n g r : ℕ} {𝔲 : w228282.Sub r} {D : w194980 n} {ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ} {K K' : Type} [Field K] [CharZero K] [Field K']
  [CharZero K'] {c c' : K} {a a' : v460876 g K} {v v' : w772616 g r K} {S S' : w599178 r K} {x y : w295602 n K}

theorem w545415 (x : w295602 n K) : v857391 ρ K x = ∑ i, x i • w246276 K (ρ (Pi.single i 1)) := rfl
theorem w051339 (x : w295602 n ℚ) : v857391 ρ ℚ x = ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact (w545415 x).trans (Finset.sum_congr rfl fun i _ => (ρ.map_smul _ _).symm)
theorem w175095 (φ : K →ₗ[ℚ] ℚ) (x : w295602 n K) : (v857391 ρ K x).map φ = ρ (φ ∘ x) := by
  rw [← w051339, w545415, w545415]
  exact (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun _ _ => w000817 φ _ _)
theorem w543474 (f : K →+* K') (x : w295602 n K) : (v857391 ρ K x).map f = v857391 ρ K' (f ∘ x) := by ext; simp [w545415, w246276, Matrix.sum_apply]
theorem w304101 (x : w295602 n ℚ) : v857391 ρ K (v508012 K x) = w246276 K (ρ x) := (w543474 (Rat.castHom K) x).symm.trans (by rw [w051339]; rfl)
theorem w195765 {G : ℕ} {A : v460876 G K} : w238469 A ↔ ∀ φ : K →ₗ[ℚ] ℚ, w238469 (A.map φ) := by
  have e : ∀ φ : K →ₗ[ℚ] ℚ, (Aᵀ * J (Fin G) K + J (Fin G) K * A).map φ = (A.map φ)ᵀ * J (Fin G) ℚ + J (Fin G) ℚ * A.map φ := fun φ => by
    rw [Matrix.map_add _ φ.map_add, show J (Fin G) K = w246276 K (J (Fin G) ℚ) from (w551462 (Rat.castHom K)).symm, w222755, w565251]; rfl
  exact ⟨fun h φ => (e φ).symm.trans (by rw [h, Matrix.map_zero _ φ.map_zero]),
    fun h => w577332 fun φ => (e φ).trans ((h φ).trans (Matrix.map_zero _ φ.map_zero).symm)⟩
theorem w728920 {G : ℕ} : w238469 (0 : v460876 G K) := by simp [w238469]
theorem w199592 (i j) : v602622 c a v S (w228282.w694113 g r (.inr (.inl i))) (w228282.w694113 g r (.inr (.inr j))) = S i j := by simp [v602622, w228282.w683382]
variable (M : w819929)
include M
theorem w108492 : v602622 c a v S = v602622 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' := ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.1
theorem w761812 : w228282.w769232 (v602622 c a v S) = a := ((M g r).1 K c c 0 a a v v S S).2.2.1
theorem w659188 : v602622 c a v S + v602622 c' a' v' S' = v602622 (c + c') (a + a') (v + v') (S + S') := by
  simpa using ((M g r).1 K c c' 1 a a' v v' S S').1
theorem w315849 : v602622 (0 : K) (0 : v460876 g K) (0 : w772616 g r K) 0 = 0 := by simpa using w659188 (c := (0 : K)) (c' := 0) (a := (0 : v460876 g K)) (a' := 0) (v := (0 : w772616 g r K)) (v' := 0) (S := 0) (S' := 0) M
theorem w651891 (t : K) : t • v602622 c a v S = v602622 (t * c) (t • a) (t • v) (t • S) := by
  simpa [w315849 M] using ((M g r).1 K 0 c t 0 a 0 v 0 S).1
theorem w891512 : -v602622 c a v S = v602622 (-c) (-a) (-v) (-S) := by simpa using w651891 (c := c) (a := a) (v := v) (S := S) M (-1)
namespace w497977
variable (P : w497977 𝔲 D ρ)
include P
omit M in
theorem w555403 : Function.Injective (v857391 ρ K) := (injective_iff_map_eq_zero _).2 fun x h => w967535 fun φ =>
  P.inj (by rw [← w175095, h, Matrix.map_zero _ φ.map_zero, map_zero])
theorem ex (x : w295602 n K) : ∃ c a v S, w238469 a ∧ S.IsSymm ∧ v857391 ρ K x = v602622 c a v S := by
  choose t ht using fun i => ((P.w370625 _).2 ⟨Pi.single i 1, rfl⟩).2
  refine ⟨-∑ i, x i * t i, ((M g r).2.1 K _ _).1 ⟨w195765.2 fun φ => w175095 φ x ▸ ((P.w370625 _).2 ⟨_, rfl⟩).1, fun j => ?_⟩⟩
  have : ∀ i, w246276 K (ρ (Pi.single i 1)) *ᵥ low K g j = (t i : K) • low K g j := fun i => funext fun p => by
    have := congrArg (Rat.cast : ℚ → K) (congrFun (ht i j) p)
    by_cases e : p = .inl (Fin.natAdd g j) <;> simpa [low, w246276, e, -Rat.cast_inj] using this
  rw [w545415, sum_mulVec, neg_neg, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, this, smul_smul]
theorem w069986 (c : K) (h : w238469 a) (v : w772616 g r K) (h' : S.IsSymm) : ∃ x, v857391 ρ K x = v602622 c a v S := by
  obtain ⟨p, q⟩ := ((M g r).2.1 K _ c).2 ⟨a, v, S, h, h', rfl⟩
  generalize v602622 c a v S = A at p q
  obtain ⟨Λ, l⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inj)
  refine ⟨∑ i, ∑ j, A i j • v508012 K (Λ (single i j 1)), w577332 fun φ => ?_⟩
  obtain ⟨x, e⟩ := (P.w370625 (A.map φ)).1 ⟨w195765.1 p φ, φ (-c), fun j => funext fun i => by
    have := congrArg φ (congrFun (q j) i)
    by_cases e : i = .inl (Fin.natAdd g j) <;> simpa [low, e] using this⟩
  rw [w175095, ← e, ← show Λ (ρ x) = x from LinearMap.congr_fun l x, e, matrix_eq_sum_single (A.map φ)]
  refine congrArg ρ (funext fun k => ?_)
  simp only [map_sum, Function.comp, Finset.sum_apply, Pi.smul_apply, v508012, smul_eq_mul, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, ← mul_one (φ _), ← smul_eq_mul (φ _), ← smul_single, map_smul]; simp [mul_comm]
omit M in
theorem w743970 (x y : w295602 n K) : v857391 ρ K (ad D.L K x *ᵥ y) = v857391 ρ K x * v857391 ρ K y - v857391 ρ K y * v857391 ρ K x := by
  have : ∀ u, v857391 ρ K (ad D.L K (v508012 K u) *ᵥ y) = v857391 ρ K (v508012 K u) * v857391 ρ K y - v857391 ρ K y * v857391 ρ K (v508012 K u) := fun u =>
    w577332 fun φ => by
      rw [w175095, Matrix.map_sub _ φ.map_sub, w304101, w222755, w565251, w175095, ← P.w059037, ← w783970]
      exact congrArg (fun A => ρ (φ ∘ (A *ᵥ y))) (w600122 (Rat.castHom K) u).symm
  rw [show x = ∑ i, x i • v508012 K (Pi.single i 1) from funext fun j => by simp [v508012, Pi.single_apply, apply_ite (Rat.cast : ℚ → K)]]
  simp only [w963047, w758509, sum_mulVec, smul_mulVec, map_sum, map_smul, this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
theorem v657442 (e : v857391 ρ K x = v602622 c a v S) : w238469 a ∧ S.IsSymm := by
  obtain ⟨_, _, _, _, p, q, e'⟩ := P.ex M x
  obtain ⟨-, rfl, -, rfl⟩ := (w108492 M).1 (e.symm.trans e')
  exact ⟨p, q⟩
theorem w252014 (e : v857391 ρ K x = v602622 c a v S) (e' : v857391 ρ K y = v602622 c' a' v' S') : v857391 ρ K (ad D.L K x *ᵥ y) =
    v602622 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (w601501 v v' + (2 * c') • S - (2 * c) • S') := by
  rw [P.w743970, e, e', ((M g r).1 K _ _ 0 _ _ _ _ _ _).2.2.2.2 (P.v657442 M e).1 (P.v657442 M e').1]
theorem w641249 : v857391 ρ K (v508012 K D.w) = v602622 (-1) 0 0 0 := by
  rw [w304101, P.w, w228282.v599993, w891512 M]
  exact (w728194 (Rat.castHom K) _ _ _ _).trans (by simp)
theorem v509008 {k : ℕ} (e : v857391 ρ K x = v602622 c a v S) :
    x ∈ G D K k ↔ (r = 0 ∨ 0 = k * c) ∧ 0 = (k : K) • a ∧ v = (k : K) • v ∧ (2 : K) • S = (k : K) • S := by
  rw [w306240, ← P.w555403.eq_iff, W, P.w252014 M (P.w641249 M) e, map_smul, e, w651891 M, w108492 M]; simp [w601501]
theorem w586492 : x ∈ G D K 0 ↔ ∃ c a, v857391 ρ K x = v602622 c a 0 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨rfl, rfl⟩ : v = 0 ∧ S = 0 := by simpa using (P.v509008 M e).1 h
    exact ⟨c, a, e⟩,
  fun ⟨_, _, e⟩ => (P.v509008 M e).2 (by simp)⟩
theorem v321794 : x ∈ G D K 1 ↔ ∃ v, v857391 ρ K x = v602622 0 0 v 0 := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    exact ⟨v, e.trans ((w108492 M).2 (by simpa [two_smul, eq_comm] using (P.v509008 M e).1 h))⟩,
  fun ⟨_, e⟩ => (P.v509008 M e).2 (by simp)⟩
theorem v113116 : x ∈ G D K 2 ↔ ∃ S, v857391 ρ K x = v602622 0 0 0 S := ⟨fun h => by
    obtain ⟨c, a, v, S, -, -, e⟩ := P.ex M x
    obtain ⟨p, q, t, -⟩ := (P.v509008 M e).1 h
    exact ⟨S, e.trans ((w108492 M).2 ⟨by simpa using p, by simpa using q.symm, by simpa [two_smul] using t, rfl⟩)⟩,
  fun ⟨_, e⟩ => (P.v509008 M e).2 (by simp)⟩
end w497977
theorem w910061 : w748115 := fun _ _ _ _ _ _ P _ _ _ => ⟨P.w555403, fun _ => ⟨fun ⟨x, e⟩ => e ▸ P.ex M x, fun ⟨c, _, v, _, p, q, e⟩ => e ▸ P.w069986 M c p v q⟩,
  P.w743970, fun _ => P.w586492 M, fun _ => P.v321794 M, fun _ => P.v113116 M⟩
end w175273.v074069
