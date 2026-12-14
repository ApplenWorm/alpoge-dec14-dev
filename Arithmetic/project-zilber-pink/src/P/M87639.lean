import P.M42829
import P.M97268
import P.M92669
import P.M24192

set_option autoImplicit false
noncomputable section
namespace w837530.v821721.w391041
open Matrix Complex w581521 w175273 w174642.B w228282.w753698 w228282.LT.w605654
open w810138 (w300491 v460876 Lie w613553 w040329 w499241)
open w228282 (w982834 w496204 w228578 v708981 toC v015092)
open w299695 (E Le)
open w399838.B (w564385 w517247 w942054 w925012)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ}

theorem w230021 (h4 : w228282.w781981) {T : w300491 (g' + 0)} (h : T ∈ w982834 g' 0) : w228282.w779923 T = v708981 (w040329 T) := by
  have e : ∀ p : w613553 g', (w228282.w694113 g' 0).symm p = .inl p := fun p => (w228282.w694113 g' 0).symm_apply_eq.2 (by rcases p with p | p <;> rfl)
  rw [(h4 _ _ T h).2.2.1]
  ext p q
  change fromBlocks _ _ _ _ ((w228282.w694113 g' 0).symm p) ((w228282.w694113 g' 0).symm q) = _
  rw [e, e]
  rfl
theorem w029846 {ι : Type} {b : ℕ} {f : ι → ℚ} (h : ∀ i, w399838.w384056 b (f i)) :
    ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = b.factorial * f i ∧ |k i| ≤ (b.factorial * b : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)
theorem w764746 (w085240 : w399838.K.w061500) {b : ℕ} {q : ℚ} (h : w399838.w123946 b q) : w399838.w384056 b q := by
  obtain ⟨P, a, b', c, e⟩ := h
  obtain ⟨u, v⟩ := (w085240 b q ⟨P, a, b', c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  rw [Int.abs_eq_natAbs] at v
  exact ⟨Nat.cast_le.1 v, u⟩
variable {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲) (c : w174642.v748001 B.D.L B.D.y₀ (g' + 0) m)
def w902116 : Fin n ⊕ Fin m → v460876 ((g + g') + (r + 0)) ℚ :=
  Sum.elim (fun i => w496204 (e.ρ (Pi.single i 1)) (∑ k, e.α k i • c.ρ k)) fun k => w496204 0 (c.z k)
def w353116 (R : Type) [Field R] (x : w295602 n R) (w : w295602 m R) : v460876 ((g + g') + (r + 0)) R :=
  w496204 (∑ i, x i • (e.ρ (Pi.single i 1)).map (Rat.cast : ℚ → R)) (w258383 R c (e.α.map (Rat.cast : ℚ → R) *ᵥ x) + w982633 R c w)
theorem w062002 (R : Type) [Field R] [CharZero R] (v : Fin n ⊕ Fin m → R) :
    ∑ a, v a • (w902116 e c a).map (Rat.cast : ℚ → R) = w353116 e c R (v ∘ .inl) (v ∘ .inr) := w231635 fun p q => by
  simp only [w353116, Matrix.sum_apply, Matrix.smul_apply, map_apply, Fintype.sum_sum_type, w902116, Sum.elim_inl, Sum.elim_inr, w580255]
  rcases p with p | p <;> rcases q with q | q <;>
    simp [w698773, w232181, Matrix.sum_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem w542603 (x : w295602 n ℚ) (w : w295602 m ℚ) : w353116 e c ℚ x w = w496204 (e.ρ x) (w258383 ℚ c (e.α *ᵥ x) + w982633 ℚ c w) := by
  refine congrArg (w496204 · _) ?_
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul e.ρ _ _).symm
theorem w301428 {A} : A ∈ Submodule.span ℚ (Set.range (w902116 e c)) ↔ ∃ x w, A = w496204 (e.ρ x) (w258383 ℚ c (e.α *ᵥ x) + w982633 ℚ c w) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans ((w062002 e c ℚ v).trans (w542603 e c _ _))⟩,
    fun ⟨x, w, h⟩ => ⟨Sum.elim x w, ((w062002 e c ℚ (Sum.elim x w)).trans (w542603 e c x w)).trans h.symm⟩⟩
def v674267 : Lie ((g + g') + (r + 0)) := { Submodule.span ℚ (Set.range (w902116 e c)) with
  lie_mem' := fun {A A'} h h' => by
    obtain ⟨x, w, rfl⟩ := (w301428 e c).1 h
    obtain ⟨x', w', rfl⟩ := (w301428 e c).1 h'
    refine (w301428 e c).2 ⟨ad D.L ℚ x *ᵥ x', 0, ?_⟩
    rw [Ring.lie_def, w600590, w600590, w097241, w139012, map_zero, add_zero (w258383 ℚ c _), (e.w059037 x).2.2, mulVec_mulVec, mulVec_mulVec,
      (e.w059037 x).2.1] }
theorem w707413 {A} : A ∈ v015092 (v674267 e c) ↔ ∃ x w, A = w353116 e c ℂ x w := by
  have : v015092 (v674267 e c) = Submodule.span ℂ (Set.range fun a => toC (w902116 e c a)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨A, h, rfl⟩
      obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun a => v a, Matrix.ext fun p q => ?_⟩
      simp only [toC, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, Submodule.subset_span (s := Set.range (w902116 e c)) ⟨a, rfl⟩, rfl⟩
  rw [this, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans (w062002 e c ℂ v)⟩, fun ⟨x, w, h⟩ => ⟨Sum.elim x w, (w062002 e c ℂ _).trans h.symm⟩⟩
theorem v477196 (w285968 : w810138.w129794) : ∀ A ∈ v674267 e c, w228282.w155687 A := fun A h => by
  obtain ⟨x, w, rfl⟩ := (w301428 e c).1 h
  obtain ⟨a, t, b⟩ := (e.w059037 x).1
  exact ⟨w177391.2 ⟨a, w771417 c w285968 _ ((w512826 c _).2 ⟨_, _, rfl⟩)⟩, t, (w015647 t).2 ⟨b, fun j => j.elim0⟩⟩
theorem v115716 (w085240 : w399838.K.w061500) {R : ℕ} (s : w350125 e R) (z : w399838.w781627 c R) : w228282.w117227 (v674267 e c) (E 2 R) := by
  have b : w299695.w524132 R := s.2.2.1.1.1
  have p : 65536 ≤ R := b
  have l : R ≤ (R * R + R * R) ^ R := (show R ≤ R * R + R * R by nlinarith).trans (Nat.le_self_pow (by omega) _)
  have h0 : w399838.w384056 ((R * R + R * R) ^ R) 0 := ⟨Nat.zero_le _, le_trans (show 1 ≤ R by omega) l⟩
  have h : ∀ a u, w399838.w384056 ((R * R + R * R) ^ R) (w902116 e c a (Prod.fst u) u.2) := fun a ⟨u, v⟩ => by
    obtain ⟨u, rfl⟩ := (w950498 g r g' 0).surjective u
    obtain ⟨v, rfl⟩ := (w950498 g r g' 0).surjective v
    rcases a with i | k <;> simp only [w902116, Sum.elim_inl, Sum.elim_inr, w580255] <;> rcases u with u | u <;> rcases v with v | v
    exacts [w942054 (w764746 w085240 (s.2.2.2.2.1 i u v)) l, h0, h0, by
      rw [fromBlocks_apply₂₂, Matrix.sum_apply]
      exact w942054 (w517247 _ fun k => w564385 (w764746 w085240 (s.2.2.2.1 k i)) (z.2.2.1 k u v))
        (Nat.pow_le_pow_right (by nlinarith) (by simpa using s.2.2.1.1.2.1.1)), h0, h0, h0, w942054 (z.2.2.2 k u v) l]
  have A : ∀ {j}, Le j R R := Le.v570375 le_rfl
  have N := w299695.up (k := 2) (w299695.w938564 b (Le.mul (Le.v576702 (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A))
    (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A)))
  generalize (R * R + R * R) ^ R = b at h N
  refine ⟨1, fun _ => one_mulVec _, Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, hk⟩ := w029846 (h a)
  have f : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.factorial_ne_zero
  rw [← inv_smul_smul₀ f (w902116 e c a)]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(v674267 e c).smul_mem _ (Submodule.subset_span (s := Set.range (w902116 e c)) ⟨a, rfl⟩),
    of fun u v => k (u, v), fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 N), ?_⟩)
  have o : w810138.v886128 (1 : w810138.w467740 ((g + g') + (r + 0))).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1
theorem w531602 (x : w295602 B.D.n ℝ) : v708981 (c.v463679 x) = w258383 ℂ c ((2 : ℂ) • v337716 x) + w982633 ℂ c fun k => c.t k := Matrix.ext fun p q => by
  simp [w290572, v708981, v337716, w698773, w232181, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
variable {c} (h4 : w228282.w781981) {τ : w295602 B.D.n ℝ → w300491 (g' + 0)} (w384715 : w925012 c τ)
include h4 w384715
theorem v776099 {μ : w295602 n ℂ} (h : μ ∈ w175273.v202846 D μ₀) : w228578 (e.σ μ).1 (τ (e.σ μ).2) ∈ w982834 (g + g') (r + 0) ∧
    w228282.w779923 (w228578 (e.σ μ).1 (τ (e.σ μ).2)) = w353116 e c ℂ ((2 * I) • μ) fun k => c.t k := by
  obtain ⟨a1, a2, a3⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  obtain ⟨w747348, w583709⟩ := w384715 _ a1.2
  have t : τ (e.σ μ).2 ∈ w982834 g' 0 := ⟨w747348.1.1, w747348.1⟩
  have u := (w505129 _ _).2 ⟨a1.1, t⟩
  refine ⟨u, ?_⟩
  rw [w787954 h4 _ _ u, w230021 h4 t, w583709, w531602, a2, a3, w353116, mulVec_smul, smul_smul, Finset.smul_sum]
  exact congrArg (w496204 · _) (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)
theorem v570701 (l1 : w810138.v804937) (w715738 : w174642.w188430) {Y : w300491 ((g + g') + (r + 0))} (h : Y ∈ w982834 (g + g') (r + 0)) {μ : w295602 n ℂ} {w : w295602 m ℂ}
    (u : w228282.w779923 Y = w353116 e c ℂ ((2 * I) • μ) w) : μ ∈ w175273.v202846 D μ₀ ∧ w228578 (e.σ μ).1 (τ (e.σ μ).2) = Y := by
  obtain ⟨s, T, rfl⟩ := w683382 h4 h u
  obtain ⟨a1, a2⟩ := (w505129 _ _).1 h
  obtain ⟨w747348, w583709⟩ := w592851 ((w787954 h4 _ _ h).symm.trans u)
  have t : T ∈ w499241 (g' + 0) := a2.2
  rw [w230021 h4 a2] at w583709
  generalize hy : e.α.map (Rat.cast : ℚ → ℂ) *ᵥ (2 * I) • μ = y at w583709
  obtain ⟨x, x1, -, w838305⟩ := w715738 _ _ _ _ _ c B.D.mem T ⟨t, w040329 T, (w990276 c _).2 ⟨fun i => (y i).re, fun i => (w i).re,
    Matrix.ext fun p q => by simpa [v708981, w698773, w232181, Matrix.sum_apply] using congrArg re (congrFun₂ w583709 p q)⟩,
    (((l1 _).1 T t).2.2.2.2 _).2 rfl⟩
  rw [w838305, w531602] at w583709
  have c1 := w845838 c B.D.mem (w384556 c _) (w384556 c _) w583709
  rw [← hy, mulVec_smul, ← smul_smul] at c1
  obtain ⟨d1, d2⟩ := (e.pt μ (s, x)).2 ⟨⟨a1, x1⟩, smul_right_injective _ two_ne_zero c1, w747348.trans (by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm)⟩
  rw [← d2]
  exact ⟨d1, congrArg (w228578 s) ((l1 _).2.1 (w384715 x x1).1.1 t ((w384715 x x1).2.trans w838305.symm))⟩
omit h4 w384715

theorem w314165 (l1 : w810138.v804937) (w285968 : w810138.w129794) (h4 : w228282.w781981) (w715738 : w174642.w188430) (w085240 : w399838.K.w061500) : v549765 := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s z w384715 _ _ _ _
  have f := fun μ => v776099 (g' := g') (c := c) (μ := μ) e h4 w384715
  have k := fun μ h => (w707413 (g' := g') e c).2 ⟨_, _, (f μ h).2⟩
  have o := mem_connectedComponentIn h₀
  refine ⟨v674267 (g' := g') e c, ⟨(f _ o).1, v477196 e _ w285968, k _ o⟩, v115716 e _ w085240 s z, Set.ext fun Y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, w, u⟩ := (w707413 e _).1 ((Submodule.sub_mem_iff_left _ (k _ o)).1 h.2)
    rw [← smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero) x] at u
    exact ⟨_, v570701 (g' := g') (c := c) e h4 w384715 l1 w715738 h.1 u⟩
  · rintro ⟨μ, h, rfl⟩
    exact ⟨(f μ h).1, sub_mem (k μ h) (k _ o)⟩
end w837530.v821721.w391041
