import P.M64048
import P.M69557

noncomputable section
namespace w439130.v240138
open Polynomial CategoryTheory AlgebraicGeometry w285463
open scoped Classical Polynomial.Bivariate

namespace w290410

section
variable {F : Type} [Field F] {C C' : Subring F} {x x' : F}

theorem v231634 (h : w883243 C x) (h' : w883243 C x') : w883243 C (x * x') :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem w457840 (h : w883243 C x) : w883243 C x⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem v212005 (h : w883243 C x) (n : ℕ) : w883243 C (x ^ n) :=
  ⟨pow_ne_zero _ h.1, pow_mem h.2.1 _, by rw [← inv_pow]; exact pow_mem h.2.2 _⟩

theorem w505663 (h : w883243 C x) (le : C ≤ C') : w883243 C' x := ⟨h.1, le h.2.1, le h.2.2⟩

theorem w092585 (h : w883243 C (x * x')) (a : x ∈ C) (a' : x' ∈ C) : w883243 C x' := by
  have := mul_ne_zero_iff.1 h.1
  refine ⟨this.2, a', ?_⟩
  have e : x'⁻¹ = x * (x * x')⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ this.1]
  rw [e]
  exact mul_mem a h.2.2

variable (M : w667230 F) {y : M.X} {f : M.X.functionField}

theorem v674953 : f ∈ w461946 y ↔ M.ι f ∈ M.v129527 y :=
  ⟨fun h => ⟨f, h, rfl⟩, fun ⟨_, h, e⟩ => M.ι.injective e ▸ h⟩

theorem w626910 : w784698 y f ↔ w883243 (M.v129527 y) (M.ι f) := by
  rw [w784698, w883243, v674953 M, v674953 M, map_inv₀, _root_.map_ne_zero]

theorem v066753 {ι : Type} (s : Finset ι) (w : ι → F) (h : ∀ i ∈ s, w i ∈ M.v129527 y) (e : ∑ i ∈ s, w i = 1) :
    ∃ i ∈ s, w883243 (M.v129527 y) (w i) := by
  have : ∀ i, ∃ a : M.X.presheaf.stalk y, i ∈ s → M.ι (algebraMap _ _ a) = w i := fun i => by
    by_cases hi : i ∈ s
    · obtain ⟨_, ⟨a, rfl⟩, e⟩ := h i hi
      exact ⟨a, fun _ => e⟩
    · exact ⟨0, fun t => (hi t).elim⟩
  choose a ha using this
  have e' : ∑ i ∈ s, a i = 1 := v861911.w592527.v109856 y (M.ι.injective (by
    rw [map_sum, map_sum, map_one, map_one, ← e]
    exact Finset.sum_congr rfl ha))
  obtain ⟨i, hi, u⟩ := IsLocalRing.exists_of_isUnit_sum (e' ▸ isUnit_one : IsUnit (∑ i ∈ s, a i))
  exact ⟨i, hi, ha i hi ▸ (w626910 M).1 ((v861911.w592527.w207089 _).2 u)⟩

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → w563048.V.v921748 K L} {d : Derivation K L L}
  {k : ℕ} {A : v420879 Q d k}

theorem w510790 (c : w289150 K L m) {C : Subring L} (p : K[X][Y]) (h : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (hφ : c.φ ∈ C) (hz : c.z ∈ C) : c.val p ∈ C := by
  rw [w289150.val, p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem hz _)
  rw [Algebra.smul_def]
  exact mul_mem (h i j) (pow_mem hφ _)

theorem v863220 (Δ : w194980 K L m) {R : Subring K} {x : L} (h : w130144 R Δ.e x) (b : Bool) :
    x / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (w394308 (ha i)) (w551681 ⟨i, rfl⟩)

theorem clear (Δ : w194980 K L m) {R : Subring K} {b : Bool} (h : w130144 R Δ.e (Δ.u b)) (h0 : Δ.u b ≠ 0) {β : L}
    (hβ : β ∈ Δ.ring R b) : ∃ N : ℕ, ∀ b', β * (Δ.u b / Δ.u b') ^ N ∈ Δ.ring R b' := by
  have t := v863220 Δ h
  induction hβ using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact w394308 ha⟩
    · exact ⟨1, fun b' => by rw [pow_one, div_mul_div_cancel₀ h0]; exact w551681 ⟨i, rfl⟩⟩
  | zero => exact ⟨0, fun b' => by rw [zero_mul]; exact zero_mem _⟩
  | one => exact ⟨0, fun b' => by rw [pow_zero, mul_one]; exact one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert add_mem (mul_mem (hn b') (pow_mem (t b') n')) (mul_mem (hn' b') (pow_mem (t b') n)) using 1
    ring
  | neg x _ hx => exact hx.imp fun n hn b' => by rw [neg_mul]; exact neg_mem (hn b')
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    refine ⟨n + n', fun b' => ?_⟩
    convert mul_mem (hn b') (hn' b') using 1
    ring

variable (S : v506607 A) {l : L} {g : S.X.X → S.X.X.functionField} (hg : S.v005351 l g fun c => c.v222264 Q d)
  {j : Fin A.n} (hj : j ∈ A.J)

include hj in
theorem w427022 {b : Bool} {y : S.X.X} : y ∈ S.U j b ↔ (A.Δ j).ring (v449027 A.ρ j) b ≤ S.X.v129527 y :=
  ((S.w667821 j hj).2.1 b).2.2.2 y

include hj in
theorem w975820 {y : S.X.X} (h : S.π y ∈ S.V j) : ∃ b, y ∈ S.U j b := by
  have : y ∈ S.π ⁻¹ᵁ S.V j := h
  rw [(S.w667821 j hj).2.2] at this
  exact (TopologicalSpace.Opens.mem_sup.1 this).elim (fun t => ⟨_, t⟩) fun t => ⟨_, t⟩

include hg hj

theorem w891976 {b : Bool} {y : S.X.X} (hy : y ∈ S.U j b) :
    w883243 (S.X.v129527 y) ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k) ∧ l ≠ 0 ∧ S.X.ι (g y) ≠ 0 ∧ (A.Δ j).u b ≠ 0 := by
  have le := (w427022 S hj).1 hy
  have G := A.good j hj
  obtain ⟨β, hβ, e⟩ := G.cover b
  have w573381 : ∀ c ∈ (A.Δ j).w961102 b, c.φ ∈ S.X.v129527 y ∧ c.z ∈ S.X.v129527 y ∧ c.val c.h ∈ S.X.v129527 y := fun c hc => by
    obtain ⟨e1, gc, hz, -⟩ := G.w667821 b c hc
    have hφ : c.φ ∈ S.X.v129527 y := e1 ▸ le (G.mem b).2
    exact ⟨hφ, le hz, w510790 c _ (fun i i' => le (w394308 (gc.coeff i i').2)) hφ (le hz)⟩
  obtain ⟨c, hc, u⟩ := v066753 S.X _ _ (fun c hc => mul_mem (le (hβ c)) (w573381 c hc).2.2) e
  have u' := w092585 u (le (hβ c)) (w573381 c hc).2.2
  have lc : c.ring (v449027 A.ρ j) ≤ S.X.v129527 y := w199476.2 ⟨fun a ha => le (w394308 ha), by
    rintro _ (rfl | rfl | rfl)
    exacts [(w573381 c hc).1, (w573381 c hc).2.1, u'.2.2]⟩
  have u1 := hg j hj b c hc y lc
  have w780697 := w505663 (G.w667821 b c hc).2.2.2.2 lc
  have n1 := div_ne_zero_iff.1 u1.1
  have w570428 := mul_ne_zero_iff.1 n1.1
  refine ⟨?_, w570428.1, w570428.2, (div_ne_zero_iff.1 w780697.1).1⟩
  convert v231634 w780697 (w457840 (v212005 u1 k)) using 1
  rw [div_pow, inv_div, div_mul_div_cancel₀ (pow_ne_zero _ n1.2)]

theorem w465556 (b : Bool) : ∃ w, S.X.ι w = (A.Δ j).u b / l ^ k := by
  obtain ⟨⟨-, ⟨w, -, e⟩, -⟩, -, n, -⟩ := w891976 S hg hj ((S.w667821 j hj).2.1 b).2.1
  refine ⟨w * g (genericPoint _) ^ k, ?_⟩
  rw [map_mul, map_pow, e, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ n)]

omit hj

theorem w649625 (hk : 0 < k) : w440953 S.π g := by
  intro O y hO
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := w975820 S hj hV
  obtain ⟨hU, hη, hA, -⟩ := (S.w667821 j hj).2.1 b
  obtain ⟨a, w654381, w680947⟩ := hU.exists_basicOpen_le ⟨y, hO⟩ hy
  obtain ⟨w, hw⟩ := w465556 S hg hj b
  let β : S.X.X.functionField := S.X.X.presheaf.germ _ _ hη a
  have hβ : S.X.ι β ∈ (A.Δ j).ring (v449027 A.ρ j) b := by
    have : S.X.ι β ∈ S.X.ι '' v124024 (S.U j b) := ⟨_, ⟨hη, a, rfl⟩, rfl⟩
    rwa [hA] at this
  have key : ∀ z ∈ S.U j b, w883243 (S.X.v129527 z) (S.X.ι β) ↔ z ∈ S.X.X.basicOpen a := fun z hz => by
    rw [← w626910, Scheme.mem_basicOpen _ a z hz, ← v861911.w592527.w207089,
      v861911.w592527.w663342 hz hη]
  have hu := ((A.good j hj).mem b).1
  obtain ⟨N, hN⟩ := clear _ hu (w891976 S hg hj hy).2.2.2 hβ
  have e : ∀ z, S.X.ι (β * w ^ (N + 1) / g z ^ (k * (N + 1))) =
      ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β := fun z => by
    rw [map_div₀, map_mul, map_pow, map_pow, hw, pow_mul, mul_div_assoc, ← div_pow, div_div, ← mul_pow, mul_comm]
  refine ⟨k * (N + 1), by positivity, S.V j, β * w ^ (N + 1), hV, ?_, fun z hz => ?_⟩
  · rw [w626910, e]
    exact v231634 (v212005 (w891976 S hg hj hy).1 _) ((key y hy).2 w680947)
  obtain ⟨b', hz⟩ := w975820 S hj hz
  obtain ⟨u, -, -, n⟩ := w891976 S hg hj hz
  have le := (w427022 S hj).1 hz
  have e' : ((A.Δ j).u b / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * S.X.ι β =
      ((A.Δ j).u b' / (l * S.X.ι (g z)) ^ k) ^ (N + 1) * (S.X.ι β * ((A.Δ j).u b / (A.Δ j).u b') ^ N) *
        ((A.Δ j).u b / (A.Δ j).u b') := by
    rw [← div_mul_div_cancel₀ n (a := (A.Δ j).u b) (c := (l * S.X.ι (g z)) ^ k), mul_pow]
    generalize (A.Δ j).u b / (A.Δ j).u b' = t
    generalize (A.Δ j).u b' / (l * S.X.ι (g z)) ^ k = t'
    ring
  have m1 := mul_mem (pow_mem u.2.1 (N + 1)) (le (hN b'))
  have w066881 := le (v863220 _ hu b')
  rw [v674953, w626910, e]
  refine ⟨e' ▸ mul_mem m1 w066881, fun hs => ?_⟩
  have w951289 := w092585 (e' ▸ hs) m1 w066881
  have w965372 : z ∈ S.U j b := (w427022 S hj).2 (w199476.2 ⟨fun a ha => le (w394308 ha), by
    rintro _ ⟨i, rfl⟩
    have := mul_mem (le (w551681 ⟨i, rfl⟩)) w951289.2.2
    rwa [inv_div, div_mul_div_cancel₀ n] at this⟩)
  exact w654381 ((key z w965372).1 (w092585 hs (pow_mem (w891976 S hg hj w965372).1.2.1 _) ((w427022 S hj).1 w965372 hβ)))

theorem v863302 : ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), v381033 g s r k := by
  obtain ⟨j₀, h₀, -⟩ := S.cover (S.π (genericPoint _))
  have r₀ : algebraMap K L (A.r j₀) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j₀ h₀).2
  choose w hw using fun x : A.J × Bool => w465556 S hg x.1.2 x.2
  have : ∀ x : A.J × Bool, ∃ r, S.X.ι r = algebraMap K L (A.r x.1) / algebraMap K L (A.r j₀) := fun x => by
    obtain ⟨r, -, e⟩ := (w427022 S h₀).1 ((S.w667821 j₀ h₀).2.1 false).2.1 (w394308 (A.glue j₀ h₀ _ x.1.2).1)
    exact ⟨r, e.trans (map_div₀ _ _ _)⟩
  choose r hr using this
  let τ := (Fintype.equivFin (A.J × Bool)).symm
  refine ⟨_, _, fun i => r (τ i) * w (τ i), fun i => r (τ i), fun y => ?_⟩
  obtain ⟨j, hj, hV⟩ := S.cover (S.π y)
  obtain ⟨b, hy⟩ := w975820 S hj hV
  obtain ⟨u, n1, w570428, w074350⟩ := w891976 S hg hj hy
  have le := (w427022 S hj).1 hy
  have rj : algebraMap K L (A.r j) ≠ 0 := (_root_.map_ne_zero _).2 (A.ne j hj).2
  let x : A.J × Bool := (⟨j, hj⟩, b)
  have e1 : ∀ x', S.X.ι ((r x * w x)⁻¹ * (r x' * w x')) = ((A.r x'.1 / A.r j) • (A.Δ x'.1).u x'.2) / (A.Δ j).u b := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, Algebra.smul_def, map_div₀, x]
    field_simp
  have e2 : ∀ x', S.X.ι ((r x * w x)⁻¹ * g y ^ k * r x') =
      ((A.Δ j).u b / (l * S.X.ι (g y)) ^ k)⁻¹ * algebraMap K L (A.r x'.1 / A.r j) := by
    intro x'
    simp only [map_mul, map_inv₀, hr, hw, map_pow, map_div₀, x, mul_pow]
    field_simp
  refine ⟨(r x * w x)⁻¹, ⟨fun i => ?_, τ.symm x, ?_⟩, fun i => ?_, τ.symm x, ?_⟩
  · rw [v674953, e1]
    exact le (v863220 _ ((A.glue j hj _ (τ i).1.2).2.2 _) b)
  · rw [w626910, e1, τ.apply_symm_apply, div_self (A.ne j hj).2, one_smul, div_self w074350]
    exact ⟨one_ne_zero, one_mem _, by rw [inv_one]; exact one_mem _⟩
  · rw [v674953, e2]
    exact mul_mem u.2.2 (le (w394308 (A.glue j hj _ (τ i).1.2).1))
  · rw [w626910, e2, τ.apply_symm_apply, div_self (A.ne j hj).2, map_one, mul_one]
    exact w457840 u

end w290410

theorem w454388 (_h : w424373) : w341165 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hk _ _ hg =>
  ⟨w290410.w649625 S hg hk, w290410.v863302 S hg⟩

end w439130.v240138
