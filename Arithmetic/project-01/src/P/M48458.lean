module
public import P.M06901

public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem w290861 (P : w126505 B ν g y) (hy : ∀ a, y a ≠ 0) (E : Fin g → ν)
    (i : Fin g) {f : K} (hf : f ∈ w208618 B y) : P.field E i f ∈ w208618 B y := by
  unfold w208618 at *
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hx
    exact w550644 B y c (P.w597762 hy E i (w834210 y a c))
  | algebraMap r => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hz) (mul_mem hz' hx)

private def w292330 (P : w126505 B ν g y) : Derivation B (w208618 B y) (Fin g → K) where
  toFun t j := P.deriv j t
  map_add' a b := by ext j; simp
  map_smul' r a := by ext j; simp
  map_one_eq_zero' := by ext j; simp
  leibniz' a b := by ext j; simp [Subalgebra.smul_def]

private theorem w197695 (P : w126505 B ν g y) (t : w208618 B y) :
    w292330 P t = fun j => P.deriv j t :=
  rfl

private abbrev w689550 (P : w126505 B ν g y) : Ω[w208618 B y⁄B] →ₗ[w208618 B y] Fin g → K :=
  (w292330 P).liftKaehlerDifferential

private theorem w232681 (P : w126505 B ν g y) (t : w208618 B y) :
    w689550 P (KaehlerDifferential.D B (w208618 B y) t) = fun j => P.deriv j t :=
  (w292330 P).liftKaehlerDifferential_comp_D t

private theorem w104379 (P : w126505 B ν g y) (hP : w137135 P) :
    Function.Injective (w689550 P) := by
  refine (injective_iff_map_eq_zero _).mpr fun ω hω => ?_
  have hmem : ω ∈ Submodule.span (w208618 B y) (Set.range (KaehlerDifferential.D B (w208618 B y))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  obtain ⟨n, u, v, rfl⟩ := Submodule.mem_span_set'.mp hmem
  choose w hw using fun i => (v i).2
  simp only [← hw] at hω ⊢
  refine hP n u w fun j => ?_
  have h := congrFun hω j
  simpa [map_sum, w232681, w197695, Subalgebra.smul_def] using h


private theorem w966203 (P : w126505 B ν g y) {c : ι} {x : Fin g → K}
    (hx : x ∈ Submodule.span (w667821 B y c) (Set.range fun a j => P.deriv j (y a / y c))) :
    ∃ (m : ℕ) (u v : Fin m → w208618 B y),
      (∀ i, (u i : K) ∈ w667821 B y c ∧ (v i : K) ∈ w667821 B y c) ∧
        w689550 P (∑ i, u i • KaehlerDifferential.D B (w208618 B y) (v i)) = x := by
  obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.mp hx
  choose a ha using fun i => (w i).2
  refine ⟨n, fun i => ⟨f i, w550644 B y c (f i).2⟩,
    fun i => ⟨y (a i) / y c, w106943 B y (a i) c⟩,
    fun i => ⟨(f i).2, w834210 y (a i) c⟩, ?_⟩
  rw [← hw]
  ext j
  simp [map_sum, w197695, Subalgebra.smul_def, ← ha]

private theorem w999894 (P : w126505 B ν g y) (E : Fin g → ν) (f : K)
    (j : Fin g) :
    ∑ i, P.field E i f * P.w526046 (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
  have h := congrFun (P.w666782 E fun j => P.deriv j f) j
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [w126505.field]

private theorem w808143 (P : w126505 B ν g y) (E : Fin g → ν) (k i : Fin g) :
    algebraMap B K (P.minor (Function.update E k (E i))) =
      if i = k then algebraMap B K (P.minor E) else 0 := by
  split_ifs with h
  · rw [h, Function.update_eq_self]
  · rw [P.w171474]
    refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
    ext l
    simp [Function.update_of_ne h, Function.update_self]

private theorem w745373 (P : w126505 B ν g y) (E : Fin g → ν) (k : Fin g)
    (c : Fin g → K) :
    ∑ j, P.w810337 E k j * ∑ i, c i * P.w526046 (E i) j = c k * algebraMap B K (P.minor E) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (c _), ← Finset.mul_sum, P.w982166,
    w808143]
  simp

private theorem w352828 {u : B} (hu : IsUnit u) (i : Fin g) :
    w678951 u i * w678951 (↑hu.unit⁻¹ : B) i = 1 := by
  unfold w678951
  split_ifs <;> simp

theorem w709827 : w979054 := by
  intro B K ι ν _ _ _ _ g y P E hy hu hP
  have hinj := w104379 P hP
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have hrange : ∀ e, ∃ ω, w689550 P ω = P.w526046 e := fun e =>
    have ⟨_, _, _, _, h⟩ := w966203 P (P.w007253 hy c₀ e)
    ⟨_, h⟩
  choose ω hω using hrange
  set A := algebraMap B K
  set w615437 : B := ↑hu.unit⁻¹
  let s : Fin g → B := fun i => w678951 (P.minor E) i * w615437
  let w020270 : Fin g → B := fun i => w678951 w615437 i
  let e : Fin g → Ω[w208618 B y⁄B] := fun i => s i • ω (E i)
  have w282888 : ∀ i, w689550 P (e i) = s i • P.w526046 (E i) := fun i => by
    simp [e, hω]
  have w221939 : ∀ i, w020270 i * s i = w615437 := fun i => by
    linear_combination w615437 * w352828 hu i
  have w905690 : ∀ i, s i * (P.minor E * w020270 i) = 1 := fun i => by
    linear_combination w678951 (P.minor E) i * w020270 i * hu.val_inv_mul +
      w352828 hu i
  let coeff : w208618 B y → Fin g → w208618 B y := fun v i =>
    ⟨w020270 i • P.field E i v, Subalgebra.smul_mem _ (w290861 P hy E i v.2) _⟩
  have hcoeff : ∀ v i, (coeff v i : K) = A (w020270 i) * P.field E i v := fun v i =>
    Algebra.smul_def _ _
  have hD : ∀ v, KaehlerDifferential.D B (w208618 B y) v = ∑ i, coeff v i • e i := by
    intro v
    apply hinj
    rw [w232681]
    ext j
    simp only [map_sum, LinearMap.map_smul, w282888, Finset.sum_apply, Pi.smul_apply]
    simp only [Algebra.smul_def]
    calc P.deriv j v = ∑ i, A w615437 * (P.field E i v * P.w526046 (E i) j) := by
          rw [← Finset.mul_sum, w999894, ← mul_assoc, ← map_mul, hu.val_inv_mul,
            map_one, one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
          change _ = (coeff v i : K) * _
          rw [hcoeff, ← w221939 i, map_mul]
          ring
  have hli : LinearIndependent (w208618 B y) e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h := congrArg (fun ω => ∑ j, P.w810337 E k j * w689550 P ω j) hc
    simp only [map_sum, LinearMap.map_smul, w282888, Finset.sum_apply, Pi.smul_apply, map_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    simp only [Algebra.smul_def] at h
    have hk := w745373 P E k fun i => algebraMap (w208618 B y) K (c i) * A (s i)
    have h2 : algebraMap (w208618 B y) K (c k) * A (s k) * A (P.minor E) = 0 := by
      rw [← hk]
      simpa only [mul_assoc] using h
    have h' := congrArg (· * A (w020270 k)) h2
    simp only [zero_mul] at h'
    rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, w905690, map_one, mul_one] at h'
    exact Subtype.ext h'
  have w217862 : ⊤ ≤ Submodule.span (w208618 B y) (Set.range e) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [hD v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Module.Basis.mk hli w217862, fun v i => ?_, fun c a => ?_⟩
  · have h : KaehlerDifferential.D B (w208618 B y) v =
        ∑ i, coeff v i • Module.Basis.mk hli w217862 i := by
      simp only [Module.Basis.mk_apply, hD v]
    rw [h, Module.Basis.repr_sum_self, hcoeff, ← mul_assoc, ← map_mul, w352828,
      map_one, one_mul]
  · obtain ⟨m, u, v, hmem, w107972⟩ :=
      w966203 P (Submodule.smul_of_tower_mem _ (s a) (P.w007253 hy c (E a)))
    refine ⟨m, u, v, hmem, ?_⟩
    rw [Module.Basis.mk_apply]
    exact hinj (by rw [w282888, w107972])

end w439130.w611278.w141474
