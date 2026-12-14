import P.M29088

noncomputable section
namespace w439130.v240138.w066482
open w563048.V Module IsLocalRing w961285 Filter
open scoped Classical

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

theorem w956489 (φ : F) (P : v921748 k F) : (w269440 k φ)⁻ P = max (-P.v121985 φ) 0 := by
  rw [← w042603]; rfl

theorem w630801 {φ : F} {P : v921748 k F} (h : P.1 φ ≤ 1) : (w269440 k φ)⁻ P = 0 := by
  have := (P.w866371 φ).2 h
  rw [w956489]; omega

theorem w023164 {φ : F} {P : v921748 k F} (h : ¬ P.1 φ ≤ 1) : 1 ≤ (w269440 k φ)⁻ P := by
  have := mt (P.w866371 φ).1 h
  rw [w956489]; omega

theorem v906964 {φ y : F} (h : ∀ P : v921748 k F, P.1 φ ≤ 1 → P.1 y ≤ 1) :
    ∀ᶠ n : ℤ in atTop, y ∈ w169090 (n • (w269440 k φ)⁻) := by
  obtain ⟨E, w465394, hE⟩ := w842944 (k := k) y
  have : ∀ᶠ n : ℤ in atTop, ∀ P ∈ E.support, E P ≤ n :=
    (eventually_all_finset _).2 fun P _ => eventually_ge_atTop _
  filter_upwards [this, eventually_ge_atTop 0] with n hn n0 P
  change P.1 y ≤ WithZero.exp (n * (w269440 k φ)⁻ P)
  by_cases s : P.1 φ ≤ 1
  · simpa [w630801 s] using h P s
  · refine (hE P).trans (WithZero.exp_le_exp.2 (le_trans ?_ (le_mul_of_one_le_right n0 (w023164 s))))
    by_cases z : P ∈ E.support
    · exact hn P z
    · rwa [Finsupp.notMem_support_iff.1 z]

theorem w454098 {φ : F} (h : Transcendental k φ) (a : ℤ) :
    ∀ᶠ n : ℤ in atTop, a ≤ ((w269440 k φ)⁻ + n • (w269440 k φ)⁻).degree := by
  have := w275895 h
  have : (1 : ℤ) ≤ (w269440 k φ)⁻.degree := by
    rw [w674317 h]; exact_mod_cast finrank_pos
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop 0] with n hn n0
  have := le_mul_of_one_le_right n0 this
  rw [map_add, map_zsmul, smul_eq_mul]
  omega

theorem w601290 [CharZero k] (w513829 : w090445) (D : w385141 k F) (A : Finset (v921748 k F)) {P : v921748 k F} (hP : P ∉ A)
    (hd : 2 * (w236986 k F : ℤ) + 1 + A.card ≤ D.degree) :
    ∃ y ∈ w169090 D, P.1 y = WithZero.exp (D P - 1) ∧ ∀ R ∈ A, R.1 y ≤ WithZero.exp (D R - 1) := by
  have d1 : (D - ∑ R ∈ insert P A, v749107 R).degree = D.degree - (A.card + 1) := by
    rw [map_sub, w537150, Finset.card_insert_of_notMem hP]; rfl
  have d2 : (D - ∑ R ∈ insert P A, v749107 R - v749107 P).degree = D.degree - (A.card + 1) - 1 := by
    rw [map_sub, d1, Finsupp.degree_single]
  have e1 := (w513829 k F).1 _ (le_of_le_of_eq (by omega) d1.symm)
  have e2 := (w513829 k F).1 _ (le_of_le_of_eq (by omega) d2.symm)
  obtain ⟨y, h1, h2⟩ := SetLike.not_le_iff_exists.1 fun le : w169090 (D - ∑ R ∈ insert P A, v749107 R) ≤
      w169090 (D - ∑ R ∈ insert P A, v749107 R - v749107 P) => by
    have := Submodule.finrank_mono le
    unfold v750528 at e1 e2
    omega
  refine ⟨y, w916034 (fun R => ?_) h1, ?_, fun R hR => ?_⟩
  · rw [Finsupp.sub_apply, w515049]; split_ifs <;> omega
  · rw [w893083 h1 h2, Finsupp.sub_apply, w515049, ite_eq_left (Finset.mem_insert_self _ _)]
  · have := w459524.1 h1 R
    rwa [Finsupp.sub_apply, w515049, ite_eq_left (Finset.mem_insert_of_mem hR)] at this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {U : ValuationSubring L}

theorem w136735 {φ x : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) (hx : x ∈ gen W.toSubring {φ}) :
    x ∈ v807956 W f U := Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
  rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem w428249 {a : K} (h : a ∈ W) : algebraMap K L a ∈ v807956 W f U :=
  (U.mem_or_inv_mem f).elim (fun e => w136735 (.inl rfl) e (w394308 h))
    fun e => w136735 (.inr rfl) e (w394308 h)

end w439130.v240138.w066482
