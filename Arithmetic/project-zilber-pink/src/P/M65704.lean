import P.M27608
import P.M46940
import P.M75429

set_option autoImplicit false
noncomputable section
namespace w056784.C.w875138
open w810138 w299695 w299695.P Matrix Complex Filter Topology Finset
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g M : ℕ}

def v665522 (ν : (w217210 g → ℂ) → w541248 g → ℂ) (F : w217210 g → ℂ) (p : w541248 g × w217210 g) : ℂ := ν (fun u => F u * w337609 p.2 u) p.1
def w893730 (ν : (w217210 g → ℂ) → w541248 g → ℂ) : Prop := ∀ F (p : w541248 g × w217210 g), w043594 F → p.1 ∈ w624951 g → AnalyticAt ℂ (v665522 ν F) p ∧
  ∀ ξ, fderiv ℂ (v665522 ν F) p ξ = ∑ q : Fin g × Fin g, Real.pi * I * sym ξ.1 q.1 q.2 * v665522 ν (fun u => F u * u q.1 * u q.2) p +
    ∑ k, ξ.2 k * v665522 ν (fun u => F u * u k) p
def v138830 (g : ℕ) : w541248 g × w217210 g →L[ℂ] w541248 g × w217210 g := (ContinuousLinearMap.fst ℂ _ _).prod 0
def w367924 (i j : Option (Fin g)) (u : w217210 g) : ℂ := w544947 i u * w544947 j u
def v558972 (M : ℕ) (ν : (w217210 g → ℂ) → w541248 g → ℂ) (F : w217210 g → ℂ) (p : w541248 g × w217210 g) : ℂ := v665522 ν F p / w744651 M p.1
def den (M : ℕ) : (Option (Fin g) × Option (Fin g)) × w529675 g M ⊕ Bool → w541248 g × w217210 g → ℂ
  | .inl k => fun p => v558972 M (w385834 M (w221971 k.1.1 + w221971 k.1.2) fun i => k.2 i) (w367924 none none) (v138830 g p)
  | .inr false => fun p => (of fun i j => v558972 M (w385834 M (w221971 (some i)) 0) (w367924 (some j) none) (v138830 g p)).det
  | .inr true => v558972 M (w385834 M 0 0) (w367924 none none)
def w400965 (g M : ℕ) : Set (w541248 g × w217210 g → ℂ) :=
  {f | (∃ c i j, f = fun p => v558972 M (w268332 M c) (w367924 i j) (v138830 g p)) ∨ ∃ c i, f = v558972 M (w268332 M c) (w367924 i none)}
def w979360 (g M : ℕ) : Set (w541248 g × w217210 g → ℂ) := w400965 g M ∪ Set.range fun a p => (den M a p)⁻¹

theorem w164424 : w367924 (g := g) none none = 1 := funext fun _ => one_mul _
theorem w287759 (j : Fin g) : w367924 (some j) none = fun u => u j := funext fun _ => mul_one _
theorem w129222 (a : w463224 g M) (p : w541248 g × w217210 g) : w097175 M a p = v558972 M (w268332 M a.1) (w367924 a.2.1 a.2.2) p := by
  unfold w097175 v558972 v665522 w367924; rfl
theorem w132729 (ν : (w217210 g → ℂ) → w541248 g → ℂ) (F : w217210 g → ℂ) (p : w541248 g × w217210 g) : v665522 ν F (v138830 g p) = ν F p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [w337609, v138830])
theorem w586902 (ν : (w217210 g → ℂ) → w541248 g → ℂ) (F : w217210 g → ℂ) (p : w541248 g × w217210 g) : v558972 M ν F (v138830 g p) = ν F p.1 / w744651 M p.1 := by
  rw [v558972, w132729]; rfl
theorem w024751 (ν : (w217210 g → ℂ) → w541248 g → ℂ) (p : w541248 g × w217210 g) : v665522 ν (w367924 none none) p = ν (w337609 p.2) p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [w164424])
theorem w873033 {ν : (w217210 g → ℂ) → w541248 g → ℂ} {F F' : w217210 g → ℂ} (h : ∀ u, F u = F' u) (p : w541248 g × w217210 g) :
    v558972 M ν F p = v558972 M ν F' p := by rw [funext h]
theorem v356603 (w410163 : w914625) (hM : w435135 g M) {v : w541248 g} (w573381 : v ∈ w583508 g) : w744651 M v ≠ 0 := w273378 w410163 hM w573381 0
theorem w300046 (p : w541248 g × w217210 g) : w744651 M p.1 = v665522 (w385834 M 0 0) 1 (v138830 g p) := (w132729 (w385834 M 0 0) 1 p).symm
theorem w511109 (i j : Fin g) : sym (0 : w541248 g) i j = 0 := by simp [sym]

section
variable (w664351 : w878967)
include w664351

theorem w696081 (i : Option (Fin g)) : w043594 (w544947 i) := by
  cases i
  exacts [w660314 w664351, w057905 w664351 _]

theorem w375531 (w482889 : w144527) {Λ : ℕ} (hΛ : 0 < Λ) (a b : Fin g → ℝ) : w893730 (w942729 Λ a b) := fun F p hF hp => by
  have f : w075604 (w942729 Λ a b) := (w664351 g).2.2.2.2.2.2.1 _ _ _ hΛ
  have t1 := fun k => w689460 w664351 (w689460 w664351 hF (w057905 w664351 k)) (w587922 w664351 p.2)
  have t2 := fun q : Fin g × Fin g => w689460 w664351 (w689460 w664351 (w689460 w664351 hF (w057905 w664351 q.1)) (w057905 w664351 q.2)) (w587922 w664351 p.2)
  refine ⟨(w482889 g Λ a b F p hΛ hF hp).1, fun ξ => ((w482889 g Λ a b F p hΛ hF hp).2 ξ).trans ?_⟩
  simp only [v665522]
  rw [← f.v078602 w664351 hp _ _ t1, ← f.v078602 w664351 hp _ _ t2, ← f.add' hp (w695498 w664351 _ fun q => w689460 w664351 (w777558 w664351 _) (t2 q))
    (w695498 w664351 _ fun q => w689460 w664351 (w777558 w664351 _) (t1 q))]
  refine congrArg (w942729 Λ a b · p.1) (funext fun u => ?_)
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, mul_sum, sum_mul, add_mul]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem w416505 (w482889 : w144527) (c : w529675 g M) : w893730 (w268332 M c) := fun F p hF hp => by
  obtain ⟨a, b⟩ := w375531 w664351 w482889 one_pos (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F p hF hp
  refine ⟨analyticAt_const.mul a, fun ξ => (DFunLike.congr_fun (fderiv_const_mul a.differentiableAt _) ξ).trans ?_⟩
  rw [ContinuousLinearMap.smul_apply, b, smul_eq_mul, mul_add, mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem w493211 {ν : (w217210 g → ℂ) → w541248 g → ℂ} (h : w893730 ν) {F : w217210 g → ℂ} (hF : w043594 F) {p : w541248 g × w217210 g} (hp : p.1 ∈ w583508 g) (k : Fin g)
    (ε : ℂ) : fderiv ℂ (v665522 ν F) p (0, ε • Pi.single k 1) = ε * v665522 ν (fun u => F u * u k) p := by
  rw [(h F p hF (w555021 w664351 hp)).2]
  simp [w511109, Pi.single_apply]

theorem w188732 (w482889 : w144527) (hM : w435135 g M) : w893730 (w385834 (g := g) M 0 0) :=
  w375531 w664351 w482889 (by have := Nat.le_of_dvd hM.v585129 hM.2; omega) _ _

theorem v405800 (i j : Option (Fin g)) : w043594 (w367924 i j) := w689460 w664351 (w696081 w664351 i) (w696081 w664351 j)

attribute [local irreducible] w942729 w268332 w385834 P.w744651

theorem w324956 {ν : (w217210 g → ℂ) → w541248 g → ℂ} (h : w893730 ν) {v : w541248 g} (w573381 : v ∈ w583508 g) : w007973 fun i j t => v665522 ν (w367924 i j) (v, t) := by
  refine ⟨fun i => by simp only [show w367924 none i = w367924 i none from funext fun _ => mul_comm _ _], fun i j t ε => ?_⟩
  have w001921 := v405800 w664351 i none
  refine ((h _ (v, t) w001921 (w555021 w664351 w573381)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 v).prodMk
    ((((hasDerivAt_id' (0 : ℂ)).const_mul ε).smul_const (Pi.single j 1 : w217210 g)).const_add t)) (by simp)).congr_deriv ?_
  rw [mul_one, w493211 w664351 h w001921 w573381, show (fun u => w367924 i none u * u j) = w367924 i (some j) from funext fun u => by simp [w367924, w544947]]

variable {G : Set (w541248 g × w217210 g → ℂ)} {b : ℕ}

theorem w914363 {ν : (w217210 g → ℂ) → w541248 g → ℂ} (h : w893730 ν) {F : w217210 g → ℂ} (hF : w043594 F) (π : w541248 g × w217210 g → w541248 g × w217210 g)
    (hπ : ∀ p, (π p).1 = p.1) (η : w541248 g × w217210 g) (h1 : ∀ k, Q (w504786 g M) G b fun p => v558972 M ν (fun u => F u * u k) (π p))
    (h2 : η.1 = 0 ∨ ∀ k l, Q (w504786 g M) G b fun p => v558972 M ν (fun u => F u * u k * u l) (π p)) :
    Q (w504786 g M) G b fun p => fderiv ℂ (v665522 ν F) (π p) η / w744651 M p.1 := by
  refine ((Q.v078602 univ (F := fun (q : Fin g × Fin g) p => Real.pi * I * sym η.1 q.1 q.2 *
    v558972 M ν (fun u => F u * u q.1 * u q.2) (π p)) fun q _ => ?_).add
      (Q.v078602 univ fun k _ => (h1 k).w040872 (η.2 k))).congr fun p hp => ?_
  · exact h2.elim (fun e => (Q.c b 0).congr fun _ _ => by rw [e, w511109, mul_zero, zero_mul]) fun h => (h _ _).w040872 _
  · rw [(h F _ hF (w555021 w664351 (hπ p ▸ hp.1))).2]
    simp only [add_div, sum_div, mul_div_assoc, v558972, hπ]

variable (w075181 : w230998) (w410163 : w914625) (hM : w435135 g M)
include hM

include w410163 in
theorem w874132 (w482889 : w144527) {ν : (w217210 g → ℂ) → w541248 g → ℂ} (h : w893730 ν) {F : w217210 g → ℂ} (hF : w043594 F) (π : w541248 g × w217210 g →L[ℂ] w541248 g × w217210 g)
    (hπ : ∀ p, (π p).1 = p.1) {p : w541248 g × w217210 g} (hp : p ∈ w504786 g M) :
    AnalyticAt ℂ (fun p => v558972 M ν F (π p)) p ∧ ∀ ξ, fderiv ℂ (fun p => v558972 M ν F (π p)) p ξ =
      fderiv ℂ (v665522 ν F) (π p) (π ξ) / w744651 M p.1 -
        v558972 M ν F (π p) * (fderiv ℂ (v665522 (w385834 M 0 0) 1) (v138830 g p) (v138830 g ξ) / w744651 M p.1) := by
  have a1 := (h F (π p) hF (w555021 w664351 (hπ p ▸ hp.1))).1
  have a2 := (w188732 w664351 w482889 hM 1 (v138830 g p) (w660314 w664351) (w555021 w664351 hp.1)).1
  have n : v665522 (w385834 M 0 0) 1 (v138830 g p) ≠ 0 := w300046 (M := M) p ▸ v356603 w410163 hM hp.1
  simp only [v558972, hπ]
  simp only [w300046]
  refine ⟨(a1.comp (π.analyticAt p)).div (a2.comp ((v138830 g).analyticAt p)) n, fun ξ => ?_⟩
  simp only [div_eq_mul_inv]
  rw [HasFDerivAt.fderiv (f := fun p => v665522 ν F (π p) * (v665522 (w385834 M 0 0) 1 (v138830 g p))⁻¹)
    ((a1.differentiableAt.hasFDerivAt.comp p π.hasFDerivAt).mul ((hasDerivAt_inv n).comp_hasFDerivAt p
      (a2.differentiableAt.hasFDerivAt.comp p (v138830 g).hasFDerivAt)))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp]
  ring

omit w664351 in
include w410163 in
theorem v232785 {p : w541248 g × w217210 g} (w573381 : p.1 ∈ w583508 g) : (∀ i, v558972 M (w385834 M (w221971 (some i)) 0) (w367924 none none) (v138830 g p) ≠ 0) ∧
    den M (.inr false) p = (∏ i, v558972 M (w385834 M (w221971 (some i)) 0) (w367924 none none) (v138830 g p)) * (w469781 M p.1).det := by
  have n : ∀ i, w385834 M (w221971 (some i)) 0 1 p.1 ≠ 0 := fun i => by simpa [w221971] using ((w410163 g M hM).2.2 _ w573381).1 (some i) none 0
  simp only [den, w586902, w164424, w287759]
  refine ⟨fun i => div_ne_zero (n i) (v356603 w410163 hM w573381), ?_⟩
  rw [← det_diagonal, ← det_mul]
  refine congrArg det (Matrix.ext fun i j => ?_)
  rw [diagonal_mul, w469781, of_apply, of_apply, mul_comm, div_mul_div_cancel₀ (n i)]

omit w664351 in
include w410163 in
theorem w330723 (a) {p : w541248 g × w217210 g} (hp : p ∈ w504786 g M) : den M a p ≠ 0 := by
  have k := (w410163 g M hM).2.2 _ hp.1
  rcases a with k' | _ | _
  · simp only [den, w586902, w164424]
    exact div_ne_zero (k.1 _ _ _) (v356603 w410163 hM hp.1)
  · rw [(v232785 w410163 hM hp.1).2]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (v232785 w410163 hM hp.1).1 i) k.2.1
  · simp only [den, v558972, w024751]
    exact div_ne_zero hp.2 (v356603 w410163 hM hp.1)

theorem w526118 (w482889 : w144527) : IsOpen (w504786 g M) :=
  isOpen_iff_mem_nhds.2 fun p hp => inter_mem (((w664351 g).2.2.2.2.1.preimage continuous_fst).mem_nhds hp.1)
    (((w188732 w664351 w482889 hM _ p (v405800 w664351 none none) (w555021 w664351 hp.1)).1.continuousAt.eventually_ne
      ((w024751 (w385834 M 0 0) p).trans_ne hp.2)).mono fun q h => (w024751 (w385834 M 0 0) q).symm.trans_ne h)

include w075181
theorem w751145 (k : Fin g → ℤ) (c : w613553 g → ℕ) : ∃ z : w529675 g M → ℂ, ∀ F, w043594 F → ∀ p : w541248 g × w217210 g, p.1 ∈ w583508 g →
    v558972 M (w385834 M k c) F p = ∑ d, z d * v558972 M (w268332 M d) F p := by
  obtain ⟨z, -, hz⟩ := w075181 g M k c hM.v585129 hM.v224196
  refine ⟨z, fun F hF p hp => ?_⟩
  simp only [v558972, v665522, hz _ (w689460 w664351 hF (w587922 w664351 p.2)) _ (w555021 w664351 hp), sum_div, mul_div_assoc]

theorem w585268 (k : Fin g → ℤ) (c : w613553 g → ℕ) {F : w217210 g → ℂ} (hF : w043594 F) (π : w541248 g × w217210 g → w541248 g × w217210 g)
    (hπ : ∀ p, (π p).1 = p.1) (h : ∀ d, Q (w504786 g M) G b fun p => v558972 M (w268332 M d) F (π p)) :
    Q (w504786 g M) G b fun p => v558972 M (w385834 M k c) F (π p) := by
  obtain ⟨z, hz⟩ := w751145 w664351 w075181 hM k c
  exact (Q.v078602 univ fun d _ => (h d).w040872 (z d)).congr fun p hp => hz F hF _ (hπ p ▸ hp.1)

theorem w741185 (k : Fin g → ℤ) (c : w613553 g → ℕ) (i j : Option (Fin g)) :
    Q (w504786 g M) (w400965 g M) 1 fun p => v558972 M (w385834 M k c) (w367924 i j) (v138830 g p) :=
  w585268 w664351 w075181 hM k c (v405800 w664351 i j) (v138830 g) (fun _ => rfl) fun d => .gen (.inl ⟨d, i, j, rfl⟩)

theorem w007893 (i : Option (Fin g)) : Q (w504786 g M) (w400965 g M) 1 (v558972 M (w385834 M 0 0) (w367924 i none)) :=
  w585268 w664351 w075181 hM 0 0 (v405800 w664351 i none) (fun p => p) (fun _ => rfl) fun d => .gen (.inr ⟨d, i, rfl⟩)

attribute [local irreducible] v558972

theorem w987493 (a) : Q (w504786 g M) (w400965 g M) (g + 1) (den M a) := by
  rcases a with k | _ | _
  · exact (w741185 w664351 w075181 hM _ _ none none).mono (by omega)
  · exact (Q.det (d := 1) (A := fun p => of fun i j => v558972 M (w385834 M (w221971 (some i)) 0) (w367924 (some j) none) (v138830 g p)) fun i j =>
      w741185 w664351 w075181 hM _ _ (some j) none).mono (by rw [Fintype.card_fin]; omega)
  · exact (w007893 w664351 w075181 hM none).mono (by omega)

include w410163
theorem w054613 (a) : Q (w504786 g M) (w979360 g M) (6 * g + 3) fun p => w924294 M a p.1 := by
  have up : ∀ {d f}, Q (w504786 g M) (w400965 g M) d f → Q (w504786 g M) (w979360 g M) d f := Q.le Set.subset_union_left
  have w136914 : ∀ a, Q (w504786 g M) (w979360 g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a0 : ∀ c i, Q (w504786 g M) (w979360 g M) 1 fun p => v558972 M (w268332 M c) (w367924 i none) (v138830 g p) := fun c i => up (.gen (.inl ⟨c, i, _, rfl⟩))
  have B : ∀ i j, Q (w504786 g M) (w979360 g M) 2 fun p => w469781 M p.1 i j := fun i j =>
    ((up (w741185 w664351 w075181 hM (w221971 (some i)) 0 (some j) none)).mul
      (w136914 (.inl ((some i, none), fun _ => ⟨0, hM.v585129⟩)))).congr fun p hp => by
        show _ = _ * (v558972 M (w385834 M (w221971 (some i) + 0) 0) _ _)⁻¹
        rw [add_zero, w586902, w586902, w164424, w287759, ← div_eq_mul_inv, div_div_div_cancel_right₀ (v356603 w410163 hM hp.1), w469781, of_apply]
  have D : ∀ i j, Q (w504786 g M) (w979360 g M) (Fintype.card (Fin g) * 2) fun p => ((w469781 M p.1).updateRow j (Pi.single i 1)).det :=
    fun i j => Q.det fun k l => by
      simp only [updateRow_apply]; split_ifs
      exacts [Q.c _ _, B k l]
  have A : ∀ i j, Q (w504786 g M) (w979360 g M) (3 * g + 1) fun p => (w469781 M p.1)⁻¹ i j := fun i j =>
    ((((w136914 (.inr false)).mul (Q.v227210 univ (k := fun _ => 1) fun i => up (w741185 w664351 w075181 hM (w221971 (some i)) 0 none none))).mul
      (D i j)).mono (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)).congr fun p hp => by
      rw [w386523, (v232785 w410163 hM hp.1).2, mul_inv, mul_right_comm _⁻¹,
        inv_mul_cancel₀ (prod_ne_zero_iff.2 fun i _ => (v232785 w410163 hM hp.1).1 i), one_mul]
  rcases a with (c | ⟨c, i⟩ | k) | k | k <;> simp only [w924294, w353116, Sum.elim_inl, Sum.elim_inr]
  · exact ((a0 c none).mono (by omega)).congr fun p _ => by rw [w586902, w164424]
  · refine ((Q.v078602 univ fun j _ => (A j i).mul (a0 c (some j))).mono (by omega)).congr fun p hp => ?_
    simp only [w586902, w287759, ← mul_div_assoc, ← sum_div]
    rw [← (w289422 w664351 M c).v078602 w664351 (w555021 w664351 hp.1) _ _ (w057905 w664351)]
    exact congrArg (w268332 M c · p.1 / _) (funext fun u => by simp [w951289, vecMul, dotProduct, mul_comm])
  · exact ((w136914 (.inl k)).mono (by omega)).congr fun p _ => by simp only [den, w586902, w164424, inv_div]
  · exact (B _ _).mono (by omega)
  · refine ((Q.v078602 univ fun l _ => (Q.v078602 univ fun m _ => (A m k.1).mul
      (up (w741185 w664351 w075181 hM 0 0 (some m) (some l)))).mul (A l k.2)).mono (by omega)).congr fun p _ => ?_
    simp only [v674267, v817012, Matrix.mul_apply, transpose_apply, of_apply, w586902]
    rfl

theorem w807634 (w767747 : w456951) (w482889 : w144527) (c i j) : Q (w504786 g M) (w979360 g M) 8 (v558972 M (w268332 M c) (w367924 i j)) := by
  have up : ∀ {d f}, Q (w504786 g M) (w400965 g M) d f → Q (w504786 g M) (w979360 g M) d f := Q.le Set.subset_union_left
  have w136914 : ∀ a, Q (w504786 g M) (w979360 g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a1 : ∀ c i, Q (w504786 g M) (w979360 g M) 1 (v558972 M (w268332 M c) (w367924 i none)) := fun c i => up (.gen (.inr ⟨c, i, rfl⟩))
  have a0 : ∀ c i j, Q (w504786 g M) (w979360 g M) 1 fun p => v558972 M (w268332 M c) (w367924 i j) (v138830 g p) :=
    fun c i j => up (.gen (.inl ⟨c, i, j, rfl⟩))
  rcases j with _ | j
  · exact (a1 c i).mono (by omega)
  rcases i with _ | i
  · exact ((a1 c j).mono (by omega)).congr fun p _ => w873033 (fun _ => mul_comm _ _) p
  have w747348 := fun k => up (w007893 w664351 w075181 hM k)
  have H : ∀ c, Q (w504786 g M) (w979360 g M) 5 fun p => v558972 M (w268332 M c) (w367924 i j) p * v558972 M (w385834 M 0 0) (w367924 none none) p -
      v558972 M (w268332 M c) (w367924 i none) p * v558972 M (w385834 M 0 0) (w367924 j none) p - v558972 M (w268332 M c) (w367924 j none) p * v558972 M (w385834 M 0 0) (w367924 i none) p +
      v558972 M (w268332 M c) (w367924 none none) p * v558972 M (w385834 M 0 0) (w367924 i j) p := fun c => by
    obtain ⟨z, hz⟩ := v715385 w664351 w075181 w767747 hM c
    refine ((w136914 (.inl ((none, none), c))).mul (Q.v078602 univ fun d _ => (((a1 (d.2 0) none).mul (a1 (d.2 1) none)).w040872 (z d)).mul
      (((((a0 (d.2 2) i j).mul (a0 (d.2 3) none none)).add ((a0 (d.2 2) i none).mul (a0 (d.2 3) j none))).add
        ((a0 (d.2 2) j none).mul (a0 (d.2 3) i none))).add ((a0 (d.2 2) none none).mul (a0 (d.2 3) i j))))).congr fun p hp => ?_
    have := w417204 (w324956 w664351 (w416505 w664351 w482889 c) hp.1) (w324956 w664351 (w188732 w664351 w482889 hM) hp.1)
      (fun d : (w529675 g M × w529675 g M × w529675 g M) × (Fin 4 → w529675 g M) => w324956 w664351 (w416505 w664351 w482889 (d.2 2)) hp.1)
      (fun d => w324956 w664351 (w416505 w664351 w482889 (d.2 3)) hp.1)
      (z := fun d => z d * (v665522 (w268332 M (d.2 0)) (w367924 none none) p * v665522 (w268332 M (d.2 1)) (w367924 none none) p))
      (K := w385834 M 0 (fun i => c i) 1 p.1 * w744651 M p.1) (s := p.2)
      (fun t => by
        have := hz _ (w555021 w664351 hp.1) (p.2 + t) (p.2 - t)
        rw [show (1 / 2 : ℂ) • (p.2 + t + (p.2 - t)) = p.2 by module,
          show (1 / 2 : ℂ) • (p.2 + t - (p.2 - t)) = t by module] at this
        simp only [w024751, ← mul_assoc] at this ⊢
        exact this) i j
    have n1 := v356603 w410163 hM hp.1
    have e := congrArg (· / w744651 M p.1 ^ 4) this
    simp only [sum_div, Prod.mk.eta] at e
    rw [eq_inv_mul_iff_mul_eq₀ (w330723 w410163 hM _ hp)]
    refine Eq.trans ?_ (e.trans (sum_congr rfl fun d _ => ?_))
    · show v558972 M (w385834 M (0 + 0) _) _ _ * _ = _
      rw [add_zero, w586902, congrArg (w385834 M 0 _ · p.1) w164424]
      simp only [v558972]; field_simp
    · simp only [v558972, show v138830 g p = (p.1, 0) from rfl]; ring
  obtain ⟨z, hz⟩ := w751145 w664351 w075181 hM 0 0
  have w583709 : Q (w504786 g M) (w979360 g M) 6 (v558972 M (w385834 M 0 0) (w367924 i j)) := ((w136914 (.inr true)).mul
    (((Q.v078602 univ fun d _ => (H d).w040872 (z d)).w040872 (1 / 2)).add (((w747348 i).mul (w747348 j)).mono (by omega)))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (w330723 w410163 hM _ hp), den]
      simp only [mul_add (z _), mul_sub (z _), ← mul_assoc (z _), sum_add_distrib, sum_sub_distrib, ← sum_mul,
        ← hz _ (v405800 w664351 _ _) p hp.1]
      ring
  exact ((w136914 (.inr true)).mul (((((H c).mono (by omega)).add (((a1 c i).mul (w747348 j)).mono (by omega))).add
    (((a1 c j).mul (w747348 i)).mono (by omega))).v121055 ((a1 c none).mul w583709))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (w330723 w410163 hM _ hp), den]; ring

theorem w884758 (w767747 : w456951) (w410578 : w751117) (w482889 : w144527) (ξ : w541248 g × w217210 g) (hb : 100 * (6 * g + 3) ≤ b)
    (h3 : ξ.1 = 0 ∨ ∀ c i k l, Q (w504786 g M) (w979360 g M) b fun p => v558972 M (w268332 M c) (fun u => w367924 i none u * u k * u l) p) :
    ∀ f ∈ w979360 g M, AnalyticOnNhd ℂ f (w504786 g M) ∧ Q (w504786 g M) (w979360 g M) (g + 4 + b) fun p => fderiv ℂ f p ξ := by
  have u4 : ∀ c i j k l F, (∀ u, F u = w544947 i u * w544947 j u * w544947 k u * w544947 l u) →
      Q (w504786 g M) (w979360 g M) b fun p => v558972 M (w268332 M c) F (v138830 g p) := fun c i j k l F e => by
    obtain ⟨P, p1, p2⟩ := w410578 g M hM c i j k l
    exact ((Q.eval (w054613 w664351 w075181 w410163 hM) p1).mono hb).congr fun p hp => by rw [w586902, funext e]; exact p2 _ hp.1
  have d0 : Q (w504786 g M) (w979360 g M) b fun p => fderiv ℂ (v665522 (w385834 M 0 0) 1) (v138830 g p) (v138830 g ξ) / w744651 M p.1 :=
    w914363 w664351 (w188732 w664351 w482889 hM) (w660314 w664351) (v138830 g) (fun _ => rfl) _
      (fun k => w585268 w664351 w075181 hM 0 0 (w689460 w664351 (w660314 w664351) (w057905 w664351 k)) (v138830 g) (fun _ => rfl) fun d =>
        u4 d none k none none _ fun u => by simp [w544947])
      (.inr fun k l => w585268 w664351 w075181 hM 0 0 (w689460 w664351 (w689460 w664351 (w660314 w664351) (w057905 w664351 k)) (w057905 w664351 l)) (v138830 g) (fun _ => rfl)
        fun d => u4 d none k l none _ fun u => by simp [w544947])
  have w586492 : ∀ f ∈ w400965 g M, AnalyticOnNhd ℂ f (w504786 g M) ∧ Q (w504786 g M) (w979360 g M) (1 + b) fun p => fderiv ℂ f p ξ := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    · have d := fun p => w874132 w664351 w410163 hM w482889 (w416505 w664351 w482889 c) (v405800 w664351 i j) (v138830 g) (fun _ => rfl) (p := p)
      exact ⟨fun p hp => (d p hp).1, (((w914363 w664351 (w416505 w664351 w482889 c) (v405800 w664351 i j) (v138830 g) (fun _ => rfl) (v138830 g ξ) (fun k =>
        u4 c i j k none _ fun u => (mul_one _).symm) (.inr fun k l => u4 c i j k l _ fun u => rfl)).mono
          (by omega)).v121055 ((Q.gen (.inl (.inl ⟨c, i, j, rfl⟩))).mul d0)).congr fun p hp => (d p hp).2 ξ⟩
    · have d := fun p => w874132 w664351 w410163 hM w482889 (w416505 w664351 w482889 c) (v405800 w664351 i none) (.id ℂ _) (fun _ => rfl) (p := p)
      simp only [ContinuousLinearMap.id_apply] at d
      exact ⟨fun p hp => (d p hp).1, (((w914363 w664351 (w416505 w664351 w482889 c) (v405800 w664351 i none) (fun p => p) (fun _ => rfl) ξ (fun k =>
        ((w807634 w664351 w075181 w410163 hM w767747 w482889 c i k).mono (by omega)).congr fun p _ => w873033 (fun u => by simp [w367924, w544947]) p)
          (h3.imp id fun h => h c i)).mono (by omega)).v121055 ((Q.gen (.inl (.inr ⟨c, i, rfl⟩))).mul d0)).congr
            fun p hp => (d p hp).2 ξ⟩
  rintro f (h | ⟨a, rfl⟩)
  · exact (w586492 f h).imp id fun h => h.mono (by omega)
  · exact (Q.v308409 (Q.w107538 (w526118 w664351 hM w482889) Set.subset_union_left ξ w586492 (w987493 w664351 w075181 hM a)) (fun _ => w330723 w410163 hM a)
      (.inr ⟨a, rfl⟩)).imp id fun h => h.mono (by omega)

theorem w669094 (w767747 : w456951) (w410578 : w751117) (w482889 : w144527) (ξ : w541248 g × w217210 g) : ∀ f ∈ w979360 g M, AnalyticOnNhd ℂ f (w504786 g M) ∧
    Q (w504786 g M) (w979360 g M) (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) fun p => fderiv ℂ f p ξ := by
  refine w884758 w664351 w075181 w410163 hM w767747 w410578 w482889 ξ (by omega) (.inr fun c i k l => (Q.w107538 (w526118 w664351 hM w482889) subset_rfl _
    (w884758 w664351 w075181 w410163 hM w767747 w410578 w482889 (0, (1 : ℂ) • Pi.single l 1) le_rfl (.inl rfl))
      (w807634 w664351 w075181 w410163 hM w767747 w482889 c i k)).2.congr fun p hp => ?_)
  have d := (w874132 w664351 w410163 hM w482889 (w416505 w664351 w482889 c) (v405800 w664351 i k) (.id ℂ _) (fun _ => rfl) hp).2 (0, (1 : ℂ) • Pi.single l 1)
  simp only [ContinuousLinearMap.id_apply] at d
  rw [show v138830 g (0, (1 : ℂ) • Pi.single l 1) = 0 from rfl, map_zero, zero_div, mul_zero, sub_zero,
    w493211 w664351 (w416505 w664351 w482889 c) (v405800 w664351 i k) hp.1, one_mul, ← v558972] at d
  exact (w873033 (fun u => by simp [w367924, w544947]) p).trans d.symm
end

theorem w077239 (w664351 : w878967) (w075181 : w230998) (w767747 : w456951) (w410163 : w914625) (w410578 : w751117) (w482889 : w144527) : C.w875138 := fun g M hM => by
  have s0 : w400965 g M ⊆ Set.range (w066881 M) := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    exacts [⟨.inl (c, i, j), funext fun p => w129222 (c, i, j) (v138830 g p)⟩, ⟨.inr (c, i, none), funext (w129222 (c, i, none))⟩]
  have hb : 4096 * (g + 1) ≤ M := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (12 + g) ≤ w731930 2 (g + 8) := Nat.pow_le_pow_right two_pos (by show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (w249048 (show 2 ≤ 3 by norm_num) (g + 8)).trans hM.1
    rw [pow_add] at h2
    omega
  have hb' : 8 + (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) ≤ M := by linarith
  refine ⟨_, inferInstance, den M, by simp [sq, two_mul], fun a => ⟨((w987493 w664351 w075181 hM a).le s0).v185148, fun _ => w330723 w410163 hM a⟩,
    fun a => ?_⟩
  have q : Q (w504786 g M) (w979360 g M) 8 (Sum.elim (w066881 M) (fun a p => (den M a p)⁻¹) a) := by
    rcases a with (a | a) | a
    · exact ((Q.gen (.inl (.inl ⟨a.1, a.2.1, a.2.2, rfl⟩))).mono (by omega)).congr fun p _ => w129222 a (v138830 g p)
    · exact (w807634 w664351 w075181 w410163 hM w767747 w482889 _ _ _).congr fun p _ => w129222 a p
    · exact (Q.gen (.inr ⟨a, rfl⟩)).mono (by omega)
  have k := fun ξ => Q.w107538 (w526118 w664351 hM w482889) subset_rfl ξ (w669094 w664351 w075181 w410163 hM w767747 w410578 w482889 ξ) q
  refine ⟨(k 0).1, fun ξ => (((k ξ).2.mono hb').le ?_).v185148⟩
  rintro f (h | ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := s0 h
    exact ⟨.inl a, rfl⟩
  · exact ⟨.inr a, rfl⟩

end w056784.C.w875138
