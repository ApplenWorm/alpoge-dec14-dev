import P.M06141
import P.M04901
import P.M56307
import P.M85002

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448.w591097
open w357961 w357961.w560388.w846893 MvPolynomial

def w292134 (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : w300491 p ι (v129527 K fun _ : Fin d => n) :=
  w300491.v254319 (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (w317477 p (fun _ : Fin d => n) K) (Ξ l)

def w166135 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : v129527 K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (w292134 p n K dep Ξ) R) =
      ev K dep (w300491.v254319 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def w925301 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : v129527 K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ w271546 p dep K 1 N →
    ev K dep (w292134 p n K dep Ξ) R ∈ w271546 p (fun _ : Fin d => n) K 1 (e₀ * N)

def w171433 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : v129527 K dep),
    (∀ l, dep l ≤ n) → R ∈ w084218 dep K (w300491.v254319 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (w292134 p n K dep Ξ) R ∈ w084218 (fun _ : Fin d => n) K y 1 θ

end w439130.w906888.v285448.w591097

end

end

noncomputable section
namespace w439130.w906888.v285448.w591097
open w357961 w357961.w560388.w846893 MvPolynomial

namespace v535731

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem w806065 {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : v129527 K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (w317477 p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : v129527 K (fun _ : Fin d => n) →+* K)
        (w317477 p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem w492327 {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end v535731

open v535731 in
theorem w623884 : w166135 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (w317477 p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [w806065]
    exact w492327 (fun i => w920867 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, w300491.v254319,
      WittVector.iterate_frobenius_coeff, w300491.map,
    WittVector.map_coeff, w292134, w300491.v254319, WittVector.iterate_frobenius_coeff, map_pow, hj]

end w439130.w906888.v285448.w591097

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448.w591097
open w357961 w357961.w560388.w846893 MvPolynomial

namespace v622112
open w357961.w560388.w846893.w600693

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : w548559.w560912 S} {m : ℕ}
  {σ : Type}

theorem w904668 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, w548559.w265716 Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : w548559.w265716 Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine w548559.w265716.v078602 fun a ha => ?_
  have w728137 : ∀ s : Finset σ, w548559.w265716 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w548559.w265716.v122109
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).v712382 (by push_cast; ring)
  have hc : w548559.w265716 Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (w728137 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem w332484 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : v174850 dep) :
    Finsupp.weight (fun v => (w544844 p n T v : ℤ)) a = (Finsupp.weight (w544844 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end v622112

open v622112 w600693 in
theorem w678856 : w925301 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn w943557 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (w100584 p (fun _ : Fin d => n) K n Finset.univ).F := w548559.w957124 _
  have h : ev K dep (w292134 p n K dep Ξ) R ∈
      (w100584 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine w566167 _ hm (fun c => w548559.w789809 _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine w392503 (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (w317477 p (fun _ : Fin d => n) K) (Ξ l)) l
        (w904668 hm (fun c => w548559.w789809 _ c) zero_le_one (fun i => ?_) (w943557 l)) (le_refl j)
      simpa using w278581 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, w657401 hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (w606670.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine w606670.2 fun a ha => ?_
  have h1 := w548559.w731466.1 h a ha
  rw [w332484, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, w096449] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end w439130.w906888.v285448.w591097

end

end

noncomputable section
namespace w439130.w906888.v285448.w591097
open w357961 w357961.w560388.w846893 w357961.w560388.w846893.w600693 MvPolynomial w548559

namespace v185394

section w665400
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : w560912 S} {m : ℕ}
  {σ : Type}

theorem w904668 {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, w265716 Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    w265716 Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).v712382 (add_zero 0)

theorem w924625 (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, w265716 Φ 0 m (c i)) (hu : ∀ i, w265716 Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    w265716 Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, w265716 Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using w265716.v665726
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).v712382 (add_zero γ)).add
        (((w904668 hf hc P).mul (hu i)).v712382 (zero_add γ))
end w665400

theorem w979719 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : w300491 p ι S) : w300491.v254319 k (w300491.map f z) =
        w300491.map f (w300491.v254319 k z) := by
  funext l
  ext j
  simp only [w763474, w300491.map, WittVector.map_coeff, map_pow]

theorem w829798 {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (w300491.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end v185394

open v185394 in
theorem w652432 : w171433 := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := w039200 (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => w957124 _ hxy hQ
  have hK : ∀ c : K, algebraMap K (v129527 K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change v159054 _ K y (algebraMap K _ c) ∈ (w178168 K _).F 0
    rw [AlgHom.commutes]
    exact w789809 _ c
  have hC : ∀ c : K, (C c : v129527 K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : w300491 p ι (v129527 K fun _ : Fin d => n) := w300491.v254319 (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (w317477 p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (w300491.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (w300491.map C y) (Ξ l)) =
      w300491.map (algebraMap K (v129527 K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [w829798]
    rfl
  have e : w292134 p n K dep Ξ =
      w300491.map (algebraMap K _) (w300491.v254319 (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, w855378, e1, w979719, add_sub_cancel]
    rfl
  have h : ev K dep η (v159054 dep K (w300491.v254319 (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine w566167 Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine w392503 (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine w924625 hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [w300491.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := w651624 (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, w657401 hn]
      exact mul_lt_mul_of_pos_right (w230301.1 hR a ha) (by positivity)
  rw [w649195, ← e] at h
  refine w230301.2 fun a ha => ?_
  have h1 := w731466.1 h a ha
  have h2 : Finsupp.weight (fun v => -(w544844 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (w544844 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← w891024]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      w096449] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end w439130.w906888.v285448.w591097

end

section

open MvPolynomial
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 w949381

theorem w016329 (h₁ : w591097.w166135) (h₂ : w591097.w925301) (h₃ : w591097.w171433)
    {B : ℕ → ℕ → ℕ → ℕ}
    (w623496 : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : v129527 (w080701.w702044 p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ w271546 p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ w084218 _ _ (w664217 p _ ω) 1 θ) → Q = 0) :
    w293600 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn w943557 hθ hN hQ hω z
  refine w162881.2 fun I _ => ?_
  have w795580 : D p (w080701.w702044 p) I Q ∈ w271546 p dep (w080701.w702044 p) 1 N := w606670.2 fun a ha =>
    (w606670.1 (w780248 I hQ) a ha).trans (sub_le_self _ (w073840 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (w080701.w702044 p) I Q ∈ w084218 dep (w080701.w702044 p)
        (w300491.v254319 (fun l => n - dep l) fun l => eval (w664217 p (w080701.w702044 p) ω) (Ξ l)) 1 θ :=
    fun ω h => w230301.2 fun a ha => by
      have h1 := w230301.1 (w080979 I (hω ω h)) a ha
      have h2 : v957260 p (w502878 T) a ≤ v957260 p 1 a :=
          w946431 (fun l => by unfold w502878; split_ifs <;> simp) a
      linarith
  have h0 := w623496 d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn w943557 w795580)
    fun ω h => h₃ p _ ι dep d n Ξ (w664217 p (w080701.w702044 p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end w439130.w906888.v285448

end

end

namespace w439130.w906888.v285448

open w357961.w560388.w846893 in
theorem w967168 : w293600 fun d n M =>
    min (w846084.w892680 d n M) (w949381.w424983 d n M) := by
  refine w016329 w591097.w623884 w591097.w678856 w591097.w652432 fun d n M p _ => ?_
  rcases le_total (w846084.w892680 d n M) (w949381.w424983 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => w846084.w829689 d n M p hp _ θ Q hθ
      (w606670.2 fun a ha => (w606670.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => w949381.w700799 d n M p hp _

end w439130.w906888.v285448
