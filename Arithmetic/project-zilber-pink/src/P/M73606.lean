import P.M40554
import P.M04901

noncomputable section
namespace w439130.w906888.v285448.w591097
open w357961 w357961.w560388.w846893 w357961.w560388.w846893.w600693 MvPolynomial w548559

namespace v185394

section w665400
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : w560912 S} {m : ℕ} {σ : Type}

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

theorem w924625 (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {u c : σ → WittVector p S}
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
    exact ((hP.mul (hu0 i)).v712382 (add_zero γ)).add (((w904668 hf hc P).mul (hu i)).v712382 (zero_add γ))
end w665400

theorem w979719 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : w300491 p ι S) : w300491.v254319 k (w300491.map f z) = w300491.map f (w300491.v254319 k z) := by
  funext l
  ext j
  simp only [w763474, w300491.map, WittVector.map_coeff, map_pow]

theorem w829798 {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] (f : K →+* S) {d : ℕ}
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
      · have := w651624 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ y i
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
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, w096449] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end w439130.w906888.v285448.w591097
