module
public import P.M05734

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w516874
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def w138127 {S : Type*} [CommRing S] (b : ℕ → S) (n : ℕ) (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), b i * (ξ.coeff k * ν ^ p ^ k) ^ i

theorem w135482 {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (b : ℕ → S) (n : ℕ)
    (ξ : WittVector p S) (ν : S) :
    f (w138127 b n ξ ν) = w138127 (fun i => f (b i)) n (WittVector.map f ξ) (f ν) := by
  simp [w138127, map_prod, map_sum]
variable {T : Type*} [CommRing T]

theorem w660197 (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    w138127 (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (v036057 b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [w138127, v036057]
theorem w702358 (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (w558271 p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (w558271 p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [w558271, sum_comp, Finset.mul_sum, mul_comp, C_comp, pow_comp, X_comp, map_one,
      one_mul, pow_add, pow_mul, map_mul, map_pow, map_natCast, Nat.cast_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => (pow_dvd_pow X ?_).mul_left _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)
theorem w366698 (n : ℕ) (ξ : WittVector p T) :
    w558271 p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  simp only [w558271, WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun i => Finset.Ico i n) fun _ _ => by
    simp only [Finset.mem_range, Finset.mem_Ico]; omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp
theorem w527849 {b : ℕ → T} {n : ℕ}
    (hb : w961780 (p ^ n) (v036057 b (p ^ n)) (w558271 p (fun _ => 1) n))
    (ξ : WittVector p T) : w961780 (p ^ n) (w138127 (fun i => C (b i)) n (WittVector.map C ξ) X)
      (w558271 p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [w660197]
  refine (w961780.v227210 _ fun k _ => hb.comp _ (pow_ne_zero k hp.out.ne_zero)).congr ?_
  rw [w366698, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => w702358 n k _
theorem w834916 {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (w138127 (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, w138127, eval_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [eval_finset_sum, Finset.sum_eq_single 0]
  · simp [hb]
  · intro i _ hi
    simp [zero_pow hi, zero_pow (pow_ne_zero k hp.out.ne_zero)]
  · exact fun h => absurd (Finset.mem_range.2 (pow_pos hp.out.pos n)) h
theorem w371939 [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (w055743 : b 0 = 1)
    (hb : w961780 (p ^ n) (v036057 b (p ^ n)) (w558271 p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ w138127 (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      w138127 (fun i => C (b i)) n (WittVector.map C ξ) X *
        w138127 (fun i => C (b i)) n (WittVector.map C η) X := by
  refine (w527849 hb (ξ + η)).v633342 (((w527849 hb ξ).mul
    (w527849 hb η)).congr ?_) ?_ (w174939 hp.out.ne_zero _ _)
  · simp only [w558271, map_add, add_mul, Finset.sum_add_distrib, sub_self, dvd_zero]
  · rw [mul_coeff_zero, w834916 w055743, w834916 w055743, w834916 w055743,
      mul_one]
theorem w524133 {b : ℕ → ℤ_[p]} {n : ℕ} (w055743 : b 0 = 1)
    (hb : w961780 (p ^ n) (v036057 b (p ^ n)) (w558271 p (fun _ => 1) n)) {S : Type*} [CommRing S]
    (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    w138127 (fun i => f (b i)) n (ξ + η) ν =
      w138127 (fun i => f (b i)) n ξ ν * w138127 (fun i => f (b i)) n η ν := by
  let φ : MvPolynomial (Bool × ℕ) ℤ_[p] →+* S :=
    MvPolynomial.eval₂Hom f fun i => if i.1 then η.coeff i.2 else ξ.coeff i.2
  let W (c : Bool) : WittVector p (MvPolynomial (Bool × ℕ) ℤ_[p]) :=
    WittVector.mk p fun k => MvPolynomial.X (c, k)
  have hW : WittVector.map φ (W false) = ξ ∧ WittVector.map φ (W true) = η :=
    ⟨WittVector.ext fun k => by simp [φ, W], WittVector.ext fun k => by simp [φ, W]⟩
  have key (V : WittVector p _) : eval₂RingHom φ ν (w138127 (fun i => C (MvPolynomial.C (b i))) n
      (WittVector.map C V) X) = w138127 (fun i => f (b i)) n (WittVector.map φ V) ν := by
    rw [w135482]
    rw [show WittVector.map (eval₂RingHom φ ν) (WittVector.map C V) = WittVector.map φ V from
      WittVector.ext fun k => by simp]
    simp [φ]
  have hb' := hb.map (MvPolynomial.C (σ := Bool × ℕ))
  rw [w394941, w983251] at hb'
  simp only [map_one] at hb'
  obtain ⟨D, hD⟩ := w371939 (by simp [w055743]) hb' (W false) (W true)
  have h := congrArg (eval₂RingHom φ ν) hD
  rw [map_sub, map_mul, key, key, key, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, hν,
    zero_mul, map_add, hW.1, hW.2, sub_eq_zero] at h
  exact h
end w357961.w560388.w846893.w516874
