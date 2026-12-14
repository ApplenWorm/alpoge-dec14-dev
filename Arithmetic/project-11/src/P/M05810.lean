import P.M54303
import P.M44118
import Q.M31110
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w258721 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing
    S] [Algebra K S]
    (x : S) (z : w300491 p ι S) (a : v174850 dep) :
    ev K dep (fun l => WittVector.teichmuller p x * z l) (monomial a 1) =
      x ^ Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) a * ev K dep z (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, w548559.w704070, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem w038633 {ι : Type} {m : ℕ} (a : v174850 fun _ : ι => m + 1) :
    (Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => p ^ v.1.2) a : ℝ) = v957260 p 1 a * (p :
        ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb =>
    have h1 : Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => p ^ v.1.2) (a + b) =
        Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => p ^ v.1.2) a +
          Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => p ^ v.1.2) b := map_add _ _ _
    have h2 : v957260 p 1 (a + b) = v957260 p 1 a + v957260 p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [v957260, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, w269440, Pi.one_apply, one_mul]
    push_cast
    field_simp
    ring

private theorem w506877 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (w :
    w300491 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep w : v129527 K dep →+* S) (WittVector.map (C : K →+* v129527 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext n
  simp only [WittVector.map_coeff]
  exact (ev K dep w).commutes (c.coeff n)

theorem w313758 {m N : ℕ} (A : Matrix (Fin N) (Fin N) (WittVector p K)) {S :
    Type} [CommRing S]
    [Algebra K S] (w z : w300491 p (Fin N) S)
    (hw : ∀ l, ∑ j, WittVector.map (algebraMap K S) (A l j) * w j = z l) (P : v129527 K fun _ : Fin N =>
        m + 1) :
    ev K (fun _ : Fin N => m + 1) w (ev K (fun _ : Fin N => m + 1) (w258180 p K m N A) P) =
      ev K (fun _ : Fin N => m + 1) z P := by
  rw [w968919 (ev K (fun _ : Fin N => m + 1) w)]
  refine DFunLike.congr_fun (w480998 fun l => ?_) P
  show WittVector.truncate (m + 1) (WittVector.map (ev K (fun _ : Fin N => m + 1) w : v129527 K _ →+* S)
      (∑ j, WittVector.map (C : K →+* v129527 K fun _ : Fin N => m + 1) (A l j) * w317477 p (fun _ : Fin N
          => m + 1) K j)) =
    WittVector.truncate (m + 1) (z l)
  rw [← hw l, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, w506877]
  congr 1
  exact w920867 (K := K) (dep := fun _ : Fin N => m + 1) w j

private theorem w526076 {N : ℕ} {A B : Matrix (Fin N) (Fin N) (WittVector p K)} (hAB :
    A * B = 1)
    {S : Type} [CommRing S] [Algebra K S] (z : w300491 p (Fin N) S) (l : Fin N) :
    ∑ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j
        k) * z k = z l := by
  have h1 : ∀ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B
      j k) * z k =
      ∑ k, WittVector.map (algebraMap K S) (A l j * B j k) * z k := by
    intro j
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ k, ∑ j, WittVector.map (algebraMap K S) (A l j * B j k) * z k =
      WittVector.map (algebraMap K S) ((A * B) l k) * z k := by
    intro k
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => h2 k, hAB]
  simp [Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S)), ite_mul]
end

theorem w829669 : w094305 := by
  intro p _ K _ N m P γ hP
  have key : ∀ a ∈ P.support,
      (Finsupp.weight (fun v : v973332 (fun _ : Fin N => m + 1) => p ^ v.1.2) a : ℝ) = γ * (p :
          ℝ) ^ m := by
    intro a ha
    have hd : v957260 p 1 a = γ := by
      rw [w548977, mem_restrictSupport_iff] at hP
      exact hP (Finset.mem_coe.2 ha)
    rw [w038633, hd]
  refine ⟨⌊γ * (p : ℝ) ^ m⌋₊, fun hP0 => ?_, fun S _ _ z x => ?_⟩
  · obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1
      hP0)
    rw [← key a ha, Nat.floor_natCast]
  · have hW : ∀ a ∈ P.support,
        Finsupp.weight (fun v : v973332 (fun _ : Fin N => m + 1) => p ^ v.1.2) a = ⌊γ * (p :
            ℝ) ^ m⌋₊ := by
      intro a ha
      rw [← key a ha, Nat.floor_natCast]
    have hz : ∀ a ∈ P.support,
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) (monomial a
            (P.coeff a)) =
          x ^ ⌊γ * (p : ℝ) ^ m⌋₊ * ev K (fun _ : Fin N => m + 1) z (monomial a (P.coeff a)) := by
      intro a ha
      have hm : (monomial a (P.coeff a) : v129527 K fun _ : Fin N => m +
          1) = P.coeff a • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, w258721, hW a ha, mul_smul_comm]
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hz

theorem w167097 : w172714 := by
  intro p _ K _ _ m N w139207 w557112 S _ _ z P
  have hu : IsUnit w139207.det := WittVector.isUnit_of_coeff_zero_ne_zero _ w557112
  exact w313758 w139207⁻¹ _ z (w526076 (Matrix.nonsing_inv_mul w139207 hu) z) P

end w403962.w560503
