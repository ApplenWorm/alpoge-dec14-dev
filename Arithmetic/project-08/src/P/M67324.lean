module
public import P.M44174
public import Q.M31110

@[expose] public section

noncomputable section
namespace w439130.V.v748001
open w357961 w357961.w560388.w846893 MvPolynomial

section w727006
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem w251555 : Monotone (w714333 p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => w606670.2 fun d hd => (w606670.1 hQ d hd).trans hab

theorem w386298 (c : K) : algebraMap K S c ∈ w714333 p K n x 0 := by
  classical
  refine ⟨C c, w606670.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [v957260]
    · exact absurd rfl hd
  · simp

theorem w732725 : (1 : S) ∈ w714333 p K n x 0 := by
  simpa using w386298 p K n x 1

theorem w346921 {a b : ℝ} {y z : S} (hy : y ∈ w714333 p K n x a) (hz : z ∈ w714333 p K n x b) :
    y * z ∈ w714333 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, w294710 hQ hR, by simp⟩

theorem w115614 {a : ℝ} {y : S} (hy : y ∈ w714333 p K n x a) (e : ℕ) :
    y ^ e ∈ w714333 p K n x (e * a) := by
  induction e with
  | zero => simpa using w732725 p K n x
  | succ e ih =>
    have h := w346921 p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem w421733 {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ w714333 p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ w714333 p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w251555 p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ w714333 p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using w732725 p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact w346921 p K n x (w115614 p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem w825008 (v : v973332 fun _ : η => n) : (X v : v129527 K fun _ : η => n) ∈ w271546 p (fun _ : η => n) K 1 (w269440 p v) :=
  w606670.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [v957260, Finsupp.weight_single]

theorem w870894 (l : η) : w130144 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, w825008 p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem w663776 (m : ℤ) : w130144 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact w386298 p K n x _

def w565369 : w548559.w560912 S where
  F z := (w714333 p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using w732725 p K n x
  mul := fun ha hb => by
    have h := w346921 p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem w404653 {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    w130144 p K n x c a ↔ w548559.w265716 (w565369 p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end w727006

theorem w953084 : w800262 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨w251555 p K n x, w732725 p K n x, fun a b y z => w346921 p K n x,
    w870894 p K n x, w663776 p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (w404653 p K n x hn).1 ha
      have hb' := (w404653 p K n x hn).1 hb
      exact ⟨(w404653 p K n x hn).2 (ha'.add hb'), (w404653 p K n x hn).2 ha'.v480196⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (w404653 p K n x hn).1 ha
      have hb' := (w404653 p K n x hn).1 hb
      exact (w404653 p K n x hn).2 ((ha'.mul hb').v712382 (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine w421733 p K n x (fun v : v973332 fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * w269440 p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : v973332 fun _ : η' => n => (c : ℝ) * w269440 p v) d = c * v957260 p 1 d := by
        rw [v957260, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (w606670.1 hQ d hd) (Nat.cast_nonneg c)

end w439130.V.v748001
