import P.M21775
import P.M85772
import P.M09450

noncomputable section
namespace w439130.Flat.One
open w357961 w357961.w560388.w846893 MvPolynomial v896959 w439130.w906888
open w439130.w000119.w851393 (w434807 w685179)

namespace w154991

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (p K ι m) in
def w366165 (ω : ι → ℝ) (lam : ℝ) (x : WittVector p (v129527 K (w651650 ι m))) : Prop :=
  ∀ j ≤ m, x.coeff j ∈ w271546 p (w651650 ι m) K ω (lam * p ^ j / p ^ m)

theorem w579604 {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K (w651650 ι m)} (h : Q ∈ w271546 p (w651650 ι m) K ω γ)
    (hγ : γ ≤ γ') : Q ∈ w271546 p (w651650 ι m) K ω γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hγ

theorem w366165.mono {ω : ι → ℝ} {lam w952561 : ℝ} {x : WittVector p (v129527 K (w651650 ι m))}
    (h : w366165 p K ι m ω lam x) (hle : lam ≤ w952561) : w366165 p K ι m ω w952561 x := fun j hj =>
  w579604 (h j hj) (by gcongr)

variable {ω : ι → ℝ}

theorem w366165.mul (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (v129527 K (w651650 ι m))}
    (w605702 : 0 ≤ lam) (w952903 : 0 ≤ mu) (hx : w366165 p K ι m ω lam x) (hy : w366165 p K ι m ω mu y) :
    w366165 p K ι m ω (lam + mu) (x * y) := fun j hj =>
  ((hW p K (w651650 ι m) m ω hω).1 x y lam mu w605702 w952903 hx hy j hj).1

theorem w366165.add (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (v129527 K (w651650 ι m))}
    (w605702 : 0 ≤ lam) (w952903 : 0 ≤ mu) (hx : w366165 p K ι m ω lam x) (hy : w366165 p K ι m ω mu y) :
    w366165 p K ι m ω (max lam mu) (x + y) := fun j hj =>
  ((hW p K (w651650 ι m) m ω hω).1 x y lam mu w605702 w952903 hx hy j hj).2.1

theorem w366165.v121055 (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam mu : ℝ} {x y : WittVector p (v129527 K (w651650 ι m))}
    (w605702 : 0 ≤ lam) (w952903 : 0 ≤ mu) (hx : w366165 p K ι m ω lam x) (hy : w366165 p K ι m ω mu y) :
    w366165 p K ι m ω (max lam mu) (x - y) := fun j hj =>
  ((hW p K (w651650 ι m) m ω hω).1 x y lam mu w605702 w952903 hx hy j hj).2.2

theorem w366165.const (hW : w685179) (hω : ∀ l, 0 ≤ ω l) (c : WittVector p K) :
    w366165 p K ι m ω 0 (WittVector.map C c) := fun j _ => by
  simpa using (hW p K (w651650 ι m) m ω hω).2.2.1 c j

theorem w366165.w317477 (hW : w685179) (hω : ∀ l, 0 ≤ ω l) (l : ι) :
    w366165 p K ι m ω (ω l) (w317477 p (w651650 ι m) K l) :=
  (hW p K (w651650 ι m) m ω hω).2.2.2 l rfl

theorem w366165.w742607 (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (w605702 : 0 ≤ lam) {c : v129527 K (w651650 ι m)}
    (hc : c ∈ w271546 p (w651650 ι m) K ω (lam / p ^ m)) : w366165 p K ι m ω lam (WittVector.teichmuller p c) :=
  (hW p K (w651650 ι m) m ω hω).2.1 c lam w605702 hc

omit [Fact p.Prime] in
theorem w366165.v925346 {lam : ℝ} {x : WittVector p (v129527 K (w651650 ι m))} (h : w366165 p K ι m ω lam x) :
    x.coeff 0 ∈ w271546 p (w651650 ι m) K ω (lam / p ^ m) := by
  simpa using h 0 (Nat.zero_le m)

theorem w366165.pow (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (w605702 : 0 ≤ lam)
    {x : WittVector p (v129527 K (w651650 ι m))} (hx : w366165 p K ι m ω lam x) (n : ℕ) :
    w366165 p K ι m ω (n * lam) (x ^ n) := by
  induction n with
  | zero =>
    have h1 := w366165.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact ih.mul hW hω (by positivity) w605702 hx

theorem w366165.v227210 (hW : w685179) (hω : ∀ l, 0 ≤ ω l) {lam : ℝ} (w605702 : 0 ≤ lam) {τ' : Type}
    (s : Finset τ') (f : τ' → WittVector p (v129527 K (w651650 ι m))) (hf : ∀ i ∈ s, w366165 p K ι m ω lam (f i)) :
    w366165 p K ι m ω (s.card * lam) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := w366165.const (ι := ι) (m := m) hW hω (1 : WittVector p K)
    simpa using h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_one_mul, add_comm]
    exact (hf a (Finset.mem_insert_self a s)).mul hW hω w605702 (by positivity)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Degrees

section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

theorem w003493 [CharP K p] (hInv : w434807) (y : WittVector p (v129527 K (w651650 ι m))) :
    ∃ w : WittVector p (v129527 K (w651650 ι m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      ∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) → w366165 p K ι m ω lam y →
        w366165 p K ι m ω (m * lam) w := by
  classical
  obtain ⟨w, h1, h2, -⟩ := hInv p K (w651650 ι m) m y
  exact ⟨w, h1, fun ω lam w605702 hω hy j hj => h2 ω lam w605702 hω hy j hj⟩

end Algebra

section w205629
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}

variable (ι m) in
abbrev w057773 (y : ι) : v973332 (w651650 ι m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem w215967 (y : ι) (N : ℕ) :
    w199037 p (w651650 ι m) K (X y) ^ N =
      monomial (Finsupp.single (w057773 ι m y) (p ^ m * N)) 1 := by
  have h : w199037 p (w651650 ι m) K (X y) = X (w057773 ι m y) ^ p ^ m := by
    simp [w199037, w317477, w651650, w057773]
  rw [h, ← pow_mul, X_pow_eq_monomial]

omit [Fact p.Prime] in
theorem w001762 [Fact p.Prime] (y : ι) (N : ℕ) (ω : ι → ℝ) :
    v957260 p ω (Finsupp.single (w057773 ι m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_single, nsmul_eq_mul]
  simp only [w269440, w651650, w057773]
  push_cast
  field_simp
  ring

theorem w059951 (ω : ι → ℝ) (y : ι) : w199037 p (w651650 ι m) K (X y) ∈ w271546 p (w651650 ι m) K ω (ω y) := by
  have h := w215967 (p := p) (K := K) (m := m) y 1
  rw [pow_one] at h
  rw [h]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), w001762]
  simp

theorem w617585 (y : ι) (N : ℕ) {Q R : v129527 K (w651650 ι m)} (ω : ι → ℝ) (γ : ℝ)
    (hQ : Q = w199037 p (w651650 ι m) K (X y) ^ N * R) (hmem : Q ∈ w271546 p (w651650 ι m) K ω γ) :
    R ∈ w271546 p (w651650 ι m) K ω (γ - N * ω y) := by
  rw [w271546, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (w057773 ι m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, w215967, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have w795580 : v957260 p ω (Finsupp.single (w057773 ι m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [w763942, w001762] at w795580
  show v957260 p ω a ≤ γ - N * ω y
  linarith

end w205629

end w154991
end w439130.Flat.One
