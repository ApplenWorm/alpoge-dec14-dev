import P.M10167
import P.M04477
import P.M48956
import P.M81211

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w068351

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w265441 {m N₀ D : ℕ} {P : v129527 K (w158898 2 (m + 1))}
    (hP : P.IsWeightedHomogeneous (w724118 p (w158898 2 (m + 1))) N₀) (hN : N₀ ≤ p ^ m * D) :
    P ∈ w271546 p _ K 1 D := by
  refine w606670.2 fun a ha => ?_
  have hw : Finsupp.weight (w724118 p (w158898 2 (m + 1))) a = N₀ := hP (mem_support_iff.1 ha)
  have hw' : (N₀ : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * (p : ℝ) ^ v.1.2 := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    push_cast
    simp [w724118, smul_eq_mul]
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [w538738.w166392]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← hw', div_le_iff₀ w527694]
  have : ((N₀ : ℕ) : ℝ) ≤ ((p ^ m * D : ℕ) : ℝ) := Nat.cast_le.2 hN
  push_cast at this
  linarith

theorem w413573 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {I : Submodule K (v129527 K dep)} {A B : ℝ}
    {s t : v129527 K dep} (hs : s ∈ w271546 p dep K ω B) (ht : t ∈ I * w271546 p dep K ω A) :
    s * t ∈ I * w271546 p dep K ω (A + B) := by
  induction ht using Submodule.mul_induction_on' with
  | mem_mul_mem i hi u hu =>
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [mul_comm]; exact w294710 hu hs)
  | add x _ z _ hx hz =>
    rw [mul_add]
    exact add_mem hx hz

end w068351

end w439130.w000119.w851393

end

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w434807

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ)

def w401529 (m : ℕ) (ω : ι → ℝ) (lam : ℝ) : w548559.w560912 (v129527 K dep) where
  F γ := (w271546 p dep K ω (γ * lam / p ^ m)).toAddSubgroup
  one := by
    have h := w539713 (p := p) (dep := dep) (K := K) (ω := ω) (Q := 0)
        (zero_mem (w271546 p dep K ω 0)) 0
    simpa using h
  mul := fun {x y a b} ha hb => by
    have h := w294710 (p := p) ha hb
    show a * b ∈ w271546 p dep K ω (((x + y : ℤ) : ℝ) * lam / p ^ m)
    convert h using 2
    push_cast
    ring

def w970900 (u : v973332 dep) : w548559.w560912 (v129527 K dep) where
  F _ :=
    { carrier := {P | u ∉ P.vars}
      add_mem' := fun {a b} ha hb h => by
        classical
        exact (Finset.mem_union.1 (vars_add_subset a b h)).elim ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa [vars_neg] using ha }
  one := by simp
  mul := fun {_ _ a b} ha hb h => by
    classical
    exact (Finset.mem_union.1 (vars_mul a b h)).elim ha hb

end w434807

theorem w001938 : w434807 := by
  intro p _ K _ _ ι dep m y
  refine ⟨w439130.w966260.w279396.w588920 (m + 1) y, ?_, ?_, ?_⟩
  · rw [w439130.w966260.w279396.w751048]
    exact congrArg _ (map_pow _ _ _).symm
  · intro ω lam _ _ hy j hj
    have hI : w548559.w265716 (w434807.w401529 p K dep m ω lam) 1 m y := fun i hi => by
      show y.coeff i ∈ w271546 p dep K ω _
      convert hy i hi using 2
      push_cast
      ring
    have h := w439130.w966260.w279396.w714471 (m + 1) hI j hj
    change _ ∈ w271546 p dep K ω _ at h
    convert h using 2
    push_cast
    ring
  · intro u hu j hj
    exact w439130.w966260.w279396.w714471 (Φ := w434807.w970900 K dep u) (m + 1) (D := y)
        (fun i hi => hu i hi) j hj

end w439130.w000119.w851393

end

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w633151

section w206673
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w333856 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) :
    Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w616815 (ω : ι → ℝ) (c : K) : algebraMap K (v129527 K dep) c ∈ w271546 p dep K ω 0 := by
  have h := w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem w057133 (N : Submodule K (v129527 K dep)) {c c' : ℝ} (h : c ≤ c') {x : v129527 K dep}
    (hx : x ∈ N * w271546 p dep K 1 c) : x ∈ N * w271546 p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ w573381 => Submodule.mul_mem_mul hu (w333856 h w573381)) hx

omit [Fact p.Prime] in
theorem w489528 (N N' : Submodule K (v129527 K dep)) {c : ℝ} {x : v129527 K dep}
    (hx : x ∈ N * w271546 p dep K 1 c) :
    x ∈ (N' ⊔ N) * w271546 p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ w573381 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) w573381) hx

theorem w413573 (N : Submodule K (v129527 K dep)) {c c' : ℝ} {x y : v129527 K dep}
    (hx : x ∈ N * w271546 p dep K 1 c) (hy : y ∈ w271546 p dep K 1 c') :
        x * y ∈ N * w271546 p dep K 1 (c + c') := by
  have h : N * w271546 p dep K 1 c * w271546 p dep K 1 c' ≤ N * w271546 p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v w573381 =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => w294710 hf hg) w573381)
  exact h (Submodule.mul_mem_mul hx hy)

theorem w424223 {x y : v129527 K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ w271546 p dep K 1 c)
    (hy : y ∈ w271546 p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ w271546 p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine w333856 ?_ (w294710 (w539713 hx i) (w539713 hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end w206673

theorem w601485 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * w507319 r s l m + w182598 q m * w798814 s l m +
        w798814 s l m * (w182598 q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ w153624 q r s l m κ := by
  unfold w153624
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : w507319 r s l m ≤ w355979 m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : w798814 s l m ≤ w355979 m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (w355979 m * l) ≤ w839360 s l m := by
    unfold w839360 v258190
    nlinarith [Nat.zero_le (w355979 m * s)]
  have w807921 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have w176271 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * w507319 r s l m ≤ r ^ 4 * w839360 s l m := by
    calc 2 * w507319 r s l m ≤ r * (2 * (w355979 m * l)) := by nlinarith
      _ ≤ r ^ 4 * w839360 s l m := Nat.mul_le_mul w807921 hC
  have h2 : w798814 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * w839360 s l m := by
    calc w798814 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ w355979 m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (w355979 m * l)) := by ring
      _ ≤ r ^ 4 * w839360 s l m := Nat.mul_le_mul_left _ hC
  have h3 : w798814 s l m ≤ r ^ 4 * w839360 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ w176271)
  set Y := w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1) with hY
  have hY' : w318563 1 q s l m κ (1 + 1) = 64 * (w701306 q s l m + κ + 1) := by
    simp [w318563, w649541]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have w722820 : r ^ 4 * w839360 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * w839360 s l m ≤ q * r ^ 4 * w839360 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have w594193 : w701306 q s l m + κ ≤ q * r ^ 4 * Y :=
      (show w701306 q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : w182598 q m * w798814 s l m = w701306 q s l m := rfl
  have e : w798814 s l m * (w182598 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      w701306 q s l m + w798814 s l m * ((r ^ 2 + 1) * r ^ 2) + w798814 s l m := by
    rw [← hA]; ring
  rw [hA, e, show w336478 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold w336478; ring]
  omega

end w633151

end w439130.w000119.w851393

end

end

section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

namespace w167634

section w225906
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem w282860 {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω x) (h : x ≤ y) :
    Q ∈ w271546 p dep K ω y :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w398150 {M M' N N' : Submodule K (v129527 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : v129527 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem w579604 {x y : ℝ} (h : x ≤ y) : w271546 p dep K ω x ≤ w271546 p dep K ω y :=
  fun _ hQ => w282860 hQ h

end w225906

section w427422
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w786542 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    w199037 p (fun _ : ι => m + 1) K (X y) ∈ w271546 p (fun _ : ι => m + 1) K 1 1 := by
  simpa using w270500.w123060 (w952297 (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

end w427422

section w502347
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact p.Prime] in
theorem w444601 {ι κ φ : Type} {n k : ℕ} {rr : w300491 p κ (v129527 K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → v129527 K fun _ : ι => n} {j : ℕ} {x : v129527 K fun _ : ι => n}
    (h1 : x ∈ w271546 p (fun _ : ι => n) K 1 k) (h2 : x ∈ w271546 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ w783971 p K n k rr ⊔ w439130.null p K n k rr τ γ U j) *
      w271546 p (fun _ : ι => n) K 1 k) :
    x ∈ w439130.null p K n k rr τ γ U (j + 1) := by
  rw [w439130.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

end w502347

theorem w562369 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * w336478 1 q r s l m κ ≤ w336478 d q r s l m κ ∧
    2 * w153624 q r s l m κ + w507319 r s l m + κ + w701306 q s l m ≤ w336478 1 q r s l m κ / 2 ∧
    w798814 s l m + 2 * w153624 q r s l m κ ≤ w336478 1 q r s l m κ := by
  have hB : w318563 1 q s l m κ (1 + 1) ≤ w318563 d q s l m κ (d + 1) := by
    simp only [w318563]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num)
        (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ w318563 1 q s l m κ (1 + 1) := by
    simp only [w318563, w649541]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : w798814 s l m ≤ w701306 q s l m := by
    unfold w701306 w182598; exact Nat.le_mul_of_pos_left _ (by positivity)
  have w528517 : w507319 r s l m ≤ r * w839360 s l m := by
    have h1 : w507319 r s l m ≤ r * (w355979 m * l) := by
      unfold w507319
      calc w355979 m * ((r - 1) * l - (s + 1) * r) ≤ w355979 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (w355979 m * l) := by ring
    have h2 : w355979 m * l ≤ w839360 s l m := by
      unfold w839360 v258190
      have e : 2 * w355979 m * (l + s) = w355979 m * l + (w355979 m * l + 2 * w355979 m * s) := by ring
      calc w355979 m * l ≤ 2 * w355979 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * w355979 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1) with hX₁
  have w807921 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have w523364 : w507319 r s l m ≤ r ^ 4 * X₁ := w528517.trans (Nat.mul_le_mul w807921 (by omega))
  have w940141 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have w158248 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : w336478 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [w336478, hX₁]; ring
  have hSd : w336478 d q r s l m κ = 100 * d * q * r ^ 4 *
      (w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ
        (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold w153624; rw [hS1]; omega
  · unfold w153624; rw [hS1]; omega

end w167634

end w439130.w000119.w851393

end

end
