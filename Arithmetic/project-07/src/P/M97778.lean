module
public import P.M56690
public import Q.M31110

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

theorem w896042 {ι : Type} (ω : ι → ℝ) {γ γ' : ℝ} (h : γ ≤ γ') :
    w271546 p (fun _ : ι => n) K ω γ ≤ w271546 p (fun _ : ι => n) K ω γ' := by
  intro P hP
  exact w606670.2 fun a ha => (w606670.1 hP a ha).trans h

theorem w256534 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) : (C r : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_C] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (if_neg (Ne.symm h))
  subst h0
  simp [v957260]

def w919884 {ι : Type} (τ : ι → ℝ) (u : ℝ) : w548559.w560912 (w007973 K n ι) where
  F x := (w271546 p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : w007973 K n ι) ∈ w271546 p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact w256534 p K τ 1
  mul := fun {x y a b} ha hb => by
    show a * b ∈ w271546 p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact w294710 ha hb

theorem w393910 {ι : Type} (τ : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (w919884 p K n τ u).F := by
  intro x y hxy P hP
  exact w896042 p K n τ (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hP

theorem w526386 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (w007973 K n ι) r ∈ (w919884 p K n τ u).F 0 := by
  show algebraMap K (w007973 K n ι) r ∈ w271546 p _ K τ (((0 : ℤ) : ℝ) * u)
  rw [Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact w256534 p K τ r

theorem w097385 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀) (l : ι)
    {m : ℕ} (hm : m < n) :
    w548559.w265716 (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m (w317477 p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := lt_of_le_of_lt hj hm
  show (w317477 p (fun _ : ι => n) K l).coeff j ∈
    w271546 p _ K τ ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n))
  rw [show (w317477 p (fun _ : ι => n) K l).coeff j = MvPolynomial.X (⟨(l, j), hjn⟩ : v973332 fun _ : ι => n) by simp [w317477, hjn]; rfl]
  refine w606670.2 fun a ha => ?_
  classical
  have hs : a ∈ ({Finsupp.single (⟨(l, j), hjn⟩ : v973332 fun _ : ι => n) 1} : Finset _) := by
    rw [← MvPolynomial.support_X (R := K)]
    exact ha
  have h0 : a = Finsupp.single (⟨(l, j), hjn⟩ : v973332 fun _ : ι => n) 1 := Finset.mem_singleton.1 hs
  subst h0
  show Finsupp.weight (fun v : v973332 fun _ : ι => n => τ v.1.1 * w269440 p v)
    (Finsupp.single (⟨(l, j), hjn⟩ : v973332 fun _ : ι => n) 1) ≤ _
  refine (Finsupp.weight_single ..).trans_le ?_
  show (1 : ℕ) • (τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ≤ _
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by positivity
  rw [one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) hp
    _ = (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

theorem w522854 {σ S : Type} [CommRing S] [Algebra K S] {Φ : w548559.w560912 S}
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ} {x : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hx : ∀ i, w548559.w265716 Φ γ m (x i)) {P : MvPolynomial σ (WittVector p K)} {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    w548559.w265716 Φ (e * γ) m (eval₂Hom (WittVector.map (algebraMap K S)) x P) := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine w548559.w265716.v078602 fun a ha => ?_
  have w728137 : ∀ s : Finset σ, w548559.w265716 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, x i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w548559.w265716.v122109
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hx i).pow (a i)).mul ih).v712382 (by push_cast; ring)
  refine ((w548559.w265716.w220534 hK (P.coeff a)).mul (w728137 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

end

theorem w742928 : w790259 := by
  intro p _ K _ _ n α β den num c τ t₀ hden hnum ht₀ hτ j hj
  have hu : 0 ≤ t₀ * p / (p : ℝ) ^ n := by positivity
  have hm := w393910 p K n (ι := α ⊕ β) τ hu
  have hK := w526386 p K n (ι := α ⊕ β) τ (t₀ * p / (p : ℝ) ^ n)
  have huni : ∀ l, w548559.w265716 (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (w317477 p (fun _ : α ⊕ β => n) K l) :=
    fun l => w097385 p K n (fun l => (hτ l).2) l hj
  have hD : w548559.w265716 (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (w649324 p K n (β := β) den) :=
    w522854 p K hm hK zero_le_one (fun a => huni (.inl a)) hden
  have hW : ∀ l, w548559.w265716 (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) * 1) j
      (w092630 p K (fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a)) (num l)) :=
    fun l => w522854 p K hm hK zero_le_one (fun a => huni (.inl a)) (hnum l)
  refine ⟨?_, fun l => ?_⟩
  · have h : (w649324 p K n (β := β) den).coeff j ∈
        w271546 p _ K τ ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hD j le_rfl
    have e : ((((c : ℤ) * 1 * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h
  · have hrel : w548559.w265716 (w919884 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
        (rel p K n den num l) := by
      show w548559.w265716 _ _ j (w092630 p K (fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a)) den *
        w317477 p (fun _ : α ⊕ β => n) K (.inr l) -
        w092630 p K (fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a)) (num l))
      rw [sub_eq_add_neg]
      exact w548559.w265716.add ((hD.mul (huni (.inr l))).v712382 (by ring)) ((hW l).v480196.mono hm (by omega))
    have h : (rel p K n den num l).coeff j ∈
        w271546 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) := hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end w439130.w966260.w279396
