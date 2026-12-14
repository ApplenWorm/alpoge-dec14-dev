import P.M67765
import Q.M54411
import Q.M31110

section

noncomputable section
namespace w439130.w966260.w279396
open w548559 w439130.w966260.Core

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w289134 {n : ℕ} (a x : WittVector p S) (hx : w582300.Z n x) {j : ℕ}
    (hj : j < n) :
    (a - x).coeff j = a.coeff j := by
  have ht : WittVector.truncate n (a - x) = WittVector.truncate n a := by
    have h0 : WittVector.truncate n x = 0 := by
      ext i
      rw [WittVector.coeff_truncate, hx i i.2, TruncatedWittVector.coeff_zero]
    rw [map_sub, h0, sub_zero]
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) ht
  simpa only [WittVector.coeff_truncate] using this

theorem w658459 [CharP S p] {E : WittVector p S} (hE : E.coeff 0 = 0) (k : ℕ) :
    w582300.Z k (E ^ k) := by
  induction k with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rw [pow_succ]
    exact w582300.Z.mul ih fun j hj => by rw [Nat.lt_one_iff.mp hj]; exact hE

private theorem w544166 (n : ℕ) (D : WittVector p S) :
    D * w588920 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have hinv : w588920 n D = ∑ k ∈ Finset.range n,
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ k *
      WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) := by
    unfold w588920
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
    ring
  have h := geom_sum₂_mul (-(D - WittVector.teichmuller p (D.coeff 0)))
      (WittVector.teichmuller p (D.coeff 0)) n
  rw [hinv]
  generalize WittVector.teichmuller p (D.coeff 0) = T at h ⊢
  generalize ∑ k ∈ Finset.range n, (-(D - T)) ^ k * T ^ (n - 1 - k) = s at h ⊢
  generalize hE : D - T = E at h ⊢
  linear_combination (-1 : WittVector p S) * h + s * hE

end w439130.w966260.w279396

open w439130.w966260.w279396 in
theorem w439130.w966260.w279396.w187048 : w439130.w966260.w279396.w126998 := by
  intro p _ S _ _ n D j hj
  rw [w544166, neg_pow (D - WittVector.teichmuller p (D.coeff 0))]
  refine w289134 _ _ ?_ hj
  have hE : (D - WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0 := by
    change WittVector.constantCoeff (D - WittVector.teichmuller p (D.coeff 0)) = 0
    rw [map_sub]
    change D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0 = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self]
  simpa using w548559.w582300.Z.mul (i := 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
      (w658459 hE n)

end

end

section

noncomputable section
namespace w439130.w966260.w279396
open w357961.w560388.w846893 w439130.w966260.v542217 w439130.w966260.Core

def w846009 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    w548559.w560912 (w007973 K n ι) where
  F x := (w271546 p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : w007973 K n ι) ∈ w271546 p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using w539713 (Submodule.zero_mem (w271546 p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ w271546 p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact w294710 ha hb

theorem w701792 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : w548559.w265716 Φ 1 m D) : w548559.w265716 Φ ((n : ℤ) - 1) m (w588920 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : w548559.w265716 Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := w548559.w265716.w742607 h0
  have hs : w548559.w265716 Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.v480196
  have hneg : w548559.w265716 Φ 0 m (-1 : WittVector p S) := (w548559.w265716.v122109 (Φ := Φ) (m := m)).v480196
  refine w548559.w265716.v078602 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).v712382 (by omega)

theorem w914084 : w347211 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have w468990 : w548559.w265716 (w846009 p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ w271546 p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := w701792 n w468990
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (w588920 n D).coeff j ∈
      w271546 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.v480196 j (by omega)
    change (-w588920 n D).coeff j ∈
      w271546 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end w439130.w966260.w279396

end

end

section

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

theorem w256534 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (r : K) :
    (C r : v129527 K dep) ∈ w271546 p dep K ω 0 := by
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
  rw [show (w317477 p (fun _ : ι => n) K l).coeff j =
      MvPolynomial.X (⟨(l, j), hjn⟩ : v973332 fun _ : ι => n) by simp [w317477, hjn]; rfl]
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
    (hm : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} {γ : ℤ}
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
        w271546 p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n)) :=
                hrel j le_rfl
    have e : (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ)) : ℝ) * (t₀ * p / (p : ℝ) ^ n) =
        t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
      push_cast
      ring
    rwa [e] at h

end w439130.w966260.w279396

end

end
