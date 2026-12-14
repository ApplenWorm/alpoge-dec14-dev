module
public import P.M56690

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

section w270899
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

theorem w504994 (ω : ι → ℝ) : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 :=
  w606670.2 fun a ha => by
    rw [← MvPolynomial.C_1] at ha
    rw [w548559.w204929.w431434 ha]
    simp [v957260]

theorem w260593 (ω : ι → ℝ) (x : K) : (C x : v129527 K dep) ∈ w548977 p dep K ω 0 :=
  w423200.2 fun a ha => by
    rw [w548559.w204929.w431434 ha]
    simp [v957260]

theorem w143506 [Nontrivial K] (v : v973332 dep) : (X v : v129527 K dep) ∈ w548977 p dep K 1 (w269440 p v) :=
  w423200.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [v957260, Finsupp.weight_single]

theorem w100168 {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (v129527 K dep)).coeff a ∈ w271546 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact w504994 ω
  · exact zero_mem _

variable (p K dep) in
def w352553 (σ : Type) (ω : ι → ℝ) (t : ℝ) : AddSubgroup (MvPolynomial σ (v129527 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ w271546 p dep K ω t}
  add_mem' {P Q} hP hQ a := by
    have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [h]; exact add_mem (hP a) (hQ a)
  zero_mem' a := by
    have h : (0 : MvPolynomial σ (v129527 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _
  neg_mem' {P} hP a := by
    have h : (-P).coeff a = -P.coeff a := by simp
    rw [h]; exact neg_mem (hP a)

omit [Fact p.Prime] in
theorem w058157 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (v129527 K dep)} :
    P ∈ w352553 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ w271546 p dep K ω t := Iff.rfl

variable (p K dep) in
def w779209 (σ : Type) (ω : ι → ℝ) (c : ℝ) : w548559.w560912 (MvPolynomial σ (v129527 K dep)) where
  F k := w352553 p K dep σ ω (c * k)
  one := w058157.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using w504994 (p := p) (K := K) (dep := dep) ω
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine w058157.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := w294710 (w058157.1 hP b.1) (w058157.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
def w511535 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) : w548559.w560912 (v129527 R dep) where
  F k := (w548977 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact w260593 1 1
  mul := by
    intro x y P Q hP hQ
    have h := w256183 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rw [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]
    exact h

theorem w333508 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : v129527 R dep} :
    P ∈ (w511535 p R dep c).F k ↔ P ∈ w548977 p dep R 1 (c * k) := Submodule.mem_toAddSubgroup _

end w270899

section Universal
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

theorem w795352 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    w548559.w265716 (w779209 p K dep (v973332 fun _ : κ => N) ω c) 0 m (w317477 p (fun _ : κ => N) (v129527 K dep) i) := by
  intro k _
  refine w058157.2 fun a => ?_
  simp only [w317477, WittVector.coeff_mk]
  split_ifs
  · simpa using w100168 (p := p) (K := K) (dep := dep) ω _ a
  · have h : (0 : MvPolynomial (v973332 fun _ : κ => N) (v129527 K dep)).coeff a = 0 := by simp
    rw [h]; exact zero_mem _

theorem w905101 [Nontrivial K] (N m : ℕ) (i : κ) :
    w548559.w265716 (w511535 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m (w317477 p (fun _ : κ => N) K i) := by
  intro k _
  rw [w333508]
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · have e : w269440 (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [w269440]; push_cast; ring
    rw [← e]
    exact w143506 _
  · exact zero_mem _

theorem w770865 {R : Type} [CommRing R] (m : ℕ) (c : ℝ) (Z : WittVector p R) :
    w548559.w265716 (w511535 p R dep c) 0 m (WittVector.map (C : R →+* v129527 R dep) Z) := by
  intro k _
  rw [w333508, WittVector.map_coeff]
  simpa using w260593 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

theorem w856272 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ) (Z : WittVector p (w007973 K (m + 1) ι))
    (w512847 : ∀ k < m + 1, Z.coeff k ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    w548559.w265716 (w779209 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : w007973 K (m + 1) ι →+* MvPolynomial σ (w007973 K (m + 1) ι)) Z) := by
  intro k hk
  refine w058157.2 fun a => ?_
  classical
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · have e : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) =
        γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)) := by
      push_cast; ring
    rw [e]
    exact w512847 k (by omega)
  · exact zero_mem _

theorem w305908 {n : ℕ} (r : w300491 p κ (w007973 K n ι)) (ω : ι → ℝ) (w γ' : ℝ)
    (P : v129527 (w007973 K n ι) fun _ : κ => n) (h1 : ∀ a, P.coeff a ∈ w271546 p (fun _ : ι => n) K ω γ')
    (h2 : P ∈ w548977 p (fun _ : κ => n) (w007973 K n ι) 1 w) :
    MvPolynomial.eval (fun v : v973332 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      w712334 p K n w r * w271546 p _ K ω γ' := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, w423200.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact w423200.1 h2 a ha
  · show MvPolynomial.aeval (fun v : v973332 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

theorem w642611 {m : ℕ} (r : w300491 p κ (w007973 K (m + 1) ι)) (i : κ) (Z : WittVector p (w007973 K (m + 1) ι))
    {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j = MvPolynomial.eval (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      ((w317477 p (fun _ : κ => m + 1) (w007973 K (m + 1) ι) i *
        WittVector.map (C : w007973 K (m + 1) ι →+* v129527 (w007973 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff j) := by
  rw [← WittVector.map_coeff, map_mul]
  have w512847 : WittVector.map (MvPolynomial.eval fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (WittVector.map (C : w007973 K (m + 1) ι →+* v129527 (w007973 K (m + 1) ι) fun _ : κ => m + 1) Z) = Z := by
    ext k
    simp [WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k = (WittVector.map
      (MvPolynomial.eval fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (w317477 p (fun _ : κ => m + 1) (w007973 K (m + 1) ι) i)).coeff k := by
    intro k hk
    rw [WittVector.map_coeff]
    have hk' : k < m + 1 := by omega
    show (r i).coeff k = MvPolynomial.eval (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (if h : k < m + 1 then
        (X (⟨(i, k), h⟩ : v973332 fun _ : κ => m + 1) : v129527 (w007973 K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : v973332 fun _ : κ => m + 1)).symm
  rw [w512847]
  refine w548559.w763967.1 ?_ j hj
  rw [map_mul, map_mul, w548559.w763967.2 hY]

end Evaluation

theorem w966992 : w186466 := by
  intro p _ K _ _ n ι κ r i Z ω γ w512847 j hj
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (w795352 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1) m ω
    (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (w856272 m (v973332 fun _ : κ => m + 1) ω γ Z w512847) j hj'
  have h2 := (w905101 (p := p) (K := w007973 K (m + 1) ι) (m + 1) m i).mul
    (w770865 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z) j hj'
  rw [w642611 r i Z hj']
  have e1 : γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)) * ((((0 : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) =
      γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
    push_cast; ring
  have e2 : (p : ℝ) / (p : ℝ) ^ (m + 1) * ((((1 : ℤ) + 0) * (p : ℤ) ^ j : ℤ) : ℝ) =
      (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) := by
    push_cast; ring
  rw [w333508, e2] at h2
  have w860464 := w058157.1 h1
  rw [e1] at w860464
  exact w305908 r ω _ _ _ w860464 h2

end w439130.w966260.w279396
