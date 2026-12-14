import P.M16729

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

section w270899

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

private theorem w260593 (ω : ι → ℝ) (x : K) : (C x : v129527 K dep) ∈ w548977 p dep K ω 0 :=
  w423200.2 fun a ha => by
    rw [w146448 ha]
    simp [v957260]

private theorem w824468 [Nontrivial K] (v : v973332 dep) :
    (X v : v129527 K dep) ∈ w548977 p dep K 1 (w269440 p v) :=
  w423200.2 fun a ha => by
    classical
    rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
    subst ha
    simp [v957260, Finsupp.weight_single]

private theorem w066983 {σ : Type} (ω : ι → ℝ) (v : σ) (a : σ →₀ ℕ) :
    (X v : MvPolynomial σ (v129527 K dep)).coeff a ∈ w271546 p dep K ω 0 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact w860551 le_rfl
  · exact zero_mem _

variable (p K dep) in
private def w149956 (σ : Type) (ω : ι → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ (v129527 K dep)) where
  carrier := {P | ∀ a, P.coeff a ∈ w271546 p dep K ω t}
  add_mem' hP hQ a := by simpa using add_mem (hP a) (hQ a)
  zero_mem' a := by simp
  neg_mem' hP a := by simpa using neg_mem (hP a)

omit [Fact p.Prime] in
private theorem w357944 {σ : Type} {ω : ι → ℝ} {t : ℝ} {P : MvPolynomial σ (v129527 K dep)} :
    P ∈ w149956 p K dep σ ω t ↔ ∀ a, P.coeff a ∈ w271546 p dep K ω t := Iff.rfl

variable (p K dep) in
private def w322290 (σ : Type) (ω : ι → ℝ) (c : ℝ) :
    w548559.w560912 (MvPolynomial σ (v129527 K dep)) where
  F k := w149956 p K dep σ ω (c * k)
  one := w357944.2 fun a => by
    classical
    rw [← MvPolynomial.C_1, MvPolynomial.coeff_C]
    split_ifs
    · simpa using w860551 (p := p) (K := K) (dep := dep) (ω := ω) le_rfl
    · exact zero_mem _
  mul := by
    classical
    intro x y P Q hP hQ
    refine w357944.2 fun a => ?_
    rw [MvPolynomial.coeff_mul]
    refine sum_mem fun b _ => ?_
    have h := w294710 (w357944.1 hP b.1) (w357944.1 hQ b.2)
    rwa [← mul_add, ← Int.cast_add] at h

variable (p) in
private def w974985 (R : Type) [CommRing R] (dep : ι → ℕ) (c : ℝ) :
    w548559.w560912 (v129527 R dep) where
  F k := (w548977 p dep R 1 (c * k)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup, Int.cast_zero, mul_zero, ← MvPolynomial.C_1]
    exact w260593 1 1
  mul hP hQ := by
    have h := w256183 ((Submodule.mem_toAddSubgroup _).1 hP) ((Submodule.mem_toAddSubgroup _).1 hQ)
    rwa [Submodule.mem_toAddSubgroup, Int.cast_add, mul_add]

private theorem w438685 {R : Type} [CommRing R] {c : ℝ} {k : ℤ} {P : v129527 R dep} :
    P ∈ (w974985 p R dep c).F k ↔ P ∈ w548977 p dep R 1 (c * k) :=
  Submodule.mem_toAddSubgroup _

end w270899

section Universal

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ}

private theorem w824394 (N m : ℕ) (ω : ι → ℝ) (c : ℝ) (i : κ) :
    w548559.w265716 (w322290 p K dep (v973332 fun _ : κ => N) ω c) 0 m
      (w317477 p (fun _ : κ => N) (v129527 K dep) i) := by
  classical
  intro k _
  refine w357944.2 fun a => ?_
  simp only [w317477, WittVector.coeff_mk]
  split_ifs
  · simpa using w066983 (p := p) (K := K) (dep := dep) ω _ a
  · simp

private theorem w632366 [Nontrivial K] (N m : ℕ) (i : κ) :
    w548559.w265716 (w974985 p K (fun _ : κ => N) ((p : ℝ) / (p : ℝ) ^ N)) 1 m
      (w317477 p (fun _ : κ => N) K i) := by
  intro k _
  rw [w438685]
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · have e : w269440 (dep := fun _ : κ => N) p ⟨(i, k), h⟩ =
        (p : ℝ) / (p : ℝ) ^ N * (((1 : ℤ) * (p : ℤ) ^ k : ℤ) : ℝ) := by
      simp only [w269440]
      push_cast
      ring
    rw [← e]
    exact w824468 _
  · exact zero_mem _

private theorem w563466 {R : Type} [CommRing R] (m : ℕ) (c : ℝ)
    (Z : WittVector p R) :
    w548559.w265716 (w974985 p R dep c) 0 m (WittVector.map (C : R →+* v129527 R dep) Z) := by
  intro k _
  rw [w438685, WittVector.map_coeff]
  simpa using w260593 (p := p) (dep := dep) 1 (Z.coeff k)

end Universal

section Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type}

private theorem w381765 (m : ℕ) (σ : Type) (ω : ι → ℝ) (γ : ℝ)
    (Z : WittVector p (w759676.w330045 K (m + 1) ι))
    (w512847 : ∀ k < m + 1, Z.coeff k ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (k + 1) / (p : ℝ) ^ (m + 1)))) :
    w548559.w265716
      (w322290 p K (fun _ : ι => m + 1) σ ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1)))) 1 m
      (WittVector.map (C : w759676.w330045 K (m + 1) ι →+* MvPolynomial σ
          (w759676.w330045 K (m + 1) ι)) Z) := by
  classical
  intro k hk
  refine w357944.2 fun a => ?_
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs
  · convert w512847 k (by omega) using 2
    push_cast
    ring
  · exact zero_mem _

private theorem w372008 {n : ℕ} (r : w300491 p κ (w759676.w330045 K n ι))
    (ω : ι → ℝ) (w γ : ℝ) (P : v129527 (w759676.w330045 K n ι) fun _ : κ => n)
    (h1 : ∀ a, P.coeff a ∈ w271546 p (fun _ : ι => n) K ω γ)
    (h2 : P ∈ w548977 p (fun _ : κ => n) (w759676.w330045 K n ι) 1 w) :
    MvPolynomial.eval (fun v : v973332 (fun _ : κ => n) => (r v.1.1).coeff v.1.2) P ∈
      w523061 p K n w r * w271546 p _ K ω γ := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mul_comm (P.coeff a)]
  refine Submodule.mul_mem_mul ⟨monomial a 1, w423200.2 fun b hb => ?_, ?_⟩ (h1 a)
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)]
    exact w423200.1 h2 a ha
  · change MvPolynomial.aeval (fun v : v973332 (fun _ : κ => n) => (r v.1.1).coeff v.1.2)
      (monomial a (1 : K)) = _
    rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    rfl

private theorem w642611 {m : ℕ} (r : w300491 p κ (w759676.w330045 K (m + 1) ι)) (i : κ)
    (Z : WittVector p (w759676.w330045 K (m + 1) ι)) {j : ℕ} (hj : j ≤ m) :
    (r i * Z).coeff j =
      MvPolynomial.eval (fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
        ((w317477 p (fun _ : κ => m + 1) (w759676.w330045 K (m + 1) ι) i *
          WittVector.map (C : w759676.w330045 K (m + 1) ι →+*
            v129527 (w759676.w330045 K (m + 1) ι) fun _ : κ => m + 1) Z).coeff
            j) := by
  set e := MvPolynomial.eval fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2
  rw [← WittVector.map_coeff, map_mul]
  have w512847 : WittVector.map e (WittVector.map C Z) = Z := by
    ext k
    simp [e, WittVector.map_coeff]
  have hY : ∀ k ≤ m, (r i).coeff k =
      (WittVector.map e
        (w317477 p (fun _ : κ => m + 1) (w759676.w330045 K (m + 1) ι) i)).coeff k := by
    intro k hk
    have hk' : k < m + 1 := by omega
    rw [WittVector.map_coeff]
    change (r i).coeff k = e (if h : k < m + 1 then
      (X (⟨(i, k), h⟩ : v973332 fun _ : κ => m + 1) :
        v129527 (w759676.w330045 K (m + 1) ι) fun _ : κ => m + 1) else 0)
    simp only [hk', ↓reduceDIte]
    exact (MvPolynomial.eval_X (f := fun v : v973332 (fun _ : κ => m + 1) => (r v.1.1).coeff v.1.2)
      (⟨(i, k), hk'⟩ : v973332 fun _ : κ => m + 1)).symm
  rw [w512847]
  refine w548559.w763967.1 ?_ j hj
  rw [map_mul, map_mul, w548559.w763967.2 hY]

end Evaluation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

omit [CharP K p] in
theorem w338903 {ι κ : Type}
    (r : w300491 p κ (w759676.w330045 K n ι)) (i : κ)
    {Z : WittVector p (w759676.w330045 K n ι)} {ω : ι → ℝ} {γ : ℝ}
    (w512847 : ∀ j < n, Z.coeff j ∈ w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (r i * Z).coeff j ∈ w523061 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r *
      w271546 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hj' : j ≤ m := by omega
  have h1 := (w824394 (p := p) (K := K) (dep := fun _ : ι => m + 1) (m + 1)
    m ω (γ * ((p : ℝ) / (p : ℝ) ^ (m + 1))) i).mul
    (w381765 m (v973332 fun _ : κ => m + 1) ω γ Z w512847) j hj'
  have h2 := (w632366 (p := p) (K := w759676.w330045 K (m + 1) ι)
      (m + 1) m i).mul
    (w563466 (dep := fun _ : κ => m + 1) m ((p : ℝ) / (p : ℝ) ^ (m + 1)) Z)
    j hj'
  rw [w642611 r i Z hj']
  refine w372008 r ω _ _ _ (fun a => ?_) ?_
  · convert w357944.1 h1 a using 2
    push_cast
    ring
  · convert w438685.1 h2 using 2
    push_cast
    ring

theorem w575532 {α β : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) {j : ℕ}
    (hj : j < n) :
    (v805014 p K n den num (.inr l)).coeff j ∈
      w523061 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (w759676.w008463 p K n den num)
          *
        w271546 p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hD : ∀ j < n, (w258511 p K n (β := β) den).coeff j ∈
      w271546 p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := fun j hj => by
    simpa using w448792 (n := n) (β := β) den (τ := 1) hden zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) hj
  exact w338903 _ _
    (fun j hj => w786677 hD hj) hj

end w403962.w785832
