import P.M64798

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

section expansion
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

private theorem w656950 {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (φ : S →+* S') (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (w759676.w092630 p K x P) = w759676.w092630 p K
        (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (w759676.w092630 p K x) =
      w759676.w092630 p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [w759676.w092630, WittVector.map_coeff, hφ]
    · simp [w759676.w092630]
  exact RingHom.congr_fun e P

private theorem w369626 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K)) {j : ℕ} (hj : j < N) :
    (w759676.w092630 p K x P).coeff j = (w759676.w092630 p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (w759676.w092630 p K x) =
      (WittVector.truncate N).comp (w759676.w092630 p K x') :=
    MvPolynomial.ringHom_ext
        (fun w => by simp [w759676.w092630]) fun i => by simpa [w759676.w092630] using h i
  exact w711854.w763967.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
private def w163124 : w300491 p ι (v129527 (w759676.w330045 K n ι) fun _ : ι => n) :=
  w300491.map (C : w759676.w330045 K n ι →+* v129527 (w759676.w330045 K n ι)
      fun _ : ι => n) (w317477 p (fun _ : ι => n) K)

variable (p K n ι) in
private def w631890 : w300491 p ι (v129527 (w759676.w330045 K n ι) fun _ : ι => n) :=
  w163124 p K n ι + w317477 p (fun _ : ι => n) (w759676.w330045 K n ι)

private theorem w466313 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    w073250 p (fun _ : ι => n) K ((w759676.w092630 p K (w317477 p (fun _ : ι => n) K) P).coeff j) =
      (w759676.w092630 p K (w631890 p K n ι) P).coeff j := by
  change (WittVector.map (ev K (fun _ : ι => n) (w631890 p K n ι) :
      w759676.w330045 K n ι →+* v129527 (w759676.w330045 K n ι)
          fun _ : ι => n) (w759676.w092630 p K (w317477 p _ K) P)).coeff j = _
  rw [w656950 _ (fun a => by simp)]
  exact w369626 (fun l => w920867 (w631890 p K n ι) l) P hj

private theorem w078882 (P : MvPolynomial ι (WittVector p K)) :
    w759676.w092630 p K (w163124 p K n ι) P =
      WittVector.map (C : w759676.w330045 K n ι →+* v129527 (w759676.w330045 K n ι)
          fun _ : ι => n)
        (w759676.w092630 p K (w317477 p (fun _ : ι => n) K) P) :=
  (w656950 _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

private theorem w999839 {m : ℕ} (a : WittVector p (v129527 (w759676.w330045 K n ι)
    fun _ : ι => n)) :
    w548559.w265716 (w010720 p K n ι) 0 m a := fun _ _ => w095031.2 fun J => w228216 <| by
  simpa using w073840 (p := p) (ω := 1) (fun _ => zero_le_one) J

omit [Fact p.Prime] in
private theorem w685343 {m : ℕ} (hm : m < n) (l : ι) :
    w548559.w265716 (w010720 p K n ι) 1 m (w317477 p
        (fun _ : ι => n) (w759676.w330045 K n ι) l) := fun j hj => by
  classical
  refine w095031.2 fun J => ?_
  rw [w711854.w181528 (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · refine w228216 ?_
    rw [← h, w957474, w870435]
    simp [w711854.v538665]
  · exact zero_mem _

private theorem w236421 (a : K) :
    algebraMap K (v129527 (w759676.w330045 K n ι) fun _ : ι => n) a ∈ (w354173 p K n ι).F 0 :=
  w442088.2 fun J => by
    classical
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs with h
    · rw [← h, w411926, MvPolynomial.algebraMap_eq]; exact w879107 a (by simp)
    · exact zero_mem _

private theorem w641608 {m : ℕ} (hm : m < n) (l : ι) :
    w548559.w265716 (w354173 p K n ι) 1 m (w163124 p K n ι l) := fun j hj => by
  classical
  refine w442088.2 fun J => ?_
  simp only [w163124, w300491.map, WittVector.map_coeff,
    w711854.w181528 (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_C]
  split_ifs with h
  · rw [← h, w411926, sub_zero]
    exact w825008 _ (le_of_eq (by rw [w870435]; simp [w711854.v538665]))
  · exact zero_mem _

private theorem w566816 {m : ℕ} (hm : m < n) (l : ι) :
    w548559.w265716 (w354173 p K n ι) 1 m (w317477 p
        (fun _ : ι => n) (w759676.w330045 K n ι) l) := fun j hj => by
  classical
  refine w442088.2 fun J => ?_
  rw [w711854.w181528 (dep := fun _ : ι => n) (hj.trans_lt hm), coeff_X]
  split_ifs with h
  · rw [← h, w957474, w870435]
    exact w860551 (by simp [w711854.v538665])
  · exact zero_mem _

private theorem w785610 {m : ℕ} {z : ι → WittVector p (v129527 (w759676.w330045 K n ι)
    fun _ : ι => n)}
    (hz : ∀ l, w548559.w265716 (w354173 p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : w548559.w265716 (w354173 p K n ι) c m (w759676.w092630 p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine w548559.w265716.v078602 fun a ha => ?_
  rw [w759676.w092630, eval₂Hom_monomial]
  have h1 : w548559.w265716 (w354173 p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    w548559.w265716.w220534 (fun w => w236421 w) (P.coeff a)
  have h2 := w693423 (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono w758169 ?_
  have : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast (le_totalDegree ha).trans hP
  linarith

private theorem w768776 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    w548559.w265716 (w010720 p K n ι) 1 m
      (w759676.w092630 p K (w631890 p K n ι) P - w759676.w092630 p K (w163124 p K n ι)
          P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [w759676.w092630, eval₂Hom_C, sub_self]; exact w548559.w265716.v665726
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : w759676.w092630 p K (w631890 p K n ι) (P * X l) -
          w759676.w092630 p K (w163124 p K n ι) (P * X l) =
        w759676.w092630 p K (w631890 p K n ι) P * w317477 p
            (fun _ : ι => n) (w759676.w330045 K n ι) l +
          (w759676.w092630 p K (w631890 p K n ι) P - w759676.w092630 p K (w163124 p K n
              ι) P) *
            w163124 p K n ι l := by
      simp only [map_mul, w759676.w092630, eval₂Hom_X', w631890, Pi.add_apply]
      ring
    rw [e]
    exact (((w999839 _).mul (w685343 hm l)).v712382 (zero_add 1)).add
      ((hP.mul (w999839 _)).v712382 (add_zero 1))

private theorem w079755 {r : w300491 p κ (w759676.w330045 K n ι)} (i : κ) {j : ℕ} (hj :
    j < n)
    {lo hi e : ℝ} (hl : lo ≤ (p : ℝ) ^ j * w609583 p n) (hh : (p : ℝ) ^ j * w609583 p n ≤ hi)
    (he : 0 ≤ e) : (r i).coeff j ∈ w985604 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (w360719 p (fun _ : κ => n) K 1 lo ⊓ w271546 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (w711854.v538665 i j hj), Submodule.mem_inf.2
      ⟨w912537 _ (by rwa [w870435]), w825008 _ (by rwa [w870435])⟩, w695311 r _⟩
  have h := Submodule.mul_mem_mul h1
    (w860551 (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rwa [mul_one] at h

private theorem w811932 {r : w300491 p κ (w759676.w330045 K n ι)} {c : ℝ} (hc : 0 ≤ c)
    (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : v129527 (w759676.w330045 K n ι)
        fun _ : ι => n) ∈ (w658286 K r c).F ((p : ℤ) ^ j) :=
  w636084.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, w411926, sub_zero, sub_zero]
      exact w079755 i hj (by push_cast; rfl) (by push_cast; rfl)
        (mul_nonneg hc (mul_nonneg (by positivity) w050076))
    · exact zero_mem _

variable (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)

private theorem w492228 (hF : ∀ i, (F i).totalDegree ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    w073250 p (fun _ : ι => n) K ((w759676.w092630 p K (w317477 p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (w658286 K
          (fun i => w759676.w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) c).F
        ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  set G := w759676.w092630 p K (w631890 p K n ι) (F i) - w759676.w092630 p K (w163124 p
      K n ι) (F i)
  have hT : w548559.w265716 (w354173 p K n ι) c (n - 1) G := by
    simp only [G, sub_eq_add_neg]
    exact (w785610 (fun l => (w641608 hm l).add (w566816 hm l))
      c _ (hF i)).add (w785610 (w641608 hm) c _ (hF i)).v480196
  have hG : w548559.w265716 (w658286 K
      (fun i => w759676.w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) G := fun j' hj' =>
    w296156 (w768776 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : w548559.w265716 (w658286 K
      (fun i => w759676.w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) c) 1
      (n - 1) (w759676.w092630 p K (w163124 p K n ι) (F i)) := fun j' hj' => by
    rw [w078882, WittVector.map_coeff, one_mul]
    exact w811932 (Nat.cast_nonneg c) i (by omega)
  simpa [G, w466313 _ hj] using (hY.add hG) j (by omega)

private theorem w041150 (hF : ∀ i, (F i).totalDegree ≤ c) (a : v174850 fun _ : κ => n) :
    w073250 p (fun _ : ι => n) K (ev K (fun _ : κ => n)
            (fun i => w759676.w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (w658286 K (fun i => w759676.w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact w496498 _ a.support _ (fun v => a v) _ fun v _ =>
    w492228 F c hF v.1.1 v.2

omit [Fact p.Prime] in
private theorem w862867 (a : v174850 fun _ : κ => n) :
    v957260 p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * w609583 p n := by
  rw [v957260, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w870435]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

private theorem w083528 [Finite ι] (hF : ∀ i, (F i).totalDegree ≤ c) (k : ℕ)
    (t b : ℝ) (I : v174850 fun _ : ι => n) (a : v174850 fun _ : κ => n) (w630299 : t ≤ v957260 p 1 a)
    (hak : v957260 p 1 a ≤ k) {B : w759676.w330045 K n ι} (hB : B ∈ w271546 p
        (fun _ : ι => n) K 1 b) :
    D p K I (ev K
        (fun _ : κ => n) (fun i => w759676.w092630 p K (w317477 p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      w985604 K (fun i => w759676.w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) (t - v957260 p 1 I) k
        (b + c * k) := by
  classical
  have := Fintype.ofFinite ι
  rw [w079083]
  refine sum_mem fun x hx => ?_
  have hx' : v957260 p 1 x.1 + v957260 p 1 x.2 = v957260 p 1 I := by
    rw [← w731873, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := w636084.1 (w041150 F c hF a) x.1
  rw [← w862867] at h1
  have h3 := w350621 h1 (w780248 x.2 hB)
  have hx1 : 0 ≤ v957260 p 1 x.1 := w073840 (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ v957260 p 1 x.2 := w073840 (ω := 1) (fun _ => zero_le_one) _
  have w960916 : (c : ℝ) * v957260 p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact w702111 (by linarith) hak (by linarith) h3

end expansion

theorem w766870 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    w759676.w332132 p K n := by
  intro ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (w083528 F c hF k t b I a
      (w910113.1 (Submodule.mem_inf.1 hQ).1 a ha) (w606670.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end w403962.w785832
