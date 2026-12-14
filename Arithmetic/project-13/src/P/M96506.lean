import P.M23488
import P.M44118
import Q.M31110
import P.M14500

section

noncomputable section
namespace w439130.w966260.w279396.w316644
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem w146448 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h

theorem w411926 (ω : ι → ℝ) : v957260 p ω (0 : v174850 dep) = 0 := by
  rw [v957260, map_zero]

theorem w731873 (ω : ι → ℝ) (a b : v174850 dep) : v957260 p ω (a + b) = v957260 p ω a + v957260 p ω b := by
  rw [v957260, v957260, v957260, map_add]

theorem w957474 (v : v973332 dep) : v957260 p 1 (Finsupp.single v 1) = w269440 p v := by
  rw [v957260, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable [Fact p.Prime]

theorem w879107 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : v129527 K dep) ∈ w271546 p dep K ω γ :=
  w606670.2 fun a ha => by rw [w146448 ha, w411926]; exact hγ

theorem w002418 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : v129527 K dep) ∈ w360719 p dep K ω γ :=
  w910113.2 fun a ha => by rw [w146448 ha, w411926]; exact hγ

theorem w860551 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : v129527 K dep) ∈ w271546 p dep K ω γ := by
  rw [← C_1]; exact w879107 1 hγ

theorem w584408 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : v129527 K dep) ∈ w360719 p dep K ω γ := by
  rw [← C_1]; exact w002418 1 hγ

theorem w825008 [Nontrivial K] {γ : ℝ} (v : v973332 dep) (h : w269440 p v ≤ γ) :
    (X v : v129527 K dep) ∈ w271546 p dep K 1 γ :=
  w606670.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, w957474]; exact h

theorem w912537 [Nontrivial K] {γ : ℝ} (v : v973332 dep) (h : γ ≤ w269440 p v) :
    (X v : v129527 K dep) ∈ w360719 p dep K 1 γ :=
  w910113.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, w957474]; exact h

theorem w579604 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w230931 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : w360719 p dep K ω γ ≤ w360719 p dep K ω γ' :=
  fun _ hQ => w910113.2 fun a ha => h.trans (w910113.1 hQ a ha)

end degrees

section w109966
variable {S σ : Type} [CommRing S]

theorem w275487 (Φ : w548559.w560912 S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem w496498 (Φ : w548559.w560912 S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact Φ.mul (w275487 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem w693423 {Φ : w548559.w560912 S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S)
    (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, w548559.w265716 Φ γ m (z v)) :
    w548559.w265716 Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w548559.w265716.v122109 : w548559.w265716 Φ 0 m (1 : WittVector p S))
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).v712382 (by push_cast; ring)

end w109966

section w387973
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def w937069 (M : ℝ → Submodule K A) : AddSubgroup (v129527 A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (v957260 p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem w741777 {M : ℝ → Submodule K A} {P : v129527 A dep} :
    P ∈ w937069 p M ↔ ∀ J, P.coeff J ∈ M (v957260 p 1 J) := Iff.rfl

variable (p dep)

def w739323 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : w548559.w560912 (v129527 A dep) where
  F γ := w937069 p (M γ)
  one := w741777.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, w411926]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := w741777.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have w513829 : v957260 p 1 x.1 + v957260 p 1 x.2 = v957260 p 1 J := by
      rw [← w731873, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (w741777.1 ha x.1) (w741777.1 hb x.2))
    rwa [w513829] at this

end w387973

section w748276
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def w609583 : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem w050076 : 0 ≤ w609583 p n := by
  unfold w609583; positivity

theorem w870435 (v : v973332 fun _ : ι => n) : w269440 p v = (p : ℝ) ^ v.1.2 * w609583 p n := by
  simp only [w269440, w609583]; ring

variable (p K n ι) in
def w103404 (γ : ℤ) (s : ℝ) : Submodule K (w007973 K n ι) := if (γ : ℝ) * w609583 p n ≤ s then ⊤ else ⊥

theorem w228216 {γ : ℤ} {s : ℝ} {x : w007973 K n ι} (h : (γ : ℝ) * w609583 p n ≤ s) :
    x ∈ w103404 p K n ι γ s := by
  simp [w103404, h]

theorem w051518 {γ : ℤ} {s : ℝ} {x : w007973 K n ι} (hx : x ∈ w103404 p K n ι γ s)
    (h : ¬ (γ : ℝ) * w609583 p n ≤ s) : x = 0 := by
  simpa [w103404, h] using hx

variable (p K n ι) in
def w010720 : w548559.w560912 (v129527 (w007973 K n ι) fun _ : ι => n) :=
  w739323 p _ (w103404 p K n ι) (w228216 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * w609583 p n ≤ s
    · by_cases h2 : (δ : ℝ) * w609583 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * w609583 p n ≤ s + t := by linarith
        simp [w103404, h1, h2, h3]
      · simp [w103404, h2]
    · simp [w103404, h1]

theorem w095031 {γ : ℤ} {P : v129527 (w007973 K n ι) fun _ : ι => n} :
    P ∈ (w010720 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ w103404 p K n ι γ (v957260 p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def w354173 : w548559.w560912 (v129527 (w007973 K n ι) fun _ : ι => n) :=
  w739323 p _ (fun γ s => w271546 p (fun _ : ι => n) K 1 (γ * w609583 p n - s))
      (w860551 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * w609583 p n - (s + t) =
          (γ * w609583 p n - s) + (δ * w609583 p n - t) := by
        push_cast; ring
      show x * y ∈ w271546 p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * w609583 p n - (s + t))
      rw [e]; exact w294710 hx hy

theorem w442088 {γ : ℤ} {P : v129527 (w007973 K n ι) fun _ : ι => n} :
    P ∈ (w354173 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ w271546 p (fun _ : ι => n) K 1
        (γ * w609583 p n - v957260 p 1 J) := Iff.rfl

theorem w758169 : Monotone (w354173 p K n ι).F := fun γ δ h _ hP => w442088.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine w579604 ?_ (w442088.1 hP J)
  nlinarith [w050076 (p := p) (n := n)]

variable (K) in
def w985604 (r : w300491 p κ (w007973 K n ι)) (lo hi e : ℝ) : Submodule K (w007973 K n ι) :=
  (w360719 p (fun _ : κ => n) K 1 lo ⊓ w271546 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    w271546 p (fun _ : ι => n) K 1 e

variable {r : w300491 p κ (w007973 K n ι)}

theorem w171906 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : w985604 K r lo₁ hi₁ e₁ * w985604 K r lo₂ hi₂ e₂ ≤ w985604 K r lo hi e := by
  subst hl hh he
  unfold w985604
  rw [mul_mul_mul_comm]
  have h1 : (w360719 p (fun _ : κ => n) K 1 lo₁ ⊓ w271546 p (fun _ : κ => n) K 1 hi₁).map
      (ev K (fun _ : κ => n) r).toLinearMap *
      (w360719 p (fun _ : κ => n) K 1 lo₂ ⊓ w271546 p (fun _ : κ => n) K 1 hi₂).map
          (ev K (fun _ : κ => n) r).toLinearMap ≤
      (w360719 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ w271546 p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨w262550 (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, w294710 (Submodule.mem_inf.1 hQ).2
          (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : w271546 p (fun _ : ι => n) K 1 e₁ * w271546 p (fun _ : ι => n) K 1 e₂ ≤
      w271546 p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => w294710 ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)

theorem w702111 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    w985604 K r lo hi e ≤ w985604 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (w230931 hl) (w579604 hh)) hx) (w579604 he hy)

theorem w350621 {lo hi e e' : ℝ} {x y : w007973 K n ι} (hx : x ∈ w985604 K r lo hi e)
    (hy : y ∈ w271546 p (fun _ : ι => n) K 1 e') : x * y ∈ w985604 K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold w985604 at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => w294710 ha hb :
      w271546 p (fun _ : ι => n) K 1 e * w271546 p (fun _ : ι => n) K 1 e' ≤
              w271546 p (fun _ : ι => n) K 1 (e + e')) hw)) h

theorem w954253 {lo hi e : ℝ} {x : w007973 K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ w271546 p (fun _ : ι => n) K 1 e) : x ∈ w985604 K r lo hi e := by
  have h1 : (1 : w007973 K n ι) ∈ (w360719 p (fun _ : κ => n) K 1 lo ⊓ w271546 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨w584408 hl, w860551 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h

variable (K r) in
def w658286 (c : ℝ) : w548559.w560912 (v129527 (w007973 K n ι) fun _ : ι => n) :=
  w739323 p _ (fun γ s => w985604 K r (γ * w609583 p n - s) (γ * w609583 p n)
      (c * (γ * w609583 p n) - s))
    (w954253 (by simp) (by simp) (w860551 (by simp))) fun γ δ s t =>
      w171906 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem w636084 {c : ℝ} {γ : ℤ} {P : v129527 (w007973 K n ι) fun _ : ι => n} :
    P ∈ (w658286 K r c).F γ ↔ ∀ J, P.coeff J ∈
      w985604 K r (γ * w609583 p n - v957260 p 1 J) (γ * w609583 p n)
          (c * (γ * w609583 p n) - v957260 p 1 J) := Iff.rfl

theorem w296156 {c : ℝ} {γ δ : ℤ} {P : v129527 (w007973 K n ι) fun _ : ι => n}
    (hI : P ∈ (w010720 p K n ι).F γ)
    (hT : P ∈ (w354173 p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (w658286 K r c).F γ :=
  w636084.2 fun J => by
    by_cases h : (γ : ℝ) * w609583 p n ≤ v957260 p 1 J
    · refine w954253 (by linarith) (mul_nonneg (by exact_mod_cast hγ) w050076) ?_
      have := w442088.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [w051518 (w095031.1 hI J) h]; exact zero_mem _

end w748276

section w665400
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

theorem w656950 {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (w092630 p K x P) = w092630 p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (w092630 p K x) =
      w092630 p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [w092630, WittVector.map_coeff, hφ]
    · simp [w092630]
  exact RingHom.congr_fun e P

theorem w369626 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (w092630 p K x P).coeff j = (w092630 p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (w092630 p K x) =
      (WittVector.truncate N).comp (w092630 p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [w092630]) fun i => by simpa [w092630] using h i
  exact w711854.w763967.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
def w250085 : w300491 p ι (v129527 (w007973 K n ι) fun _ : ι => n) :=
  w300491.map (C : w007973 K n ι →+* v129527 (w007973 K n ι) fun _ : ι => n) (w317477 p (fun _ : ι => n) K)

variable (p K n ι) in
def w145317 : w300491 p ι (v129527 (w007973 K n ι) fun _ : ι => n) :=
  w250085 p K n ι + w317477 p (fun _ : ι => n) (w007973 K n ι)

theorem w466313 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    w073250 p (fun _ : ι => n) K ((w092630 p K (w317477 p (fun _ : ι => n) K) P).coeff j) =
      (w092630 p K (w145317 p K n ι) P).coeff j := by
  have h1 : w073250 p (fun _ : ι => n) K ((w092630 p K (w317477 p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (w145317 p K n ι) :
          w007973 K n ι →+* v129527 (w007973 K n ι) fun _ : ι => n)
        (w092630 p K (w317477 p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, w656950 _ (fun a => by simp)]
  exact w369626 (fun l => w920867 (w145317 p K n ι) l) P hj

theorem w719456 (P : MvPolynomial ι (WittVector p K)) :
    w092630 p K (w250085 p K n ι) P =
      WittVector.map (C : w007973 K n ι →+* v129527 (w007973 K n ι) fun _ : ι => n)
          (w092630 p K (w317477 p (fun _ : ι => n) K) P) :=
  (w656950 _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

theorem w999839 {m : ℕ} (a : WittVector p (v129527 (w007973 K n ι) fun _ : ι => n)) :
    w548559.w265716 (w010720 p K n ι) 0 m a := fun j _ => w095031.2 fun J => w228216 (by
  have := w073840 (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)

omit [Fact p.Prime] in
theorem w685343 {m : ℕ} (hm : m < n) (l : ι) :
    w548559.w265716 (w010720 p K n ι) 1 m (w317477 p (fun _ : ι => n) (w007973 K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine w095031.2 fun J => ?_
  classical
  rw [w711854.w181528 (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine w228216 ?_
    rw [← h, w957474, w870435]
    simp [w711854.v538665]
  · exact zero_mem _

theorem w236421 (a : K) :
    algebraMap K (v129527 (w007973 K n ι) fun _ : ι => n) a ∈ (w354173 p K n ι).F 0 := w442088.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, w411926, MvPolynomial.algebraMap_eq]; exact w879107 a (by simp)
  · exact zero_mem _

theorem w064278 {m : ℕ} (hm : m < n) (l : ι) :
    w548559.w265716 (w354173 p K n ι) 1 m (w250085 p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine w442088.2 fun J => ?_
    classical
    simp only [w250085, w300491.map, WittVector.map_coeff,
        w711854.w181528 (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, w411926, sub_zero]
      refine w825008 _ (le_of_eq ?_)
      rw [w870435]; simp [w711854.v538665]
    · exact zero_mem _

theorem w566816 {m : ℕ} (hm : m < n) (l : ι) :
    w548559.w265716 (w354173 p K n ι) 1 m (w317477 p (fun _ : ι => n) (w007973 K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine w442088.2 fun J => ?_
  classical
  rw [w711854.w181528 (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, w957474, w870435]
    exact w860551 (by simp [w711854.v538665])
  · exact zero_mem _

theorem w996832 {m : ℕ} (hm : m < n) (l : ι) :
    w548559.w265716 (w354173 p K n ι) 1 m (w145317 p K n ι l) :=
  (w064278 hm l).add (w566816 hm l)

theorem w785610 {m : ℕ} {z : ι → WittVector p (v129527 (w007973 K n ι) fun _ : ι => n)}
    (hz : ∀ l, w548559.w265716 (w354173 p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : w548559.w265716 (w354173 p K n ι) c m (w092630 p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine w548559.w265716.v078602 fun a ha => ?_
  rw [w092630, eval₂Hom_monomial]
  have h1 : w548559.w265716 (w354173 p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    w548559.w265716.w220534 (fun w => w236421 w) (P.coeff a)
  have h2 := w693423 (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono w758169 ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith

theorem w768776 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    w548559.w265716 (w010720 p K n ι) 1 m (w092630 p K (w145317 p K n ι) P - w092630 p K
        (w250085 p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [w092630, eval₂Hom_C, sub_self]; exact w548559.w265716.v665726
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : w092630 p K (w145317 p K n ι) (P * X l) - w092630 p K (w250085 p K n ι) (P * X l) =
        w092630 p K (w145317 p K n ι) P * w317477 p (fun _ : ι => n) (w007973 K n ι) l +
          (w092630 p K (w145317 p K n ι) P - w092630 p K (w250085 p K n ι) P) * w250085 p K n
              ι l := by
      simp only [map_mul, w092630, eval₂Hom_X', w145317, Pi.add_apply]
      ring
    rw [e]
    exact (((w999839 _).mul (w685343 hm l)).v712382 (zero_add 1)).add
      ((hP.mul (w999839 _)).v712382 (add_zero 1))

theorem w417030 {r : w300491 p κ (w007973 K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * w609583 p n) (hh : (p : ℝ) ^ j * w609583 p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ w985604 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (w360719 p (fun _ : κ => n) K 1 lo ⊓ w271546 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (w711854.v538665 i j hj), Submodule.mem_inf.2
      ⟨w912537 _ (by rw [w870435]; exact hl), w825008 _ (by rw [w870435]; exact hh)⟩, by
        exact w695311 r _⟩
  have h := Submodule.mul_mem_mul h1 (w860551 (p := p) (dep := fun _ : ι => n) (K := K)
      (ω := 1) he)
  rw [mul_one] at h
  exact h

theorem w811932 {r : w300491 p κ (w007973 K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : v129527 (w007973 K n ι) fun _ : ι => n) ∈ (w658286 K r c).F (1 * (p : ℤ) ^ j) :=
  w636084.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, w411926, sub_zero, sub_zero]
      exact w417030 i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) w050076))
    · exact zero_mem _

theorem w492228 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    w073250 p (fun _ : ι => n) K ((w092630 p K (w317477 p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (w658286 K (fun i => w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [w466313 _ hj]
  have hT : w548559.w265716 (w354173 p K n ι) c (n - 1)
      (w092630 p K (w145317 p K n ι) (F i) - w092630 p K (w250085 p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (w785610 (w996832 hm) c _ (hF i)).add
      (w785610 (w064278 hm) c _ (hF i)).v480196
  have hG : w548559.w265716 (w658286 K (fun i => w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (w092630 p K (w145317 p K n ι) (F i) - w092630 p K (w250085 p K n ι) (F i)) := fun j' hj' =>
    w296156 (w768776 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : w548559.w265716 (w658286 K (fun i => w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (w092630 p K (w250085 p K n ι) (F i)) := fun j' hj' => by
    rw [w719456, WittVector.map_coeff]
    exact w811932 (r := fun i => w092630 p K (w317477 p (fun _ : ι => n) K) (F i))
        (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : w092630 p K (w250085 p K n ι) (F i) +
      (w092630 p K (w145317 p K n ι) (F i) - w092630 p K (w250085 p K n ι) (F i)) =
      w092630 p K (w145317 p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h

theorem w041150 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : v174850 fun _ : κ => n) :
    w073250 p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => w092630 p K (w317477 p (fun _ : ι => n) K) (F i))
                (monomial a 1)) ∈
      (w658286 K (fun i => w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact w496498 _ a.support _ (fun v => a v) _ fun v _ =>
      w492228 F c hF v.1.1 v.2

omit [Fact p.Prime] in
theorem w862867 (a : v174850 fun _ : κ => n) :
    v957260 p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * w609583 p n := by
  rw [v957260, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w870435]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

theorem w445725 [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : v174850 fun _ : ι => n) (a : v174850 fun _ : κ => n)
    (w630299 : t ≤ v957260 p 1 a)
    (hak : v957260 p 1 a ≤ k) {B : w007973 K n ι} (hB : B ∈ w271546 p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => w092630 p K (w317477 p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      w985604 K (fun i => w092630 p K (w317477 p (fun _ : ι => n) K) (F i)) (t - v957260 p 1 I) k
          (b + c * k) := by
  classical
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

end w665400

end w439130.w966260.w279396.w316644

namespace w439130.w966260.w279396
open w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w316644

theorem w766870 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    w332132 p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (w445725 F c k t b hF I a
      (w910113.1 (Submodule.mem_inf.1 hQ).1 a ha) (w606670.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end w439130.w966260.w279396
