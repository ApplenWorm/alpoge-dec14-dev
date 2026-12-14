import P.M23824
import P.M44118
import P.M28137
import Q.M31110
import P.M14500

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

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

theorem w693423 {Φ : w548559.w560912 S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ)
    {γ : ℤ} (h : ∀ v ∈ s, w548559.w265716 Φ γ m (z v)) :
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
def w103404 (γ : ℤ) (s : ℝ) : Submodule K (w759676.w330045 K n ι) := if (γ : ℝ) * w609583 p n
    ≤ s then ⊤ else ⊥

theorem w228216 {γ : ℤ} {s : ℝ} {x : w759676.w330045 K n ι} (h : (γ : ℝ) * w609583
    p n ≤ s) :
    x ∈ w103404 p K n ι γ s := by
  simp [w103404, h]

theorem w051518 {γ : ℤ} {s : ℝ} {x : w759676.w330045 K n ι} (hx : x ∈ w103404
    p K n ι γ s)
    (h : ¬ (γ : ℝ) * w609583 p n ≤ s) : x = 0 := by
  simpa [w103404, h] using hx

variable (p K n ι) in
def w010720 : w548559.w560912 (v129527 (w759676.w330045 K n ι) fun _ : ι => n) :=
  w739323 p _ (w103404 p K n ι) (w228216 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * w609583 p n ≤ s
    · by_cases h2 : (δ : ℝ) * w609583 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * w609583 p n ≤ s + t := by linarith
        simp [w103404, h1, h2, h3]
      · simp [w103404, h2]
    · simp [w103404, h1]

theorem w095031 {γ : ℤ} {P : v129527 (w759676.w330045 K n ι) fun _ : ι => n} :
    P ∈ (w010720 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ w103404 p K n ι γ (v957260 p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def w354173 : w548559.w560912 (v129527 (w759676.w330045 K n ι) fun _ : ι => n) :=
  w739323 p _ (fun γ s => w271546 p (fun _ : ι => n) K 1 (γ * w609583 p n - s)) (w860551 (by simp))
    fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * w609583 p n - (s + t) =
          (γ * w609583 p n - s) + (δ * w609583 p n - t) := by
        push_cast; ring
      change x * y ∈ w271546 p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * w609583 p n - (s + t))
      rw [e]; exact w294710 hx hy

theorem w442088 {γ : ℤ} {P : v129527 (w759676.w330045 K n ι) fun _ : ι => n} :
    P ∈ (w354173 p K n ι).F γ ↔
      ∀ J, P.coeff J ∈ w271546 p (fun _ : ι => n) K 1 (γ * w609583 p n - v957260 p 1 J) := Iff.rfl

theorem w758169 : Monotone (w354173 p K n ι).F := by
  intro γ δ h P hP
  refine w442088.2 fun J => w579604 ?_ (w442088.1 hP J)
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  nlinarith [w050076 (p := p) (n := n)]

variable (K) in
def w985604 (r : w300491 p κ (w759676.w330045 K n ι)) (lo hi e : ℝ) : Submodule K
    (w759676.w330045 K n ι) :=
  (w360719 p (fun _ : κ => n) K 1 lo ⊓ w271546 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    w271546 p (fun _ : ι => n) K 1 e

variable {r : w300491 p κ (w759676.w330045 K n ι)}

private theorem w062064 {dep : ι → ℕ} {a b : ℝ} :
    w271546 p dep K 1 a * w271546 p dep K 1 b ≤ w271546 p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => w294710 hx hy

theorem w171906 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : w985604 K r lo₁ hi₁ e₁ * w985604 K r lo₂ hi₂ e₂ ≤ w985604 K r lo hi e := by
  subst hl hh he
  have hw : (w360719 p (fun _ : κ => n) K 1 lo₁ ⊓ w271546 p (fun _ : κ => n) K 1 hi₁).map
        (ev K (fun _ : κ => n) r).toLinearMap *
      (w360719 p (fun _ : κ => n) K 1 lo₂ ⊓ w271546 p (fun _ : κ => n) K 1 hi₂).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (w360719 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ w271546 p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.map_mono <|
      Submodule.mul_le.2 fun a ha b hb => ⟨w262550 ha.1 hb.1, w294710 ha.2 hb.2⟩
  unfold w985604
  rw [mul_mul_mul_comm]
  exact mul_le_mul' hw w062064

theorem w702111 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    w985604 K r lo hi e ≤ w985604 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (w230931 hl) (w579604 hh)) hx) (w579604 he hy)

theorem w350621 {lo hi e e' : ℝ} {x y : w759676.w330045 K n ι} (hx : x ∈ w985604 K r
    lo hi e)
    (hy : y ∈ w271546 p (fun _ : ι => n) K 1 e') : x * y ∈ w985604 K r lo hi (e + e') := by
  have h : w985604 K r lo hi e * w271546 p (fun _ : ι => n) K 1 e' ≤ w985604 K r lo hi (e + e') := by
    unfold w985604
    rw [mul_assoc]
    exact mul_le_mul' le_rfl w062064
  exact h (Submodule.mul_mem_mul hx hy)

theorem w954253 {lo hi e : ℝ} {x : w759676.w330045 K n ι} (hl : lo ≤ 0) (hh : 0 ≤
    hi)
    (hx : x ∈ w271546 p (fun _ : ι => n) K 1 e) : x ∈ w985604 K r lo hi e := by
  rw [← one_mul x]
  exact Submodule.mul_mem_mul ⟨1, ⟨w584408 hl, w860551 hh⟩, by simp⟩ hx

variable (K r) in
def w658286 (c : ℝ) : w548559.w560912 (v129527 (w759676.w330045 K n ι) fun _ : ι => n) :=
  w739323 p _
    (fun γ s => w985604 K r (γ * w609583 p n - s) (γ * w609583 p n) (c * (γ * w609583 p n) - s))
    (w954253 (by simp) (by simp) (w860551 (by simp))) fun γ δ s t =>
      w171906 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem w636084 {c : ℝ} {γ : ℤ} {P : v129527 (w759676.w330045 K n ι) fun _ : ι => n} :
    P ∈ (w658286 K r c).F γ ↔ ∀ J, P.coeff J ∈
      w985604 K r (γ * w609583 p n - v957260 p 1 J) (γ * w609583 p n)
        (c * (γ * w609583 p n) - v957260 p 1 J) := Iff.rfl

theorem w296156 {c : ℝ} {γ δ : ℤ} {P : v129527 (w759676.w330045 K n ι) fun _ : ι => n}
    (hI : P ∈ (w010720 p K n ι).F γ) (hT : P ∈ (w354173 p K n ι).F δ) (hδ : (δ : ℝ) = c * γ)
    (hγ : 0 ≤ γ) : P ∈ (w658286 K r c).F γ := by
  refine w636084.2 fun J => ?_
  by_cases h : (γ : ℝ) * w609583 p n ≤ v957260 p 1 J
  · refine w954253 (by linarith) (mul_nonneg (by exact_mod_cast hγ) w050076) ?_
    have := w442088.1 hT J
    rwa [hδ, mul_assoc] at this
  · rw [w051518 (w095031.1 hI J) h]
    exact zero_mem _

end w748276

end w403962.w785832
