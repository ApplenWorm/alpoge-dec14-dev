import P.M88191

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979.w189600
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888
open w357961.w080701 (w702044)

variable {p : ℕ} [Fact p.Prime] {ι σ 𝒲 : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ}
  {o : 𝒲 → σ → ℝ} {D D' E E' : ℝ} {V V' : 𝒲 → ℝ} {x y : w090445 p 2 ι}

theorem w497118 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    w271546 p (fun _ : ι => 2) (w702044 p) ω γ ≤ w271546 p (fun _ : ι => 2) (w702044 p) ω γ' :=
  fun _ hQ a ha => (w606670.1 hQ a ha).trans h

theorem w951917 {N : Submodule (w702044 p) (w090445 p 2 ι)} {F : MvPolynomial (Fin 2) (w702044 p)} {δ : ℕ}
    (hF : F.IsHomogeneous δ) (hx : x ∈ N) (hy : y ∈ N) : aeval ![x, y] F ∈ N ^ δ := by
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hδ : d 0 + d 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hF (mem_support_iff.1 hd)
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ← hδ, pow_add]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow N hx _) (Submodule.pow_mem_pow N hy _))

theorem w504994 (ω : ι → ℝ) : (1 : w090445 p 2 ι) ∈ w271546 p _ (w702044 p) ω 0 := by
  simpa using w539713 (zero_mem (w271546 p (fun _ : ι => 2) (w702044 p) ω 0)) 0

theorem w145449 (ω : ι → ℝ) (c : ℝ) (δ : ℕ) :
    w271546 p (fun _ : ι => 2) (w702044 p) ω c ^ δ ≤ w271546 p (fun _ : ι => 2) (w702044 p) ω (δ * c) := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (w504994 ω)
  | succ δ ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => w294710 (ih h) h'

variable (p w g m o) in
def w530897 (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (w702044 p) (w090445 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ((∑ s, a s : ℕ) : ℝ) ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (w702044 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (w271546 p _ _ 1 D ⊓ w271546 p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))

variable (p w g m o) in
def w662246 (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (w702044 p) (w090445 p 2 ι) :=
  w530897 p w g m o (D / p) (E / p) fun v => V v / p

theorem w371716 (k : ℕ) : w530897 p w g m o k E V ≤ w280380 p w g m o k E V :=
  iSup_le fun a => iSup_le fun ha => iSup_le fun w573381 =>
    le_iSup_of_le a (le_iSup_of_le (by exact_mod_cast ha) (le_iSup_of_le w573381 le_rfl))

theorem w636606 (hx : x ∈ w530897 p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ w530897 p w g m o D' E' V' := by
  refine (show w530897 p w g m o D E V ≤ _ from iSup_le fun a => iSup_le fun ha => iSup_le fun w573381 => ?_) hx
  refine le_iSup_of_le a (le_iSup_of_le (ha.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg p))) (le_iSup_of_le
    (fun v => (mul_le_mul_of_nonneg_right (hV v) (Nat.cast_nonneg p)).trans (w573381 v)) ?_))
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx
    (inf_le_inf (w497118 hD) (w497118 (by linarith)) hy)

theorem w957080 (hx : x ∈ w530897 p w g m o D E V) (hy : y ∈ w530897 p w g m o D' E' V') :
    x * y ∈ w530897 p w g m o (D + D') (E + E') fun v => V v + V' v := by
  refine (show w530897 p w g m o D E V * w530897 p w g m o D' E' V' ≤ _ from ?_) (Submodule.mul_mem_mul hx hy)
  simp only [w530897, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun w573381 => iSup_le fun a' => iSup_le fun ha' => iSup_le fun hv' => ?_
  refine le_iSup_of_le (a + a') (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
    linarith
  · intro v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith [w573381 v, hv' v]
  · rw [mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton]
    rw [show (∏ s, (symbol p 2 (g s)).coeff 0 ^ a' s) * (∏ s, (symbol p 2 (g s)).coeff 0 ^ a s) =
      ∏ s, (symbol p 2 (g s)).coeff 0 ^ (a + a') s by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm]]
    refine Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx ?_
    refine Submodule.mul_induction_on hy (fun q hq q' hq' => Submodule.mem_inf.2 ⟨w294710 hq.1 hq'.1, ?_⟩)
      (fun _ _ => Submodule.add_mem _)
    refine w497118 (le_of_eq ?_) (w294710 hq.2 hq'.2)
    push_cast [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem w173276 (hD : 0 ≤ D) (h : x ∈ w271546 p _ (w702044 p) 1 D) (h' : x ∈ w271546 p _ (w702044 p) (fun l => (w l : ℝ)) E) :
    x ∈ w530897 p w g m o D E fun _ => 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simpa using mul_nonneg (Nat.cast_nonneg p) hD)
    (Submodule.mem_iSup_of_mem (by simp) ?_))
  rw [← one_mul x]
  exact Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ⟨h, by simpa using h'⟩

theorem w933705 (δ : ℕ) : w530897 p w g m o D E V ^ δ ≤ w530897 p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (w173276 le_rfl (w504994 _) (w504994 _))
  | succ δ ih =>
    simp only [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => w957080 (ih h) h'

theorem w730338 (hx : x ∈ w530897 p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ w530897 p w g m o (δ * D) (δ * E) fun v => δ * V v :=
  w933705 δ (Submodule.pow_mem_pow _ hx δ)

theorem w861683 (hx : x ∈ w662246 p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ w662246 p w g m o D' E' V' :=
  w636606 hx (div_le_div_of_nonneg_right hD (Nat.cast_nonneg p)) (div_le_div_of_nonneg_right hE (Nat.cast_nonneg p))
    fun v => div_le_div_of_nonneg_right (hV v) (Nat.cast_nonneg p)

theorem v319878 (hx : x ∈ w662246 p w g m o D E V) (hy : y ∈ w662246 p w g m o D' E' V') :
    x * y ∈ w662246 p w g m o (D + D') (E + E') fun v => V v + V' v := by
  simpa only [w662246, add_div] using w957080 hx hy

theorem w078246 (hx : x ∈ w662246 p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ w662246 p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  simpa only [w662246, mul_div_assoc] using w730338 hx δ

theorem w708170 : w662246 p w g m o D E V ^ p ≤ w530897 p w g m o D E V := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa only [w662246, mul_div_cancel₀ _ hp] using
    w933705 (p := p) (w := w) (g := g) (m := m) (o := o) (D := D / p) (E := E / p) (V := fun v => V v / p) p

theorem w479518 (hx : x ∈ w662246 p w g m o D E V) : x ^ p ∈ w530897 p w g m o D E V :=
  w708170 (Submodule.pow_mem_pow _ hx p)

theorem w001952 (s : σ) : (symbol p 2 (g s)).coeff 0 ∈ w662246 p w g m o 1 (m s) fun v => o v s := by
  classical
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Submodule.mem_iSup_of_mem (Pi.single s 1) (Submodule.mem_iSup_of_mem (by simp [hp])
    (Submodule.mem_iSup_of_mem (fun v => by simp [hp, Pi.single_apply]) ?_))
  rw [← mul_one ((symbol p 2 (g s)).coeff 0)]
  refine Submodule.mul_mem_mul (Submodule.subset_span ?_)
    ⟨w497118 (by positivity) (w504994 _), w497118 (by simp [Pi.single_apply]) (w504994 _)⟩
  simp [Pi.single_apply, pow_ite]

theorem w480607 (ω : ι → ℝ) (l : ι) : (symbol p 2 (X l)).coeff 0 ∈ w271546 p _ (w702044 p) ω (ω l / p) ∧
    (symbol p 2 (X l)).coeff 1 ∈ w271546 p _ (w702044 p) ω (ω l) := by
  have hX : ∀ (v : v973332 fun _ : ι => 2) {c : ℝ}, w269440 p v = c → (X v : w090445 p 2 ι) ∈ w271546 p _ (w702044 p) ω (ω v.1.1 * c) :=
    fun v c h => by simpa using w400562 (p := p) (ω := ω) (γ := ω v.1.1 * c) v 1 (by rw [h, Nat.cast_one, one_mul])
  have h₀ := hX ⟨(l, 0), by norm_num⟩ (w131771 _ rfl)
  have h₁ := hX ⟨(l, 1), by norm_num⟩ (w600773 _ rfl)
  rw [mul_one_div] at h₀
  rw [mul_one] at h₁
  rw [w761136, w124379]
  exact ⟨h₀, h₁⟩

theorem w753118 (l : ι) : ((symbol p 2 (X l)).coeff 0 ∈ w662246 p w g m o 1 (w l) fun _ => 0) ∧
    (symbol p 2 (X l)).coeff 1 ∈ w530897 p w g m o 1 (w l) fun _ => 0 :=
  ⟨w636606 (w173276 (D := 1 / p) (by positivity) (w480607 1 l).1 (w480607 (fun l => (w l : ℝ)) l).1)
      le_rfl le_rfl fun _ => (zero_div _).le,
    w173276 zero_le_one (w480607 1 l).2 (w480607 (fun l => (w l : ℝ)) l).2⟩

theorem w416835 (hs : w672365) (hp : p ≠ 2) {z : WittVector p (w090445 p 2 ι)}
    (h₀ : z.coeff 0 ∈ w662246 p w g m o 1 E V) (h₁ : z.coeff 1 ∈ w530897 p w g m o 1 E fun _ => 0) (k : ℕ) :
    (z ^ k).coeff 1 ∈ w530897 p w g m o k (k * E) fun v => k * V v - V v := by
  cases k with
  | zero =>
    rw [pow_zero, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
    exact zero_mem _
  | succ k =>
    rw [v554597 hs hp, mul_assoc, ← nsmul_eq_mul (k + 1) ((z.coeff 0 ^ p) ^ k * z.coeff 1)]
    refine nsmul_mem (w636606 (w957080 (w730338 (w479518 h₀) k) h₁) ?_ ?_ fun v => ?_) _ <;> push_cast <;> linarith

end w439130.Flat.v033979.w189600
