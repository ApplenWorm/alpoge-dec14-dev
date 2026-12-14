module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
namespace w456143
open Matrix Complex

variable {g M : ℕ}

def w064466 (a : v752461 g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem w386895 (hM : 0 < M) (a : v752461 g M) (j : Fin g ⊕ Fin g) :
    ((w064466 a j : ℤ) : ZMod (M ^ 2)) = a j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  simp [w064466]

theorem w748756 (hM : 0 < M) (a : v752461 g M) :
    (fun j => ((w064466 a j : ℤ) : ZMod (M ^ 2))) = a :=
  funext (w386895 hM a)

theorem w264753 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ w064466 (M := M) (fun j => (n j : ZMod (M ^ 2))) j - n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [w386895 hM]
  simp

theorem w769751 (hM : 0 < M) (a b : v752461 g M) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ w064466 (a + b) j - (w064466 a j + w064466 b j) := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [w386895 hM]

theorem w237770 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    w443008 τ (q + q') = w443008 τ q + w443008 τ q' := by
  unfold w443008
  rw [← mulVec_add]
  congr 1
  funext j
  simp

theorem w129767 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    w443008 τ (q - q') = w443008 τ q - w443008 τ q' := by
  unfold w443008
  rw [← mulVec_sub]
  congr 1
  funext j
  simp

theorem w543931 (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) :
    w443008 τ (-q) = -w443008 τ q := by
  unfold w443008
  rw [← mulVec_neg]
  congr 1
  funext j
  simp

theorem w281413 (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {a n : Fin g ⊕ Fin g → ℤ}
    (h : ∀ j, ((M ^ 2 : ℕ) : ℤ) ∣ a j - n j) :
    w836993 τ M (w443008 τ (fun j => (a j : ℚ) / M) - w443008 τ (fun j => (n j : ℚ) / M)) := by
  choose k hk using h
  refine ⟨k, ?_⟩
  rw [← w129767]
  congr 1
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : (a j : ℚ) - n j = (M : ℚ) * ((M : ℚ) * k j) := by
    have := hk j
    push_cast at this
    rw [← Int.cast_sub, this]
    push_cast
    ring
  simp only [Pi.sub_apply]
  rw [div_sub_div_same, e, mul_div_cancel_left₀ _ hM']

theorem w142640 (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j - n' j) :
    w957917 hM n = w957917 hM n' := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have e : ∀ m m' : ℤ, ((k + 1 : ℕ) : ℤ) ∣ m - m' → (Fin.intCast m : Fin (k + 1)) = Fin.intCast m' :=
    fun m m' hm => ((ZMod.intCast_eq_intCast_iff_dvd_sub m' m (k + 1)).2 hm).symm
  simp only [w957917, Prod.mk.injEq]
  exact ⟨funext fun i => e _ _ (h _), funext fun i => e _ _ (h _)⟩

theorem w612946 (hM : 0 < M) {n : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j) :
    w957917 hM n = w450659 hM := by
  rw [w142640 hM (n' := 0) (by simpa using h)]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp only [w957917, w450659, Pi.zero_apply, Prod.mk.injEq]
  constructor <;> funext i <;> apply Fin.ext <;> simp [Fin.intCast_def'] <;>
    exact (Int.cast_zero : ((0 : ℤ) : ZMod (k + 1)) = 0)

theorem w703680 (a b : Fin g ⊕ Fin g → ℚ) : v137121 a b = -v137121 b a := by
  simp only [v137121, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem w916930 (a b : Fin g ⊕ Fin g → ℤ) :
    v137121 (fun j => (a j : ℚ) / M) (fun j => (b j : ℚ)) =
      -v137121 (fun j => (b j : ℚ) / M) (fun j => (a j : ℚ)) := by
  simp only [v137121, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem w920150 (v : Fin g ⊕ Fin g → ℚ)
    (h : ∀ e : Fin g ⊕ Fin g → ℤ, ∃ k : ℤ, v137121 v (fun j => (e j : ℚ)) = k) (j : Fin g ⊕ Fin g) :
    ∃ k : ℤ, v j = k := by
  rcases j with i | i
  · obtain ⟨k, hk⟩ := h fun j => if j = .inr i then 1 else 0
    refine ⟨k, ?_⟩
    simpa [v137121] using hk
  · obtain ⟨k, hk⟩ := h fun j => if j = .inl i then 1 else 0
    refine ⟨-k, ?_⟩
    simp [v137121] at hk
    push_cast
    linarith

theorem w390023 [Algebra w687479 ℂ] (q : ℚ) :
    ∃ ζ : w687479, algebraMap w687479 ℂ ζ = exp (2 * Real.pi * I * q) := by
  have hw : exp (2 * Real.pi * I * q) ^ q.den = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    linear_combination (2 * Real.pi * I) * this
  haveI : NeZero q.den := ⟨q.den_nz⟩
  haveI : NeZero ((q.den : ℕ) : w687479) := ⟨by exact_mod_cast q.den_nz⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q.den w687479)
    (Polynomial.degree_cyclotomic_pos q.den w687479 q.den_pos).ne'
  have hprim : IsPrimitiveRoot ζ q.den := Polynomial.isRoot_cyclotomic_iff.mp hζ
  obtain ⟨i, -, hi⟩ := (hprim.map_of_injective (algebraMap w687479 ℂ).injective).eq_pow_of_pow_eq_one hw
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

def v610481 (g M : ℕ) : AddSubgroup (v752461 g M) where
  carrier := {a | M • a = 0}
  add_mem' {a b} ha hb := by
    show M • (a + b) = 0
    rw [smul_add, show M • a = 0 from ha, show M • b = 0 from hb, add_zero]
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    show M • -a = 0
    rw [smul_neg, show M • a = 0 from ha, neg_zero]

theorem w837698 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) :
    (fun j => (n j : ZMod (M ^ 2))) ∈ v610481 g M ↔ ∀ j, (M : ℤ) ∣ n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  show M • (fun j => (n j : ZMod (M ^ 2))) = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [show ((M : ZMod (M ^ 2)) * (n j : ZMod (M ^ 2))) = (((M : ℤ) * n j : ℤ) : ZMod (M ^ 2)) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (((M ^ 2 : ℕ) : ℤ)) = (M : ℤ) * M by push_cast; ring]
  exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hM.ne')

section Field

variable [Algebra w687479 ℂ] {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E] [Algebra w687479 E]
  {x : w935068 g M → E}

def v455516 (hM : 0 < M) (x : w935068 g M → E) (a : v752461 g M) : E :=
  x (w957917 hM (w064466 a))

theorem w289981 (hM : 0 < M) (hx : x (w450659 hM) = 1) {z : Fin g → ℂ}
    (hθ : w304546 M τ z ≠ 0) {ev : E →ₐ[w687479] ℂ} (h : w078688 τ x z ev) :
    w304546 M τ z (w450659 hM) ≠ 0 ∧
      ∀ c, w304546 M τ z c = w304546 M τ z (w450659 hM) * ev (x c) := by
  obtain ⟨κ, hκ⟩ := h
  have hc : ∀ c, w304546 M τ z c = κ * ev (x c) := fun c => by
    simpa using congrFun hκ c
  have h0 : w304546 M τ z (w450659 hM) = κ := by rw [hc, hx, map_one, mul_one]
  refine ⟨?_, fun c => by rw [h0]; exact hc c⟩
  rw [h0]
  rintro rfl
  exact hθ (funext fun c => by rw [hc]; simp)

theorem w998681 {z₀ : Fin g → ℂ} {w123069 : E →ₐ[w687479] ℂ}
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → ∀ w521630, w078688 τ x z w521630 → w521630 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → ∀ w, w078688 τ x w ev ↔ w836993 τ M (z - w))
    {s s' : E ≃ₐ[w687479] E} {p p' : Fin g → ℂ}
    (hs : w078688 τ x (z₀ + p) (w123069.comp (s : E →ₐ[w687479] E)))
    (hs' : w078688 τ x (z₀ + p') (w123069.comp (s' : E →ₐ[w687479] E))) (hp : w836993 τ M (p - p')) : s = s' := by
  have h1 : w078688 τ x (z₀ + p') (w123069.comp (s : E →ₐ[w687479] E)) :=
    (hper _ _ hs _).2 (by rwa [add_sub_add_left_eq_sub])
  have h2 := huniq _ _ h1 _ hs'
  ext y
  have h3 := congrArg (fun f : E →ₐ[w687479] ℂ => f y) h2
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at h3
  exact (w123069.toRingHom.injective h3).symm

variable (t : (Fin g ⊕ Fin g → ℚ) → E ≃ₐ[w687479] E)

def w603319 (a : v752461 g M) : E ≃ₐ[w687479] E := t fun j => (w064466 a j : ℚ) / M

theorem w147711 (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev →
      w078688 τ x (z + w443008 τ q) (ev.comp (t q : E →ₐ[w687479] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → ∀ w, w078688 τ x w ev ↔ w836993 τ M (z - w))
    (n : Fin g ⊕ Fin g → ℤ) {z : Fin g → ℂ} {ev : E →ₐ[w687479] ℂ} (h : w078688 τ x z ev) :
    w078688 τ x (z + w443008 τ fun j => n j / M)
      (ev.comp (w603319 t (fun j => (n j : ZMod (M ^ 2))) : E →ₐ[w687479] E)) := by
  have h1 := ht (fun j => (w064466 (M := M) (fun j => (n j : ZMod (M ^ 2))) j : ℚ) / M) z ev h
  refine (hper _ _ h1 _).2 ?_
  rw [add_sub_add_left_eq_sub]
  exact w281413 hM τ (w264753 hM n)

theorem w716427 (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev →
      w078688 τ x (z + w443008 τ q) (ev.comp (t q : E →ₐ[w687479] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → ∀ w, w078688 τ x w ev ↔ w836993 τ M (z - w))
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → ∀ w521630, w078688 τ x z w521630 → w521630 = ev)
    {z₀ : Fin g → ℂ} {w123069 : E →ₐ[w687479] ℂ} (h₀ : w078688 τ x z₀ w123069) (a b : v752461 g M) (y : E) :
    w603319 t (a + b) y = w603319 t a (w603319 t b y) := by
  set w342685 : Fin g ⊕ Fin g → ℚ := fun j => (w064466 a j : ℚ) / M
  set w477336 : Fin g ⊕ Fin g → ℚ := fun j => (w064466 b j : ℚ) / M
  have key : w603319 t (a + b) = (w603319 t b).trans (w603319 t a) := by
    have h1 := ht w477336 _ _ (ht w342685 z₀ w123069 h₀)
    have e : w123069.comp ((w603319 t b).trans (w603319 t a) : E →ₐ[w687479] E) =
        (w123069.comp (t w342685 : E →ₐ[w687479] E)).comp (t w477336 : E →ₐ[w687479] E) := by
      ext y
      rfl
    refine w998681 huniq hper (ht (fun j => (w064466 (a + b) j : ℚ) / M) z₀ w123069 h₀)
      (p' := w443008 τ w342685 + w443008 τ w477336) (by rw [e, ← add_assoc]; exact h1) ?_
    have e2 : w342685 + w477336 = fun j => ((w064466 a j + w064466 b j : ℤ) : ℚ) / M := by
      funext j
      simp only [w342685, w477336, Pi.add_apply]
      push_cast
      ring
    rw [← w237770, e2]
    exact w281413 hM τ (w769751 hM a b)
  rw [key]
  rfl

theorem w362098 (hM : 0 < M) (hτ : w137641 τ) (hx : x (w450659 hM) = 1)
    (hθ : ∀ z, w304546 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev →
      w078688 τ x (z + w443008 τ q) (ev.comp (t q : E →ₐ[w687479] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → ∀ w, w078688 τ x w ev ↔ w836993 τ M (z - w))
    (hshift : w985532) {z₀ : Fin g → ℂ} {w123069 : E →ₐ[w687479] ℂ} (h₀ : w078688 τ x z₀ w123069)
    (n n' : Fin g ⊕ Fin g → ℤ) : ∃ (q : ℚ) (ζ : w687479), algebraMap w687479 ℂ ζ = exp (2 * Real.pi * I * q) ∧
      x (w957917 hM n') * w603319 t (fun j => (n' j : ZMod (M ^ 2))) (x (w957917 hM n)) =
        algebraMap w687479 E ζ * x (w957917 hM (n + n')) ∧
      ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) →
        ∃ k : ℤ, q = v137121 (fun j => n j / M) (fun j => l j) + k := by
  obtain ⟨q, hq, hq'⟩ := hshift g M hM τ hτ n n'
  obtain ⟨ζ, hζ⟩ := w390023 q
  refine ⟨q, ζ, hζ, ?_, hq'⟩
  have v₁ := w289981 hM hx (hθ z₀) h₀
  have v₂ := w289981 hM hx (hθ _) (w147711 t hM ht hper n' h₀)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at v₂
  apply w123069.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, AlgHom.commutes, hζ]
  have e := hq z₀
  rw [v₂.2 (w957917 hM n), v₁.2 (w957917 hM n'), v₁.2 (w957917 hM (n + n'))] at e
  apply mul_left_cancel₀ (mul_ne_zero v₁.1 v₂.1)
  linear_combination e

theorem w999312 (hM : 0 < M) (hx : x (w450659 hM) = 1)
    (hθ : ∀ z, w304546 M τ z ≠ 0) (w692779 : DenseRange (w443008 τ))
    (hcont : ∀ c, Continuous fun z => w304546 M τ z c) (hsupp : ∀ c, ∃ z, w304546 M τ z c ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev →
      w078688 τ x (z + w443008 τ q) (ev.comp (t q : E →ₐ[w687479] E)))
    {z₀ : Fin g → ℂ} {w123069 : E →ₐ[w687479] ℂ} (h₀ : w078688 τ x z₀ w123069) (c : w935068 g M) : x c ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := hsupp c
  have hU : IsOpen ((fun w => z₀ + w) ⁻¹' {z | w304546 M τ z c ≠ 0}) :=
    (isOpen_compl_singleton.preimage (hcont c)).preimage (continuous_const.add continuous_id)
  obtain ⟨q, hq⟩ := w692779.exists_mem_open hU ⟨z₁ - z₀, by
    show w304546 M τ (z₀ + (z₁ - z₀)) c ≠ 0
    rwa [add_sub_cancel]⟩
  have v := w289981 hM hx (hθ _) (ht q z₀ w123069 h₀)
  intro h0
  exact hq (by rw [v.2 c]; simp [h0])

theorem w837988 (hM : 0 < M) (hτ : w137641 τ) (hx : x (w450659 hM) = 1)
    (hθ : ∀ z, w304546 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev →
      w078688 τ x (z + w443008 τ q) (ev.comp (t q : E →ₐ[w687479] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → ∀ w, w078688 τ x w ev ↔ w836993 τ M (z - w))
    (hshift : w985532) {z₀ : Fin g → ℂ} {w123069 : E →ₐ[w687479] ℂ} (h₀ : w078688 τ x z₀ w123069)
    (w713276 : ∀ c, x c ≠ 0) (n l : Fin g ⊕ Fin g → ℤ) :
    w603319 t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (x (w957917 hM n)) = x (w957917 hM n) ↔
      ∃ k : ℤ, v137121 (fun j => n j / M) (fun j => l j) = k := by
  obtain ⟨q, ζ, hζ, w759487, hq⟩ := w362098 t hM hτ hx hθ ht hper hshift h₀ n (fun j => M * l j)
  obtain ⟨k₀, hk₀⟩ := hq l fun j => rfl
  rw [w612946 hM (n := fun j => (M : ℤ) * l j) (fun j => dvd_mul_right _ _), hx, one_mul,
    w142640 hM (n := n + fun j => (M : ℤ) * l j) (n' := n) (fun j => by simp)] at w759487
  rw [w759487]
  have e1 : algebraMap w687479 E ζ * x (w957917 hM n) = x (w957917 hM n) ↔ ζ = 1 := by
    constructor
    · intro h
      have h2 : (algebraMap w687479 E ζ - 1) * x (w957917 hM n) = 0 := by
        rw [sub_mul, h, one_mul, sub_self]
      have h3 := (mul_eq_zero.1 h2).resolve_right (w713276 _)
      exact (algebraMap w687479 E).injective (by rw [map_one]; exact sub_eq_zero.1 h3)
    · rintro rfl
      simp
  have e2 : ζ = 1 ↔ ∃ k : ℤ, q = k := by
    rw [← (algebraMap w687479 ℂ).injective.eq_iff, map_one, hζ, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h3 : (q : ℂ) = k := mul_left_cancel₀ h2 (by linear_combination hk)
      exact ⟨k, by exact_mod_cast h3⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
  rw [e1, e2, hk₀]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - k₀, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + k₀, by push_cast; linarith⟩

theorem w563254 (hM : 0 < M) (hτ : w137641 τ) (hx : x (w450659 hM) = 1)
    (hθ : ∀ z, w304546 M τ z ≠ 0) (hinj : Function.Injective (w443008 τ)) (w692779 : DenseRange (w443008 τ))
    (hcont : ∀ c, Continuous fun z => w304546 M τ z c) (hsupp : ∀ c, ∃ z, w304546 M τ z c ≠ 0)
    {z₀ : Fin g → ℂ} {w123069 : E →ₐ[w687479] ℂ} (h₀ : w078688 τ x z₀ w123069)
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → ∀ w521630, w078688 τ x z w521630 → w521630 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev → ∀ w, w078688 τ x w ev ↔ w836993 τ M (z - w))
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[w687479] ℂ), w078688 τ x z ev →
      w078688 τ x (z + w443008 τ q) (ev.comp (t q : E →ₐ[w687479] E)))
    (hshift : w985532) : ∃ Θ : w510663 E (v752461 g M), w666214 τ x Θ := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have w713276 := w999312 t hM hx hθ w692779 hcont hsupp ht h₀
  have hfix := w837988 t hM hτ hx hθ ht hper hshift h₀ w713276
  have w432643 : (M : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) := ⟨M, by push_cast; ring⟩
  have hr : ∀ n : Fin g ⊕ Fin g → ℤ, v455516 hM x (fun j => (n j : ZMod (M ^ 2))) = x (w957917 hM n) :=
    fun n => congrArg x (w142640 hM fun j => w432643.trans (w264753 hM n j))
  have w157548 : ∀ v : Fin g ⊕ Fin g → ℤ, (∀ e : Fin g ⊕ Fin g → ℤ,
      ∃ k : ℤ, v137121 (fun j => (v j : ℚ) / M) (fun j => (e j : ℚ)) = k) → ∀ j, (M : ℤ) ∣ v j := by
    intro v w573381 j
    obtain ⟨k, hk⟩ := w920150 _ w573381 j
    rw [div_eq_iff hM'] at hk
    exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
  have hrep : ∀ a ∈ v610481 g M, ∀ j, (M : ℤ) ∣ w064466 a j := fun a ha =>
    (w837698 hM _).1 (by rw [w748756 hM a]; exact ha)
  refine ⟨⟨w603319 t, v610481 g M, v455516 hM x, w716427 t hM ht hper huniq h₀, ?_, fun m => w713276 _, ?_, ?_, ?_,
    ?_⟩, ⟨fun n z ev h => w147711 t hM ht hper n h, ?_, ?_⟩⟩
  ·
    intro a ha
    have h1 := ht (fun j => (w064466 a j : ℚ) / M) z₀ w123069 h₀
    have e : w123069.comp (t (fun j => (w064466 a j : ℚ) / M) : E →ₐ[w687479] E) = w123069 := by
      ext y
      exact congrArg w123069 (ha y)
    rw [e] at h1
    obtain ⟨k, hk⟩ := (hper z₀ w123069 h₀ _).1 h1
    rw [sub_add_cancel_left, ← w543931] at hk
    funext j
    have h2 := congrFun (hinj hk) j
    simp only [Pi.neg_apply] at h2
    have h3 : (w064466 a j : ℚ) = -((M : ℚ) * M) * k j := by
      have h4 := congrArg (· * (M : ℚ)) h2
      simp only [neg_mul, div_mul_cancel₀ _ hM'] at h4
      linear_combination -h4
    have h5 : w064466 a j = -((M : ℤ) * M) * k j := by exact_mod_cast h3
    show a j = 0
    rw [← w386895 hM a j, h5, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-k j, by push_cast; ring⟩
  ·
    intro m m'
    obtain ⟨q, ζ, hζ, w759487, -⟩ :=
      w362098 t hM hτ hx hθ ht hper hshift h₀ (w064466 m) (w064466 m')
    rw [w748756 hM m'] at w759487
    have w396909 : ζ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hζ
      exact Complex.exp_ne_zero _ hζ.symm
    refine ⟨ζ⁻¹, ?_⟩
    show x (w957917 hM (w064466 (m + m'))) =
      ζ⁻¹ • (x (w957917 hM (w064466 m')) * w603319 t m' (x (w957917 hM (w064466 m))))
    rw [w759487, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ w396909, map_one, one_mul]
    exact congrArg x (w142640 hM fun j => w432643.trans (w769751 hM m m' j))
  ·
    intro l hl
    refine ⟨1, ?_⟩
    show algebraMap w687479 E 1 = x (w957917 hM (w064466 l))
    rw [w612946 hM (hrep l hl), hx, map_one]
  ·
    intro l hl w343514
    have hl₁ : ∀ j, ∃ c, w064466 l j = M * c := hrep l hl
    choose u hu using hl₁
    have hl' : (fun j => ((M * u j : ℤ) : ZMod (M ^ 2))) = l := by
      funext j
      rw [← hu j, w386895 hM]
    have hu' : ∀ j, (M : ℤ) ∣ u j := w157548 u fun e => by
      have h1 := w343514 (fun j => (e j : ZMod (M ^ 2)))
      rw [hr e, ← hl'] at h1
      obtain ⟨k, hk⟩ := (hfix e u).1 h1
      rw [w916930] at hk
      exact ⟨-k, by push_cast; linarith⟩
    rw [← hl']
    funext j
    obtain ⟨w, hw⟩ := hu' j
    show ((M * u j : ℤ) : ZMod (M ^ 2)) = 0
    rw [hw, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, by push_cast; ring⟩
  ·
    intro m hm
    rw [← w748756 hM m]
    refine (w837698 hM _).2 (w157548 _ fun e => (hfix (w064466 m) e).1 ?_)
    have h1 := hm _ ((w837698 hM (fun j => (M : ℤ) * e j)).2 fun j => dvd_mul_right _ _)
    exact h1
  ·
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨fun j => M * m j, ?_, (w837698 hM _).2 fun j => dvd_mul_right _ _⟩
      congr 1
      funext j
      push_cast
      field_simp
    · rintro ⟨n, rfl, hn⟩
      have hn₁ : ∀ j, ∃ c, n j = M * c := (w837698 hM n).1 hn
      choose m hm using hn₁
      refine ⟨m, ?_⟩
      congr 1
      funext j
      rw [hm j]
      push_cast
      field_simp
  ·
    intro l n
    show w603319 t _ (v455516 hM x _) = v455516 hM x _ ↔ _
    rw [hr n, hfix n l, w703680]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩

end Field

end w456143

open w456143 in
public theorem w968318 : w021382 := by
  intro w246785 w319278 w403742 w756927 hTS
  unfold w456143 w368175 w429209
  intro inst g M hM τ hE hτ E _ _ x hx
  obtain ⟨hθ, -, -, w692779, hinj, w990265⟩ := w246785 g M hM τ hE hτ
  obtain ⟨-, hgen⟩ := w319278 g M hM τ hE hτ E x hx
  obtain ⟨z, ev, w573381, -⟩ := (dense_of_mem_residual (hgen Unit)).nonempty
  have w688492 := w403742 g M hM τ hE hτ E x hx
  choose t ht using w756927 g M hM τ hE hτ E x hx
  exact w563254 t hM hτ.1 hx.2.1 hθ hinj w692779 (fun c => (w990265 c).1.continuous) (fun c => (w990265 c).2)
    (w573381 ()) (fun z ev h => (w688492 z ev h).1) (fun z ev h => (w688492 z ev h).2.2.1) ht hTS

end w439130.w611278.Dual
