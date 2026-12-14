module
public import P.M52630
import P.M59562

@[expose] public section

noncomputable section

namespace w439130.w611278.w254082

open MeasureTheory MvPolynomial w429382 Filter Topology

section Values

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : w935068 g M ≃ w935068 g M}
  {ε : w935068 g M → ℂ}

theorem w239710 (P : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * w304546 M τ z (σ c)) P z = w029429 s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * w304546 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

theorem w811725 (P Q : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    w029429 s τ σ ε (P * Q) z =
      w029429 s τ σ ε P z * w029429 s τ σ ε Q z := by
  simp [w029429, MvPolynomial.eval₂_mul]

theorem w765334 (P Q : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    w029429 s τ σ ε (P + Q) z =
      w029429 s τ σ ε P z + w029429 s τ σ ε Q z := by
  simp [w029429, MvPolynomial.eval₂_add]

theorem w185521
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P : MvPolynomial (w935068 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    w029429 s τ σ ε P z = 0 := by
  have hP : P ∈ w669031 L s τ M σ ε := by
    rw [← w441061]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← w239710]
  exact h1

theorem w314803 (hτ : w137641 τ)
    (P : MvPolynomial (w935068 g M) L) :
    Differentiable ℂ (w029429 s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : w029429 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [w029429]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : w029429 s τ σ ε (p + q) =
        fun z => w029429 s τ σ ε p z + w029429 s τ σ ε q z :=
      funext fun z => w765334 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : w029429 s τ σ ε (p * MvPolynomial.X c) =
        fun z => w029429 s τ σ ε p z * (ε c * w304546 M τ z (σ c)) := by
      funext z
      rw [w811725]
      simp [w029429]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (w093723 hτ.2 (σ c)))

theorem w742571
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P Q : MvPolynomial (w935068 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    w029429 s τ σ ε P z = w029429 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := w185521 w441061 h0 z
  simp only [w029429, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

theorem w748866 (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P : MvPolynomial (w935068 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, w029429 s τ σ ε P z ≠ 0 := by
  refine w803608 (w314803 hτ P) ?_
  by_contra w264725
  push Not at w264725
  apply h
  have hP : P ∈ w669031 L s τ M σ ε := by
    rw [w669031, RingHom.mem_ker]
    funext z
    rw [w239710]
    exact w264725 z
  rw [← w441061] at hP
  exact hP

def w152585 (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (k : F) : Set (Fin g → ℂ) :=
  {u | ∃ AB : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
    ρ AB.2 ≠ 0 ∧ k = ρ AB.1 / ρ AB.2 ∧ w029429 s τ σ ε AB.2 u ≠ 0}

open Classical in
def w385235 (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) (k : F) (u : Fin g → ℂ) : ℂ :=
  if h : u ∈ w152585 s τ σ ε ρ k then
    w029429 s τ σ ε h.choose.1 u / w029429 s τ σ ε h.choose.2 u
  else 0

theorem w241414 (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (w935068 g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (w955620 : w029429 s τ σ ε B u ≠ 0) :
    w385235 s τ σ ε ρ k u = w029429 s τ σ ε A u / w029429 s τ σ ε B u := by
  have hu : u ∈ w152585 s τ σ ε ρ k := ⟨(A, B), hB, hk, w955620⟩
  rw [w385235, dite_eq_left hu]
  obtain ⟨hB', hk', w421581⟩ := hu.choose_spec
  have w168253 : ρ (hu.choose.1 * B) = ρ (A * hu.choose.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hB' hB).1 (hk'.symm.trans hk)
  have h1 := w742571 w441061 w168253 u
  rw [w811725, w811725] at h1
  rw [div_eq_div_iff w421581 w955620]
  exact h1

theorem w324105 (hτ : w137641 τ)
    (B : MvPolynomial (w935068 g M) L) :
    IsOpen {u | w029429 s τ σ ε B u ≠ 0} :=
  isOpen_ne_fun (w314803 hτ B).continuous continuous_const

theorem w080010 (hτ : w137641 τ) (k : F) :
    IsOpen (w152585 s τ σ ε ρ k) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨AB, hB, hk, w955620⟩
  exact Filter.mem_of_superset ((w324105 hτ AB.2).mem_nhds w955620)
    fun v w573381 => ⟨AB, hB, hk, w573381⟩

theorem w545649 (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (w935068 g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (w955620 : w029429 s τ σ ε B u ≠ 0) :
    w385235 s τ σ ε ρ k =ᶠ[𝓝 u]
      fun v => w029429 s τ σ ε A v / w029429 s τ σ ε B v := by
  filter_upwards [(w324105 hτ B).mem_nhds w955620] with v w573381
  exact w241414 w441061 hB hk w573381

theorem w663256 (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε) {k : F} {u : Fin g → ℂ}
    (hu : u ∈ w152585 s τ σ ε ρ k) :
    DifferentiableAt ℂ (w385235 s τ σ ε ρ k) u := by
  obtain ⟨⟨A, B⟩, hB, hk, w955620⟩ := hu
  have hd : DifferentiableAt ℂ
      (fun v => w029429 s τ σ ε A v / w029429 s τ σ ε B v) u := by
    simp only [div_eq_mul_inv]
    exact ((w314803 hτ A) u).fun_mul
      (((w314803 hτ B) u).fun_inv w955620)
  exact hd.congr_of_eventuallyEq (w545649 hτ w441061 hB hk w955620)

theorem w075749 (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε) {k : F}
    (hex : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2) :
    ∃ Q : MvPolynomial (w935068 g M) L, (∀ᵐ u, w029429 s τ σ ε Q u ≠ 0) ∧
      ∀ u, w029429 s τ σ ε Q u ≠ 0 →
        w692027 s τ σ ε ρ k =ᶠ[𝓝 u] w385235 s τ σ ε ρ k := by
  refine ⟨hex.choose.2, w748866 hτ w441061 hex.choose_spec.1, fun u hu => ?_⟩
  have w990265 : w692027 s τ σ ε ρ k = fun v =>
      w029429 s τ σ ε hex.choose.1 v / w029429 s τ σ ε hex.choose.2 v := by
    funext v
    rw [w692027, dite_eq_left hex]
  rw [w990265]
  exact (w545649 hτ w441061 hex.choose_spec.1 hex.choose_spec.2 hu).symm

theorem w084520 (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    (a : L) (u : Fin g → ℂ) :
    u ∈ w152585 s τ σ ε ρ (algebraMap L F a) ∧
      w385235 s τ σ ε ρ (algebraMap L F a) u = s a := by
  have h1 : ρ 1 ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  have hk : algebraMap L F a = ρ (C a) / ρ 1 := by
    rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hu : w029429 s τ σ ε (1 : MvPolynomial (w935068 g M) L) u ≠ 0 := by
    simp [w029429]
  refine ⟨⟨(C a, 1), h1, hk, hu⟩, ?_⟩
  rw [w241414 w441061 h1 hk hu]
  simp [w029429]

theorem w718712 (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε) {a b : F}
    {u : Fin g → ℂ} (ha : u ∈ w152585 s τ σ ε ρ a) (hb : u ∈ w152585 s τ σ ε ρ b) :
    u ∈ w152585 s τ σ ε ρ (a + b) ∧
      w385235 s τ σ ε ρ (a + b) u =
        w385235 s τ σ ε ρ a u + w385235 s τ σ ε ρ b u := by
  obtain ⟨⟨A, B⟩, hB, hk, w955620⟩ := ha
  obtain ⟨⟨A', B'⟩, hB', hk', w421581⟩ := hb
  dsimp only at hB hk w955620 hB' hk' w421581
  have w347809 : ρ (B * B') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hB hB'
  have w053627 : a + b = ρ (A * B' + B * A') / ρ (B * B') := by
    rw [hk, hk', div_add_div _ _ hB hB', map_add, map_mul, map_mul, map_mul]
  have w380632 : w029429 s τ σ ε (B * B') u ≠ 0 := by
    rw [w811725]
    exact mul_ne_zero w955620 w421581
  refine ⟨⟨(A * B' + B * A', B * B'), w347809, w053627, w380632⟩, ?_⟩
  rw [w241414 w441061 w347809 w053627 w380632, w241414 w441061 hB hk w955620,
    w241414 w441061 hB' hk' w421581, w765334, w811725,
    w811725, w811725, div_add_div _ _ w955620 w421581]

theorem w587200 (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε) {a b : F}
    {u : Fin g → ℂ} (ha : u ∈ w152585 s τ σ ε ρ a) (hb : u ∈ w152585 s τ σ ε ρ b) :
    u ∈ w152585 s τ σ ε ρ (a * b) ∧
      w385235 s τ σ ε ρ (a * b) u =
        w385235 s τ σ ε ρ a u * w385235 s τ σ ε ρ b u := by
  obtain ⟨⟨A, B⟩, hB, hk, w955620⟩ := ha
  obtain ⟨⟨A', B'⟩, hB', hk', w421581⟩ := hb
  dsimp only at hB hk w955620 hB' hk' w421581
  have w347809 : ρ (B * B') ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hB hB'
  have w053627 : a * b = ρ (A * A') / ρ (B * B') := by
    rw [hk, hk', div_mul_div_comm, map_mul, map_mul]
  have w380632 : w029429 s τ σ ε (B * B') u ≠ 0 := by
    rw [w811725]
    exact mul_ne_zero w955620 w421581
  refine ⟨⟨(A * A', B * B'), w347809, w053627, w380632⟩, ?_⟩
  rw [w241414 w441061 w347809 w053627 w380632, w241414 w441061 hB hk w955620,
    w241414 w441061 hB' hk' w421581, w811725, w811725,
    div_mul_div_comm]

theorem w534329 {hM : 0 < M}
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {T : Set (w508860 hM ρ)} {u : Fin g → ℂ}
    (hT : ∀ k ∈ T, u ∈ w152585 s τ σ ε ρ (k : F)) {k : w508860 hM ρ}
    (hk : k ∈ Algebra.adjoin L T) : u ∈ w152585 s τ σ ε ρ (k : F) := by
  induction hk using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap a => exact (w084520 w441061 a u).1
  | add x y _ _ hx hy => exact (w718712 w441061 hx hy).1
  | mul x y _ _ hx hy => exact (w587200 w441061 hx hy).1

def w084487 {hM : 0 < M} (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    (m : w219925 L (w508860 hM ρ) g) (u : Fin g → ℂ)
    (hu : ∀ r : m.ring, u ∈ w152585 s τ σ ε ρ ((r : w508860 hM ρ) : F)) :
    m.ring →+* ℂ where
  toFun r := w385235 s τ σ ε ρ ((r : w508860 hM ρ) : F) u
  map_one' := by
    have h := (w084520 w441061 (1 : L) u).2
    simp only [map_one] at h
    exact h
  map_mul' x y := (w587200 w441061 (hu x) (hu y)).2
  map_zero' := by
    have h := (w084520 w441061 (0 : L) u).2
    simp only [map_zero] at h
    exact h
  map_add' x y := (w718712 w441061 (hu x) (hu y)).2

theorem w734886 {hM : 0 < M}
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    (m : w219925 L (w508860 hM ρ) g) (u : Fin g → ℂ)
    (hu : ∀ r : m.ring, u ∈ w152585 s τ σ ε ρ ((r : w508860 hM ρ) : F)) :
    (w084487 w441061 m u hu).comp (algebraMap L m.ring) = s :=
  RingHom.ext fun a => (w084520 w441061 a u).2

end Values

section Points

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : w935068 g M ≃ w935068 g M}
  {ε : w935068 g M → ℂ}

theorem w709611 {S : Type} [CommSemiring S] (f : L →+* S) {d : ℕ}
    {B : MvPolynomial (w935068 g M) L} (hB : B.IsHomogeneous d) (a : S)
    (x : w935068 g M → S) :
    eval₂ f (fun c => a * x c) B = a ^ d * eval₂ f x B := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have w795580 : ∑ i, e i = d := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp he) (hB.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

def w177531 {hM : 0 < M} (m : w219925 L (w508860 hM ρ) g) :
    m.ring →ₐ[L] F :=
  (w508860 hM ρ).val.comp m.ring.val

theorem w603143 {hM : 0 < M}
    (m : w219925 L (w508860 hM ρ) g) : Function.Injective (w177531 m) :=
  Subtype.val_injective.comp Subtype.val_injective

theorem w144566 {hM : 0 < M}
    {m : w219925 L (w508860 hM ρ) g} (hm : ∀ c, w944897 hM ρ c ∈ m.ring)
    {d : ℕ} {B : MvPolynomial (w935068 g M) L} (hB : B.IsHomogeneous d) :
    w177531 m (aeval (fun c => (⟨w944897 hM ρ c, hm c⟩ : m.ring)) B) =
      ρ B / ρ (X (w450659 hM)) ^ d := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ht : (fun c => w177531 m (⟨w944897 hM ρ c, hm c⟩ : m.ring)) =
      fun c => (ρ (X (w450659 hM)))⁻¹ * ρ (X c) := by
    funext c
    exact div_eq_inv_mul _ _
  rw [ht, aeval_def, w709611 _ hB, ← aeval_def, inv_pow, inv_mul_eq_div]
  congr 1
  exact (DFunLike.congr_fun (aeval_unique ρ) B).symm

theorem w445522 {hM : 0 < M}
    {m : w219925 L (w508860 hM ρ) g} (hm : ∀ c, w944897 hM ρ c ∈ m.ring)
    (w775088 : ∀ P ∈ RingHom.ker ρ, aeval (fun c => w944897 hM ρ c) P = 0)
    {P : MvPolynomial (w935068 g M) L} (hP : P ∈ RingHom.ker ρ) :
    aeval (fun c => (⟨w944897 hM ρ c, hm c⟩ : m.ring)) P = 0 := by
  apply Subtype.val_injective
  have h := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun c => (⟨w944897 hM ρ c, hm c⟩ : m.ring)) m.ring.val) P
  rw [ZeroMemClass.coe_zero]
  exact h.trans (w775088 P hP)

theorem w795540 [IsEmpty (Fin g)] (z : Fin g → ℂ)
    (c : w935068 g M) : w304546 M τ z c = 1 := by
  rw [w304546, tsum_eq_single 0 fun n hn => absurd (Subsingleton.elim n 0) hn]
  simp [dotProduct]

theorem w435531 (hM : 0 < M)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε) (hε : ∀ c, ‖ε c‖ = 1)
    (m : w219925 L (w508860 hM ρ) g) : ρ (X (w450659 hM)) ≠ 0 := by
  intro h0
  have hbot : ∀ k : w508860 hM ρ, ∃ a : L, algebraMap L _ a = k := by
    intro k
    have hle : w508860 hM ρ ≤ ⊥ := by
      rw [w508860, IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      have w918091 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
      simp only [w918091, div_zero]
      exact zero_mem _
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hle k.2)
    exact ⟨a, Subtype.ext ha⟩
  have hempty : IsEmpty (Fin g) := ⟨fun j => by
    obtain ⟨a, ha⟩ := hbot (m.coord j)
    apply m.isTranscendenceBasis.1.transcendental j
    rw [← ha]
    exact isAlgebraic_algebraMap a⟩
  have h1 := w185521 (σ := σ) (ε := ε) w441061 h0 0
  rw [w029429, eval₂_X, w795540, mul_one] at h1
  have h2 := hε (w450659 hM)
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

theorem w055076 (hM : 0 < M) (hτ : w137641 τ)
    (hshift : w665666) (w111471 : w559888)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    (w775088 : ∀ P ∈ RingHom.ker ρ, aeval (fun c => w944897 hM ρ c) P = 0)
    (himage : w297811 ρ s τ σ ε) {m : w219925 L (w508860 hM ρ) g}
    (w003287 : w350999 hM m) (w966046 : ρ (X (w450659 hM)) ≠ 0)
    (φ : m.ring →+* ℂ) (hφ : φ.comp (algebraMap L m.ring) = s) :
    ∃ u ∈ w997552 τ M, ∀ r : m.ring,
      u ∈ w152585 s τ σ ε ρ ((r : w508860 hM ρ) : F) ∧
        φ r = w385235 s τ σ ε ρ ((r : w508860 hM ρ) : F) u := by
  set w := ρ (X (w450659 hM)) with hw
  let t : w935068 g M → m.ring := fun c => ⟨w944897 hM ρ c, w003287.1 c⟩
  let p : w935068 g M → ℂ := fun c => φ (t c)
  have hφa : ∀ P, φ (aeval t P) = eval₂ s p P := by
    intro P
    rw [aeval_def, eval₂_comp_left, hφ]
    rfl
  have w846707 : t (w450659 hM) = 1 := by
    apply w603143 m
    rw [map_one]
    exact div_self w966046
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := congrFun h (w450659 hM)
    simp only [p, w846707, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have w509340 : ∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0 := by
    intro P hP
    rw [← hφa, w445522 w003287.1 w775088 hP, map_zero]
  obtain ⟨z, κ, hκ, hpz⟩ := himage p hp0 w509340
  obtain ⟨a, b, hab⟩ := hshift g M τ hM hτ z
  obtain ⟨e, he, w629826⟩ := w111471 g M τ σ ε hM hτ z a b
  refine ⟨z + w695093 τ M a b, hab, fun r => ?_⟩
  set u := z + w695093 τ M a b with hu
  have w710571 : p = fun c => (κ * e⁻¹) * w978366 M τ σ ε u c := by
    funext c
    have h1 := congrFun hpz c
    have h2 := congrFun w629826 c
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, mul_assoc κ, inv_mul_cancel_left₀ he]
  have w107972 : ∀ {d : ℕ} {A : MvPolynomial (w935068 g M) L}, A.IsHomogeneous d →
      eval₂ s p A = (κ * e⁻¹) ^ d * w029429 s τ σ ε A u := by
    intro d A hA
    rw [w710571, w709611 s hA]
    rfl
  obtain ⟨d, A, B, hA, hB, w759598, hr, β, hβ, w326949⟩ := w003287.2 (r : w508860 hM ρ) r.2
  have w721472 : w ^ d ≠ 0 := pow_ne_zero _ w966046
  have hBt : w177531 m (aeval t B) = ρ B / w ^ d := w144566 w003287.1 hB
  have w552858 : w177531 m (aeval t A) = ρ A / w ^ d := w144566 w003287.1 hA
  have hinv : aeval t B * (⟨β, hβ⟩ : m.ring) = 1 := by
    apply w603143 m
    rw [map_mul, map_one, hBt]
    change ρ B / w ^ d * ((β : w508860 hM ρ) : F) = 1
    rw [w326949, ← hw]
    field_simp
  have w294697 : r * aeval t B = aeval t A := by
    apply w603143 m
    rw [map_mul, hBt, w552858]
    change ((r : w508860 hM ρ) : F) * (ρ B / w ^ d) = ρ A / w ^ d
    rw [hr]
    field_simp
  have w540535 : φ (aeval t B) ≠ 0 := by
    intro h
    have h1 := congrArg φ hinv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have w955620 : w029429 s τ σ ε B u ≠ 0 := by
    intro h
    apply w540535
    rw [hφa, w107972 hB, h, mul_zero]
  have hk : (κ * e⁻¹) ^ d ≠ 0 := pow_ne_zero _ (mul_ne_zero hκ (inv_ne_zero he))
  have w290478 : φ r = w029429 s τ σ ε A u / w029429 s τ σ ε B u := by
    have h1 := congrArg φ w294697
    rw [map_mul, hφa, hφa, w107972 hB, w107972 hA] at h1
    rw [eq_div_iff w955620]
    apply mul_left_cancel₀ hk
    linear_combination h1
  exact ⟨⟨(A, B), w759598, hr, w955620⟩, by rw [w290478, w241414 w441061 w759598 hr w955620]⟩

end Points

end w439130.w611278.w254082
