module
public import P.M54826
import P.M59562
import P.M09948
import P.M59580
import P.M23442

public section

noncomputable section

namespace w439130.w611278

open MeasureTheory MvPolynomial w429382 Filter Topology w681647
  w661293 w314809

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : w935068 g M ≃ w935068 g M}
  {ε : w935068 g M → ℂ}

private theorem w239710 (P : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * w304546 M τ z (σ c)) P z = w029429 s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * w304546 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem w811725 (P Q : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    w029429 s τ σ ε (P * Q) z =
      w029429 s τ σ ε P z * w029429 s τ σ ε Q z := by
  simp [w029429, MvPolynomial.eval₂_mul]

private theorem w765334 (P Q : MvPolynomial (w935068 g M) L)
    (z : Fin g → ℂ) :
    w029429 s τ σ ε (P + Q) z =
      w029429 s τ σ ε P z + w029429 s τ σ ε Q z := by
  simp [w029429, MvPolynomial.eval₂_add]

private theorem w185521
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P : MvPolynomial (w935068 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    w029429 s τ σ ε P z = 0 := by
  have hP : P ∈ w669031 L s τ M σ ε := by
    rw [← w441061]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← w239710]
  exact h1

private theorem w314803 (hτ : w137641 τ)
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

private theorem w409083 (hτ : w137641 τ)
    (P : MvPolynomial (w935068 g M) L) (v : Fin g → ℂ) :
    Differentiable ℂ fun z => fderiv ℂ (w029429 s τ σ ε P) z v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : w029429 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [w029429]
    have h0 : (fun z => fderiv ℂ (fun _ : Fin g → ℂ => s a) z v) = fun _ => 0 :=
      funext fun z => by simp
    rw [this, h0]
    exact differentiable_const _
  | add p q hp hq =>
    have : w029429 s τ σ ε (p + q) =
        fun z => w029429 s τ σ ε p z + w029429 s τ σ ε q z :=
      funext fun z => w765334 p q z
    have e : (fun z => fderiv ℂ (w029429 s τ σ ε (p + q)) z v) = fun z =>
        fderiv ℂ (w029429 s τ σ ε p) z v +
          fderiv ℂ (w029429 s τ σ ε q) z v := by
      funext z
      rw [this, fderiv_fun_add (w314803 hτ p z)
        (w314803 hτ q z)]
      rfl
    rw [e]
    exact hp.add hq
  | mul_X p c hp =>
    have hθ : Differentiable ℂ fun z => w304546 M τ z (σ c) :=
      w093723 hτ.2 (σ c)
    have hh : Differentiable ℂ fun z => ε c * w304546 M τ z (σ c) :=
      (differentiable_const _).mul hθ
    have : w029429 s τ σ ε (p * MvPolynomial.X c) =
        fun z => w029429 s τ σ ε p z * (ε c * w304546 M τ z (σ c)) := by
      funext z
      rw [w811725]
      simp [w029429]
    have e : (fun z => fderiv ℂ (w029429 s τ σ ε (p * MvPolynomial.X c)) z v) =
        fun z => w029429 s τ σ ε p z *
            (ε c * fderiv ℂ (fun w => w304546 M τ w (σ c)) z v) +
          ε c * w304546 M τ z (σ c) * fderiv ℂ (w029429 s τ σ ε p) z v := by
      funext z
      rw [this, fderiv_fun_mul (w314803 hτ p z) (hh z),
        fderiv_const_mul (hθ z)]
      simp
    rw [e]
    exact ((w314803 hτ p).mul
      ((differentiable_const _).mul (w709439 hτ.2 (σ c) v))).add
      (hh.mul hp)

private theorem w941246
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P : MvPolynomial (w935068 g M) L} (h : ρ P ≠ 0) :
    ∃ z, w029429 s τ σ ε P z ≠ 0 := by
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

private theorem w748866 (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P : MvPolynomial (w935068 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, w029429 s τ σ ε P z ≠ 0 :=
  w803608 (w314803 hτ P)
    (w941246 w441061 h)

private theorem w742571
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε)
    {P Q : MvPolynomial (w935068 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    w029429 s τ σ ε P z = w029429 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := w185521 w441061 h0 z
  simp only [w029429, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

variable (s τ σ ε) in
private def w908966 (d : ℕ) (P : MvPolynomial (w935068 g M) L) : Prop :=
  ∀ z w : Fin g → ℂ, ∀ E : ℂ, (∀ c, w304546 M τ w c = E * w304546 M τ z c) →
    w029429 s τ σ ε P w = E ^ d * w029429 s τ σ ε P z

private theorem w931469 (a : L) : w908966 s τ σ ε 0 (MvPolynomial.C a) :=
  fun z w E _ => by simp [w029429]

private theorem w500664 : w908966 s τ σ ε 0 (1 : MvPolynomial _ L) :=
  fun z w E _ => by simp [w029429]

private theorem w037957 (d : ℕ) :
    w908966 s τ σ ε d (0 : MvPolynomial (w935068 g M) L) :=
  fun z w E _ => by simp [w029429]

private theorem w730018 (c : w935068 g M) :
    w908966 s τ σ ε 1 (MvPolynomial.X c : MvPolynomial _ L) :=
  fun z w E hE => by simp only [w029429, eval₂_X, hE]; ring

private theorem w908966.mul {d d' : ℕ} {P P' : MvPolynomial (w935068 g M) L}
    (h : w908966 s τ σ ε d P) (h' : w908966 s τ σ ε d' P') :
    w908966 s τ σ ε (d + d') (P * P') := fun z w E hE => by
  rw [w811725, w811725, h z w E hE, h' z w E hE]
  ring

private theorem w908966.add {d : ℕ} {P P' : MvPolynomial (w935068 g M) L}
    (h : w908966 s τ σ ε d P) (h' : w908966 s τ σ ε d P') :
    w908966 s τ σ ε d (P + P') := fun z w E hE => by
  rw [w765334, w765334, h z w E hE, h' z w E hE]
  ring

private theorem w214329 (hM : 0 < M) (k : w508860 hM ρ) :
    ∃ (A B : MvPolynomial (w935068 g M) L) (d : ℕ), ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      w908966 s τ σ ε d A ∧ w908966 s τ σ ε d B := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, 0, by simp, by simp [h0], w037957 0, w500664⟩
    · exact ⟨MvPolynomial.X c, _, 1, h0, rfl, w730018 c, w730018 _⟩
  | algebraMap x =>
    exact ⟨MvPolynomial.C x, 1, 0, by simp, by simp, w931469 x, w500664⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, w146387⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, w376242⟩ := hy
    refine ⟨P * Q' + P' * Q, Q * Q', d + d', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring, ?_, w146387.mul w376242⟩
    refine (hP1.mul w376242).add ?_
    rw [add_comm]
    exact hP2.mul w146387
  | inv x _ hx =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, w146387⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, 0, by simp, by simp [hP], w037957 0, w500664⟩
    · exact ⟨Q, P, d, hP, by rw [inv_div], w146387, hP1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, w146387⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, w376242⟩ := hy
    exact ⟨P * P', Q * Q', d + d', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm],
      hP1.mul hP2, w146387.mul w376242⟩

private theorem w026450 (hM : 0 < M) (k : w508860 hM ρ) :
    ∃ A B : MvPolynomial (w935068 g M) L, ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      w692027 s τ σ ε ρ (k : F) =
        fun z => w029429 s τ σ ε A z / w029429 s τ σ ε B z := by
  obtain ⟨P, Q, _, hQ, hk, -, -⟩ := w214329 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  have hex : ∃ PQ : MvPolynomial (w935068 g M) L × MvPolynomial (w935068 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  refine ⟨hex.choose.1, hex.choose.2, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
  funext z
  rw [w692027, dite_eq_left_of_eq_true (eq_true hex)]

private theorem w690670 (hM : 0 < M) (hτ : w137641 τ)
    (w441061 : RingHom.ker ρ = w669031 L s τ M σ ε) (k : w508860 hM ρ)
    (p q : Fin g → ℤ) :
    ∀ᵐ z, (fun w => w692027 s τ σ ε ρ (k : F) (w + w695093 τ M p q)) =ᶠ[𝓝 z]
      w692027 s τ σ ε ρ (k : F) := by
  obtain ⟨P, Q, hQ, hk, w990265⟩ :=
    w026450 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  obtain ⟨A, B, d, hB, hk', hA, hBs⟩ :=
    w214329 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  set v := w695093 τ M p q
  have w168253 : ∀ w, w029429 s τ σ ε P w * w029429 s τ σ ε B w =
      w029429 s τ σ ε A w * w029429 s τ σ ε Q w := by
    intro w
    have h1 : ρ (P * B) = ρ (A * Q) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hQ hB).1 (hk.symm.trans hk')
    have h2 := w742571 w441061 h1 w
    rwa [w811725, w811725] at h2
  have w308868 := w314803 (s := s) (σ := σ) (ε := ε) hτ Q
  have w259668 := w314803 (s := s) (σ := σ) (ε := ε) hτ B
  have w200534 : Differentiable ℂ (w029429 s τ σ ε Q ∘ fun z => z + v) :=
    w308868.comp (differentiable_id.add_const v)
  have w715335 : ∀ᵐ z, w029429 s τ σ ε Q (z + v) ≠ 0 := by
    refine w803608 w200534 ?_
    obtain ⟨z, hz⟩ := w941246 w441061 hQ
    exact ⟨z - v, by simpa using hz⟩
  filter_upwards [w748866 hτ w441061 hQ, w715335,
    w748866 hτ w441061 hB] with z w922698 hz2 hz3
  have hU : IsOpen ({w | w029429 s τ σ ε Q w ≠ 0} ∩
      ({w | w029429 s τ σ ε Q (w + v) ≠ 0} ∩ {w | w029429 s τ σ ε B w ≠ 0})) :=
    (isOpen_ne_fun w308868.continuous continuous_const).inter
      ((isOpen_ne_fun w200534.continuous continuous_const).inter
        (isOpen_ne_fun w259668.continuous continuous_const))
  filter_upwards [hU.mem_nhds ⟨w922698, hz2, hz3⟩] with w hw
  obtain ⟨hw1, w503105, w466624⟩ := hw
  obtain ⟨E, hE, w131366⟩ := w658251 hτ.1 hM p q w
  have w088162 := hA w (w + v) E w131366
  have w573568 := hBs w (w + v) E w131366
  have w426862 : E ^ d ≠ 0 := pow_ne_zero _ hE
  rw [w990265]
  simp only
  rw [div_eq_div_iff w503105 hw1]
  have c1 := w168253 w
  have c2 := w168253 (w + v)
  rw [w088162, w573568] at c2
  apply mul_left_cancel₀ (mul_ne_zero w426862 w466624)
  linear_combination (w029429 s τ σ ε Q w) * c2 -
    (E ^ d * w029429 s τ σ ε Q (w + v)) * c1

end Realize

private theorem w117357 {g : ℕ} {A B : (Fin g → ℂ) → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {z : Fin g → ℂ} (hz : B z ≠ 0) (v : Fin g → ℂ) :
    fderiv ℂ (fun w => A w / B w) z v * B z ^ 2 =
      fderiv ℂ A z v * B z - A z * fderiv ℂ B z v := by
  have hR : DifferentiableAt ℂ (fun w => A w / B w) z := by
    simp only [div_eq_mul_inv]
    exact (hA z).fun_mul ((hB z).fun_inv hz)
  have w000881 : (fun w => A w / B w * B w) =ᶠ[𝓝 z] A :=
    (hB.continuous.continuousAt.eventually_ne hz).mono fun w hw => div_mul_cancel₀ (A w) hw
  have h1 : fderiv ℂ (fun w => A w / B w * B w) z = fderiv ℂ A z := w000881.fderiv_eq
  rw [fderiv_fun_mul hR (hB z)] at h1
  have h2 := congrArg (fun T : (Fin g → ℂ) →L[ℂ] ℂ => T v) h1
  simp only [add_apply, smul_apply, smul_eq_mul] at h2
  rw [← h2]
  field_simp
  ring

private theorem w175676 {g : ℕ} {ι : Type} (u : Finset ι)
    (f : ι → (Fin g → ℂ) → ℂ) (h : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun z => ∏ i ∈ u, f i z := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const _
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

private theorem w076885 {g : ℕ} {N : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j k, Differentiable ℂ fun z => N z j k) : Differentiable ℂ fun z => (N z).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun π _ => (differentiable_const _).mul
    (w175676 Finset.univ (fun i z => N z (π i) i) fun i => h _ _)

theorem w400757 : w044985 := by
  intro g M hM L _ _ F _ _ ρ s τ σ ε m hτ _ w441061 hsep hreg
  choose A B hB hk w990265 using fun k : w508860 hM ρ =>
    w026450 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  let T := w029429 s τ σ ε
  have w416322 : ∀ P, Differentiable ℂ (T P) := fun P => w314803 hτ P
  let f : w508860 hM ρ := m.coeff
  let x : Fin g → w508860 hM ρ := fun j => m.coord j
  let D : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun j k =>
    fderiv ℂ (T (A (x j))) z (Pi.single k 1) * T (B (x j)) z -
      T (A (x j)) z * fderiv ℂ (T (B (x j))) z (Pi.single k 1)
  let w369169 : (Fin g → ℂ) → ℂ := fun z => T (A f) z * (D z).det
  let w333723 : (Fin g → ℂ) → ℂ := fun z => T (B f) z * ∏ j, T (B (x j)) z ^ 2
  have w513159 : Differentiable ℂ w369169 := (w416322 _).mul (w076885 fun j k =>
    ((w409083 hτ _ _).mul (w416322 _)).sub
      ((w416322 _).mul (w409083 hτ _ _)))
  have w308868 : Differentiable ℂ w333723 :=
    (w416322 _).mul (w175676 Finset.univ
      (fun j z => T (B (x j)) z ^ 2) fun j => (w416322 _).pow 2)
  have w926297 : ∀ᵐ z, T (B f) z ≠ 0 ∧ ∀ j, T (B (x j)) z ≠ 0 :=
    (w748866 hτ w441061 (hB f)).and
      (ae_all_iff.2 fun j => w748866 hτ w441061 (hB (x j)))
  have w912463 : ∀ᵐ z, w333723 z ≠ 0 ∧ w248793 hM m s τ σ ε z = w369169 z / w333723 z := by
    filter_upwards [w926297] with z hz
    have w728137 : ∏ j, T (B (x j)) z ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz.2 j)
    refine ⟨mul_ne_zero hz.1 w728137, ?_⟩
    have hDz : D z = Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (w692027 s τ σ ε ρ ((x j : w508860 hM ρ) : F)) z
          (Pi.single k 1) := by
      ext j k
      simp only [D, Matrix.of_apply]
      rw [w990265 (x j), mul_comm (T (B (x j)) z ^ 2),
        w117357 (w416322 _) (w416322 _) (hz.2 j)]
    have w365541 : w248793 hM m s τ σ ε z =
        w692027 s τ σ ε ρ ((f : w508860 hM ρ) : F) z *
          (Matrix.of fun j k : Fin g =>
            fderiv ℂ (w692027 s τ σ ε ρ ((x j : w508860 hM ρ) : F)) z
              (Pi.single k 1)).det := rfl
    have w557112 : (Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (w692027 s τ σ ε ρ ((x j : w508860 hM ρ) : F)) z
          (Pi.single k 1)).det = (∏ j, T (B (x j)) z ^ 2) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (w692027 s τ σ ε ρ ((x j : w508860 hM ρ) : F)) z
            (Pi.single k 1)).det := by
      rw [← Matrix.det_mul_column]
      simp only [Matrix.of_apply]
    have hb := hz.1
    simp only [w369169, w333723]
    rw [w365541, hDz, w557112, w990265 f]
    have hp := w728137
    simp only [T] at hb hp ⊢
    field_simp
  have hper : ∀ p q : Fin g → ℤ, ∀ᵐ z, w248793 hM m s τ σ ε (z + w695093 τ M p q) =
      w248793 hM m s τ σ ε z := by
    intro p q
    filter_upwards [w690670 hM hτ w441061 f p q,
      ae_all_iff.2 fun j => w690670 hM hτ w441061 (x j) p q]
      with z hz w004750
    simp only [w248793]
    rw [← hz.eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [← fderiv_comp_add_right, (w004750 j).fderiv_eq]
  have hquot : ∀ p q : Fin g → ℤ, ∀ᵐ z, w333723 z ≠ 0 ∧ w333723 (z + w695093 τ M p q) ≠ 0 ∧
      w369169 (z + w695093 τ M p q) / w333723 (z + w695093 τ M p q) =
        w369169 z / w333723 z := by
    intro p q
    have w592256 := (measurePreserving_add_right volume
      (w695093 τ M p q)).quasiMeasurePreserving.ae w912463
    filter_upwards [w912463, w592256, hper p q] with z h1 h2 h3
    exact ⟨h1.1, h2.1, by rw [← h2.2, ← h1.2, h3]⟩
  refine ⟨w369169, w333723, w513159, w308868, w912463.mono fun z hz => hz.1, w912463.mono fun z hz => hz.2,
    fun p q => ?_, fun K hK => ?_⟩
  · filter_upwards [hquot p q] with z hz
    exact (div_eq_div_iff hz.2.1 hz.1).1 hz.2.2
  · refine w093994 hτ hM
      (fun p q => (hquot p q).mono fun z hz => by simp only [hz.2.2]) ?_ hK
    calc ∫⁻ z in w997552 τ M, (‖w369169 z / w333723 z‖₊ : ENNReal) ^ 2
        = ∫⁻ z in w997552 τ M, (‖w248793 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
          lintegral_congr_ae (ae_restrict_of_ae (w912463.mono fun z hz => by simp only [hz.2]))
      _ ≤ m.w484065 s := w542314 hM m hτ w441061 hsep
      _ < ⊤ := (hreg s).2

end w439130.w611278
