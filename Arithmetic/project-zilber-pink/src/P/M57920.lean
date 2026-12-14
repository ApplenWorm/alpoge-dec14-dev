import Mathlib
import P.M07053
import P.M03930

set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978

abbrev w220349 (D : w063846) (y : w295602 D.n ℝ) (hy : y ∈ D.X) : w063846 := ⟨D.n, D.L, y, connectedComponentIn_subset _ _ hy⟩

theorem w462761 (D : w063846) (y : w295602 D.n ℝ) (hy : y ∈ D.X) : (w220349 D y hy).X = D.X := by
  show connectedComponentIn (w715738 D.L) y = connectedComponentIn (w715738 D.L) D.y₀
  exact (connectedComponentIn_eq hy).symm

theorem w657091 (D : w063846) (f g : w295602 D.n ℝ → ℂ) (hf : D.w750543 f) (hg : D.w750543 g) :
    D.w750543 (fun x => f x * g x) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  obtain ⟨ψ, hψ, w233456⟩ := hg
  exact ⟨fun z => φ z * ψ z, hφ.mul hψ, fun y hy => by simp only [hfφ y hy, w233456 y hy]⟩

theorem w005877 (D : w063846) (f : w295602 D.n ℝ → ℂ) (hf : D.w750543 f) (k : ℕ) : D.w750543 (fun x => f x ^ k) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  exact ⟨fun z => φ z ^ k, hφ.pow k, fun y hy => by simp only [hfφ y hy]⟩

theorem w105491 {n : ℕ} (A B : w427199 n ℚ) : w093127 (A * B) = w093127 A * w093127 B := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa [w093127] using h

theorem w704152 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (B : Matrix (Fin b) (Fin c) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa using h

theorem w129580 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (x : w295602 b ℚ) :
    w729349 (A *ᵥ x) = A.map (Rat.cast : ℚ → ℝ) *ᵥ w729349 x := by
  ext i
  simp [w729349, Matrix.mulVec, dotProduct]

theorem w349443 (D : w063846) (ω : w427199 D.n ℚ) (hω : ω ∈ w137743 D) (x : w295602 D.n ℝ) :
    w093127 ω * ad D.L ℝ x = ad D.L ℝ x * w093127 ω := by
  have key : ∀ i, w093127 ω * (D.L.c i).map (Int.cast : ℤ → ℝ) = (D.L.c i).map (Int.cast : ℤ → ℝ) * w093127 ω := by
    intro i
    have h := hω (Pi.single i 1)
    have hs : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
      simp [ad, Pi.single_apply]
    rw [hs] at h
    have h2 := congrArg (fun M : w427199 D.n ℚ => M.map (Rat.cast : ℚ → ℝ)) h
    simp only [w704152, Matrix.map_map] at h2
    have hc : ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → ℝ) := by
      funext z; simp
    rw [hc] at h2
    exact h2
  simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, key]

theorem w941294 (D : w063846) (P : w427199 D.n ℝ) (hP : P ∈ Submodule.span ℝ (w093127 '' w137743 D)) (x : w295602 D.n ℝ) :
    P * ad D.L ℝ x = ad D.L ℝ x * P := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact w349443 D ω hω x
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem w008976 (D : w063846) (T : w427199 D.n ℝ) (hT : ∀ ω ∈ w137743 D, w093127 ω * T = T * w093127 ω) (Q : w427199 D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (w093127 '' w137743 D)) : Q * T = T * Q := by
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hT ω hω
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem w575567 (D D' : w063846) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (hg : ∀ ω ∈ w137743 D', ∃ ω' ∈ Submodule.span ℝ (w093127 '' w137743 D), g * w093127 ω = ω' * g) (P : w427199 D'.n ℝ)
    (hP : P ∈ Submodule.span ℝ (w093127 '' w137743 D')) : ∃ Q ∈ Submodule.span ℝ (w093127 '' w137743 D), g * P = Q * g := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hg ω hω
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨w535769, hQa, w986238⟩ := ha
    obtain ⟨w340002, hQb, w779527⟩ := hb
    exact ⟨w535769 + w340002, Submodule.add_mem _ hQa hQb, by rw [Matrix.mul_add, w986238, w779527, Matrix.add_mul]⟩
  | smul r a _ ha =>
    obtain ⟨w535769, hQa, w986238⟩ := ha
    exact ⟨r • w535769, Submodule.smul_mem _ r hQa, by rw [Matrix.mul_smul, w986238, Matrix.smul_mul]⟩

theorem w304312 {m p q : ℕ} (g : Matrix (Fin m) (Fin p) ℝ) (hg : g.rank = m) (A B : Matrix (Fin q) (Fin m) ℝ)
    (h : A * g = B * g) : A = B := by
  have htop : LinearMap.range g.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hg
  have w573381 : ∀ y, A *ᵥ y = B *ᵥ y := by
    intro y
    have hy : y ∈ LinearMap.range g.mulVecLin := by rw [htop]; exact Submodule.mem_top
    obtain ⟨x, rfl⟩ := hy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
  ext i k
  have := congrFun (w573381 (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem w041466 {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : ∃ B, w921278 B α := by
  refine ⟨∏ i, ∏ j, (α i j).den, ∏ i, ∏ j, (α i j).den, ?_, le_refl _, ?_⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
  · intro i j
    exact (Finset.dvd_prod_of_mem (fun j => (α i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (α i j).den) (Finset.mem_univ i))

theorem w612572 (D₀ D D' : w063846) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ)
    (t₀ : w427199 D₀.n ℚ) (t : w427199 D.n ℚ) (t' : w427199 D'.n ℚ) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (ht : t * ι = ι * t₀) (htc : ∀ ω ∈ w137743 D, ω * t = t * ω)
    (ht' : t' * ι' = ι' * t₀) (w918140 : ∀ ω ∈ w137743 D', ω * t' = t' * ω)
    (w668119 : g * ι'.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ))
    (hg : ∀ ω ∈ w137743 D', ∃ ω' ∈ Submodule.span ℝ (w093127 '' w137743 D), g * w093127 ω = ω' * g)
    (w217862 : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : w427199 D'.n ℚ) (x : w295602 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x}) : g * w093127 t' = w093127 t * g := by
  have w236722 : ∀ Q ∈ Submodule.span ℝ (w093127 '' w137743 D), Q * w093127 t = w093127 t * Q := by
    intro Q hQ
    exact w008976 D (w093127 t) (fun ω hω => by rw [← w105491, ← w105491, htc ω hω]) Q hQ
  have hι : w093127 t * ι.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ) * w093127 t₀ := by
    simp only [w093127]; rw [← w704152, ← w704152, ht]
  have hι' : w093127 t' * ι'.map (Rat.cast : ℚ → ℝ) = ι'.map (Rat.cast : ℚ → ℝ) * w093127 t₀ := by
    simp only [w093127]; rw [← w704152, ← w704152, ht']
  have hgen : ∀ v : w295602 D'.n ℚ, g *ᵥ (w093127 t' *ᵥ w729349 v) = w093127 t *ᵥ (g *ᵥ w729349 v) := by
    intro v
    have w573381 : v ∈ Submodule.span ℚ {v | ∃ (ω : w427199 D'.n ℚ) (x : w295602 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x} := w217862 Submodule.mem_top
    induction w573381 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ω, x, hω, rfl⟩ := hy
      obtain ⟨ω', w399353, e⟩ := hg ω hω
      have h1 : w729349 (ω *ᵥ ι' *ᵥ x) = w093127 ω *ᵥ (ι'.map (Rat.cast : ℚ → ℝ) *ᵥ w729349 x) := by
        rw [w129580, w129580] <;> rfl
      have hc : w093127 t' * w093127 ω = w093127 ω * w093127 t' := by rw [← w105491, ← w105491, w918140 ω hω]
      have key : g * (w093127 t' * (w093127 ω * ι'.map (Rat.cast : ℚ → ℝ))) =
          w093127 t * (g * (w093127 ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
        calc g * (w093127 t' * (w093127 ω * ι'.map (Rat.cast : ℚ → ℝ)))
            = g * (w093127 ω * (w093127 t' * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← Matrix.mul_assoc (w093127 t'), hc, Matrix.mul_assoc]
          _ = ω' * (g * ι'.map (Rat.cast : ℚ → ℝ) * w093127 t₀) := by
              rw [hι', ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ω' * (w093127 t * ι.map (Rat.cast : ℚ → ℝ)) := by rw [w668119, ← hι]
          _ = w093127 t * (ω' * ι.map (Rat.cast : ℚ → ℝ)) := by
              rw [← Matrix.mul_assoc, w236722 ω' w399353, Matrix.mul_assoc]
          _ = w093127 t * (g * (w093127 ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← w668119, ← Matrix.mul_assoc ω', ← e, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mulVec_mulVec]
      rw [key]
    | zero =>
      have w173639 : w729349 (0 : w295602 D'.n ℚ) = 0 := by ext i; simp [w729349]
      simp [w173639]
    | add a b _ _ ha hb =>
      have w173639 : w729349 (a + b) = w729349 a + w729349 b := by ext i; simp [w729349]
      simp only [w173639, Matrix.mulVec_add, ha, hb]
    | smul r a _ ha =>
      have w173639 : w729349 (r • a) = (r : ℝ) • w729349 a := by ext i; simp [w729349]
      simp only [w173639, Matrix.mulVec_smul, ha]
  ext a b
  have h := congrFun (hgen (Pi.single b 1)) a
  have hs : w729349 (Pi.single b (1 : ℚ)) = Pi.single b (1 : ℝ) := by
    ext i; by_cases h : i = b <;> simp [w729349, Pi.single_apply, h]
  rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using h


theorem w238564 (D : w063846) (α : w427199 D.n ℚ) (hα : D.v463352 D α) (w557112 : IsUnit α.det) (Q : w427199 D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (w093127 '' w137743 D)) : ∃ Q' ∈ Submodule.span ℝ (w093127 '' w137743 D), Q' * w093127 α = w093127 α * Q := by
  have hinv : α * α⁻¹ = 1 := Matrix.mul_nonsing_inv α w557112
  have hinv' : α⁻¹ * α = 1 := Matrix.nonsing_inv_mul α w557112
  have w131884 : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := hα.2.2.1
  have h1 : ∀ z, α * ad D.L ℚ (α⁻¹ *ᵥ z) = ad D.L ℚ z * α := by
    intro z
    have := w131884 (α⁻¹ *ᵥ z)
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
  have hk : ∀ z, α⁻¹ * ad D.L ℚ z = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by
    intro z
    calc α⁻¹ * ad D.L ℚ z = α⁻¹ * ad D.L ℚ z * (α * α⁻¹) := by rw [hinv, mul_one]
      _ = α⁻¹ * (ad D.L ℚ z * α) * α⁻¹ := by simp only [mul_assoc]
      _ = α⁻¹ * (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * α⁻¹ := by rw [h1]
      _ = (α⁻¹ * α) * ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by simp only [mul_assoc]
      _ = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by rw [hinv', one_mul]
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨w093127 (α * q * α⁻¹), ⟨α * q * α⁻¹, ?_, rfl⟩ |> Submodule.subset_span, ?_⟩
    · intro z
      calc α * q * α⁻¹ * ad D.L ℚ z = α * (q * (α⁻¹ * ad D.L ℚ z)) := by simp only [mul_assoc]
        _ = α * (q * (ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹)) := by rw [hk z]
        _ = α * (ad D.L ℚ (α⁻¹ *ᵥ z) * q * α⁻¹) := by rw [← mul_assoc q, hq]
        _ = (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * (q * α⁻¹) := by simp only [mul_assoc]
        _ = (ad D.L ℚ z * α) * (q * α⁻¹) := by rw [h1]
        _ = ad D.L ℚ z * (α * q * α⁻¹) := by simp only [mul_assoc]
    · rw [← w105491, ← w105491]
      congr 1
      simp only [mul_assoc, hinv', mul_one]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨w535769, hQa, w986238⟩ := ha
    obtain ⟨w340002, hQb, w779527⟩ := hb
    exact ⟨w535769 + w340002, Submodule.add_mem _ hQa hQb, by rw [add_mul, mul_add, w986238, w779527]⟩
  | smul r a _ ha =>
    obtain ⟨w535769, hQa, w986238⟩ := ha
    exact ⟨r • w535769, Submodule.smul_mem _ r hQa, by rw [smul_mul_assoc, mul_smul_comm, w986238]⟩

theorem w614139 (D : w063846) (α : w427199 D.n ℚ) (hu : IsUnit (w093127 α).det) : IsUnit α.det := by
  have h : (w093127 α).det = ((α.det : ℚ) : ℝ) := by
    have h := RingHom.map_det (Rat.castHom ℝ) α
    simpa [w093127, RingHom.mapMatrix_apply] using h.symm
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h, h0, Rat.cast_zero] at hu
  exact not_isUnit_zero hu

theorem w794268 (D : w063846) (Z Z' : ℕ) (y : w295602 D.n ℝ) (h : w739545 D Z y) (w512847 : Z ≤ Z') : w739545 D Z' y := by
  refine ⟨h.1, fun a ha => ?_⟩
  have h1 := h.2 a ha
  have hq : 0 ≤ w729349 (w684624 a) ⬝ᵥ D.w569409 y *ᵥ w729349 (w684624 a) := by
    by_contra hneg
    push_neg at hneg
    have : (Z : ℝ) * (w729349 (w684624 a) ⬝ᵥ D.w569409 y *ᵥ w729349 (w684624 a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
    linarith
  calc (1 : ℝ) ≤ Z * (w729349 (w684624 a) ⬝ᵥ D.w569409 y *ᵥ w729349 (w684624 a)) := h1
    _ ≤ Z' * (w729349 (w684624 a) ⬝ᵥ D.w569409 y *ᵥ w729349 (w684624 a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast w512847) hq

def w031794 (c : ℕ) (D : w063846) (X : ℕ) (t : Fin 2 → w427199 D.n ℚ) (i : Fin 2) : Prop :=
  ∀ B (Z k : ℕ) (f : w295602 D.n ℝ → ℂ), 0 < k → D.w750543 f → ∀ l, w925012 D B (t i) l → ∀ x ∈ w409063 D (w093127 l),
    (∀ y ∈ w409063 D (w093127 l), w225675 D k f y ≤ 1) → w739545 D Z x →
      ∃ y ∈ w409063 D (w093127 l), w739545 D ((X + 2) ^ c) y ∧ w225675 D k f x ≤ (X + Z + 2) ^ (c * k) * w225675 D k f y

theorem w442905 (c c' : ℕ) (hc : c ≤ c') (D : w063846) (X : ℕ) (t : Fin 2 → w427199 D.n ℚ) (i : Fin 2)
    (h : w031794 c D X t i) : w031794 c' D X t i := by
  intro B Z k f hk hf l hl x hx w700477 w125360
  obtain ⟨y, hy, w338858, w660186⟩ := h B Z k f hk hf l hl x hx w700477 w125360
  refine ⟨y, hy, w794268 D _ _ y w338858 (Nat.pow_le_pow_right (by omega) hc), w660186.trans ?_⟩
  have h0 : 0 ≤ w225675 D k f y := by unfold w225675; positivity
  apply mul_le_mul_of_nonneg_right _ h0
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have w512847 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right k hc)

theorem w229448 (hTR : w975152) (w205450 : w738794) (hFI : w584338) (w393929 : w278384)
    (D₀ : w063846) (t₀ : Fin 2 → w427199 D₀.n ℚ) (w209012 : v699051 D₀)
    (D' : w063846) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → w427199 D'.n ℚ) (hS' : v699051 D')
    (hbc' : w748115 D₀ D' ι' X' X') (hex' : w213904 D' ι' t₀ t') (i : Fin 2) (y' : w295602 D'.n ℝ) (hy' : y' ∈ D'.X)
    (hRA : w379299 D' (w093127 (t' i))) (w654578 : t' i * t' i = 1) (w722735 : w039537 (t' i) y' = y')
    (P : w427199 D'.n ℝ) (hPs : P ∈ Submodule.span ℝ (w093127 '' w137743 D')) (hP0 : P ≠ 0) (w717890 : P * P = P)
    (hW : ∀ W : Submodule ℝ (w295602 D'.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ w825663 D'.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D'.pp y', w039537 (t' i) v = v → ad D'.L ℝ v *ᵥ x ∈ W) → W = ⊥) :
    ∃ c, ∀ D ι X t, v699051 D → D'.n = D.n → w748115 D₀ D ι X X → w213904 D ι t₀ t → w031794 c D X t i := by
  have hX₁ : (w220349 D' y' hy').X = D'.X := w462761 D' y' hy'
  have w409983 : w379299 (w220349 D' y' hy') (w093127 (t' i)) := ⟨hRA.1, by rw [hX₁]; exact hRA.2⟩
  have w836629 : w093127 (t' i) * w093127 (t' i) = 1 := by
    rw [← w105491, w654578]
    ext a b
    by_cases h : a = b <;> simp [w093127, Matrix.one_apply, h]
  obtain ⟨c, hc⟩ := w393929 (w220349 D' y' hy') (w093127 (t' i)) P w409983 w836629 w722735 hW hP0 w717890
    (fun x => w941294 D' P hPs x)
  refine ⟨c, fun D ι X t hS hdim hbc hex => ?_⟩
  intro B Z k f hk hf l hl x hx w700477 w125360
  obtain ⟨g, w969557, w668119, w603635⟩ := hFI D₀ D' ι' D ι X' X' X X w209012 hS' hS hbc' hbc hdim
  obtain ⟨w887117, -⟩ := hTR D' D g w969557
  obtain ⟨hgr, hgn, w175393, -⟩ := w969557
  obtain ⟨α, ⟨w743886, w357764, -⟩, w297246⟩ := hl
  have w631289 : w379299 D (w093127 α) := connectedComponentIn_subset {g : w427199 D.n ℝ | w379299 D g} 1 w357764
  have w434688 : IsUnit (w093127 α) := (Matrix.isUnit_iff_isUnit_det _).2 w631289.1.1
  have hconj : g * w093127 (t' i) = w093127 (t i) * g :=
    w612572 D₀ D D' ι ι' (t₀ i) (t i) (t' i) g (hex i).1 (hex i).2 (hex' i).1 (hex' i).2 w668119 w603635
      hbc'.2.2.2.2.2
  have w964404 : w093127 l * w093127 α = w093127 α * w093127 (t i) := by rw [← w105491, ← w105491, w297246]
  have w681908 : (w093127 α * g) * w093127 (t' i) = w093127 l * (w093127 α * g) := by
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, ← w964404, Matrix.mul_assoc]
  have hRI' : w945785 (w220349 D' y' hy') D (w093127 α * g) := by
    refine ⟨?_, hgn, ?_, ?_⟩
    · rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ w631289.1.1]
      exact hgr
    · intro z
      show w093127 α * g * ad D'.L ℝ z = ad D.L ℝ ((w093127 α * g) *ᵥ z) * (w093127 α * g)
      rw [Matrix.mul_assoc, w175393 z, ← Matrix.mul_assoc, w631289.1.2, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · show (w093127 α * g) *ᵥ y' ∈ D.X
      rw [← Matrix.mulVec_mulVec]
      exact w631289.2 _ (w887117.1 hy')
  obtain ⟨hbij, -, -, w903666, j, hjm, w668588, w940972, -⟩ := hTR (w220349 D' y' hy') D (w093127 α * g) hRI'
  have w156420 : ∀ z ∈ (w220349 D' y' hy').X, v376252 (w220349 D' y' hy') z ≠ 0 := by
    intro z hz
    have h := ((w205450 (w220349 D' y' hy') z hz).2.2.1 z hz).2.1
    exact norm_ne_zero_iff.2 h
  set f₁ : w295602 D'.n ℝ → ℂ := fun z => f ((w093127 α * g) *ᵥ z) * (j z)⁻¹ ^ k with hf₁
  have w254702 : ∀ z ∈ (w220349 D' y' hy').X, w225675 (w220349 D' y' hy') k f₁ z = w225675 D k f ((w093127 α * g) *ᵥ z) := by
    intro z hz
    have w261566 := (w940972 z hz).1
    have hj0 : j z ≠ 0 := by
      intro h0
      apply w156420 z hz
      rw [← w261566, h0]
      simp
    have ha : 0 < ‖j z‖ := norm_pos_iff.2 hj0
    have hG : 0 ≤ v376252 D ((w093127 α * g) *ᵥ z) := norm_nonneg _
    simp only [w225675, hf₁]
    rw [← w261566, show (‖j z‖ ^ 2 * v376252 D ((w093127 α * g) *ᵥ z)) ^ k = (‖j z‖ ^ k) ^ 2 * v376252 D ((w093127 α * g) *ᵥ z) ^ k by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), norm_mul, norm_pow, norm_inv, inv_pow]
    field_simp
  have w743072 : (w220349 D' y' hy').w750543 f₁ :=
    w657091 _ _ _ ((w903666 f).1 hf) (w005877 _ _ w668588.1 k)
  have w428092 : ∀ z ∈ w409063 (w220349 D' y' hy') (w093127 (t' i)), (w093127 α * g) *ᵥ z ∈ w409063 D (w093127 l) := by
    intro z hz
    refine ⟨hbij.1 hz.1, ?_⟩
    rw [Matrix.mulVec_mulVec, ← w681908, ← Matrix.mulVec_mulVec, hz.2]
  have w966116 : ∀ z ∈ w409063 (w220349 D' y' hy') (w093127 (t' i)), w225675 (w220349 D' y' hy') k f₁ z ≤ 1 := by
    intro z hz
    rw [w254702 z hz.1]
    exact w700477 _ (w428092 z hz)
  have w362383 : ∀ ω : w427199 D.n ℝ, ω * (w093127 α * g) = (w093127 α * g) * P → ω ∈ Submodule.span ℝ (w093127 '' w137743 D) := by
    intro ω hω
    obtain ⟨Q, hQ, w220496⟩ := w575567 D D' g w603635 P hPs
    obtain ⟨Q', hQ', w243618⟩ := w238564 D α w743886 (w614139 D α w631289.1.1) Q hQ
    have e1 : (ω * w093127 α) * g = (Q' * w093127 α) * g := by
      calc (ω * w093127 α) * g = ω * (w093127 α * g) := Matrix.mul_assoc _ _ _
        _ = w093127 α * g * P := hω
        _ = w093127 α * (g * P) := Matrix.mul_assoc _ _ _
        _ = w093127 α * (Q * g) := by rw [w220496]
        _ = (w093127 α * Q) * g := (Matrix.mul_assoc _ _ _).symm
        _ = (Q' * w093127 α) * g := by rw [w243618]
    have e2 := w304312 g (hgr.trans hgn) _ _ e1
    have w999269 : (w093127 α).rank = D.n := by
      rw [Matrix.rank_of_isUnit _ w434688, Fintype.card_fin]
    have w694113 := w304312 (w093127 α) w999269 _ _ e2
    rw [w694113]
    exact hQ'
  obtain ⟨x₁, hx₁, hgx⟩ := hbij.2.2 hx.1
  have hgx' : (w093127 α * g) *ᵥ x₁ = x := hgx
  have w439487 : x₁ ∈ w409063 (w220349 D' y' hy') (w093127 (t' i)) := by
    refine ⟨hx₁, ?_⟩
    apply hbij.2.1 (w409983.2 x₁ hx₁) hx₁
    show (w093127 α * g) *ᵥ (w093127 (t' i) *ᵥ x₁) = (w093127 α * g) *ᵥ x₁
    rw [Matrix.mulVec_mulVec, w681908, ← Matrix.mulVec_mulVec, hgx', hx.2]
  obtain ⟨y₁, hy₁, w338858, w660186⟩ := hc D (w093127 α * g) X Z k f₁ hS hRI' w362383 hbc.2.2.2.2.1 hk w743072 w966116 x₁ w439487
    ((congrArg (w739545 D Z) hgx').mpr w125360)
  refine ⟨(w093127 α * g) *ᵥ y₁, w428092 y₁ hy₁, w338858, ?_⟩
  have e1 := w254702 x₁ hx₁
  have e2 := w254702 y₁ hy₁.1
  rw [hgx'] at e1
  rw [← e1]
  exact le_of_le_of_eq w660186 (congrArg _ e2)

theorem w703980 (hTR : w975152) (w205450 : w738794) (hFI : w584338) (w393929 : w278384) (hBC : w040726) (hHK : w342847) : w937025 := by
  intro D₀ y₀ t₀ w469651 n
  obtain ⟨w010438, τB, -, hB⟩ := hBC D₀ y₀ t₀ w469651 n
  obtain ⟨cH, hH⟩ := hHK n
  have w209012 : v699051 D₀ := w469651.w996675.1
  have hy₀ : y₀ ∈ D₀.X := w469651.w996675.2.2.2
  have w264725 : ∀ (m : ℕ) (i : Fin 2), ∃ c, ∀ D ι X t, v699051 D → D.n ≤ n → D.n = m → w748115 D₀ D ι X X →
      w213904 D ι t₀ t → w031794 c D X t i := by
    intro m i
    by_cases hm : ∃ (D' : w063846) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → w427199 D'.n ℚ),
        v699051 D' ∧ D'.n ≤ n ∧ D'.n = m ∧ w748115 D₀ D' ι' X' X' ∧ w213904 D' ι' t₀ t'
    · obtain ⟨D', ι', X', t', hS', hn', hm', hbc', hex'⟩ := hm
      obtain ⟨-, -, -, hBi⟩ := hB D' ι' X' t' hS' hn' hbc' hex'
      obtain ⟨w668883, w654578, w722735, ⟨P, hPs, hP0, w717890, hW⟩, -⟩ := hBi i
      have hy' : w039537 ι' y₀ ∈ D'.X := hbc'.2.2.2.1 y₀ hy₀
      obtain ⟨B₀, hB₀⟩ := w041466 (t' i)
      have hRA : w379299 D' (w093127 (t' i)) :=
        (hH D' X' hn' hS' hbc'.2.2.2.2.1 B₀ (t' i) (w039537 ι' y₀) 0 w668883 hB₀).1
      obtain ⟨c, hc⟩ := w229448 hTR w205450 hFI w393929 D₀ t₀ w209012 D' ι' X' t' hS' hbc' hex' i (w039537 ι' y₀) hy' hRA w654578 w722735
        P hPs hP0 w717890 hW
      exact ⟨c, fun D ι X t hS _ hD hbc hex => hc D ι X t hS (hm'.trans hD.symm) hbc hex⟩
    · exact ⟨0, fun D ι X t hS hn hD hbc hex => absurd ⟨D, ι, X, t, hS, hn, hD, hbc, hex⟩ hm⟩
  choose cf hcf using w264725
  refine ⟨∑ m ∈ Finset.range (n + 1), ∑ j, cf m j, (), trivial, fun D ι X t hS hn hbc hex => ?_⟩
  intro B Z k f hk hf i l hl x hx w700477 w125360
  have hle : cf D.n i ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j := by
    calc cf D.n i ≤ ∑ j, cf D.n j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j :=
        Finset.single_le_sum (f := fun m => ∑ j, cf m j) (fun m _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  exact w442905 _ _ hle D X t i (hcf D.n i D ι X t hS hn rfl hbc hex) B Z k f hk hf l hl x hx w700477 w125360

end w581521.w569026
