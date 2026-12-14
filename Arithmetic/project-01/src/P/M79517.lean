import P.M91906
import P.M51295

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w337283

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k K) in
abbrev w849910 : Type := Derivation k K K × K

def w063778 (w : w849910 k K) (y : K) : K := w.1 y + w.2 * y

def w852357 (Y : v827334 k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.w667821 b)) :
    Subring K where
  carrier := Y.w461946 b q
  mul_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  one_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := add_mem (mul_mem s₂.2 h₁) (mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  zero_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  neg_mem' := by
    rintro w ⟨s, hs, h⟩
    exact ⟨s, hs, by simpa using neg_mem h⟩

def w926546 {s : ℕ} (Y₀ : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (l : Fin s) : K :=
  aeval Y₀.x (g l) / Y₀.x b₀ ^ d

def w685838 {s : ℕ} (Y₀ Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) : Submodule (Y.w667821 b) K :=
  Submodule.span (Y.w667821 b) (Set.range (w926546 Y₀ g d b₀))

def w714957 (Y : v827334 k K) (b : Fin (Y.M + 1)) (J : Submodule (Y.w667821 b) K) :
    Submodule (Y.w667821 b) (w849910 k K) where
  carrier := {w | (∀ a ∈ Y.w667821 b, w.1 a ∈ Y.w667821 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
    w.2 + w.1 (Y.x b) / Y.x b ∈ Y.w667821 b}
  add_mem' := by
    rintro w₁ w₂ ⟨h₁, j₁, e₁⟩ ⟨h₂, j₂, e₂⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · simpa using add_mem (h₁ a ha) (h₂ a ha)
    · simpa using J.add_mem (j₁ h hh) (j₂ h hh)
    · have := add_mem e₁ e₂
      convert this using 1
      simp only [Prod.snd_add, Prod.fst_add, Derivation.add_apply]
      ring
  zero_mem' := ⟨fun a _ => by simp, fun h _ => by simp, by simp⟩
  smul_mem' := by
    rintro r w ⟨h₁, j₁, e₁⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · change (r : K) * w.1 a ∈ Y.w667821 b
      exact mul_mem r.2 (h₁ a ha)
    · exact J.smul_mem r (j₁ h hh)
    · have := mul_mem r.2 e₁
      convert this using 1
      change (r : K) * w.2 + (r : K) * w.1 (Y.x b) / Y.x b = _
      ring

def w865887 (Y : v827334 k K) (b : Fin (Y.M + 1)) (N : Submodule (Y.w667821 b) (w849910 k K)) :
    Submodule (Y.w667821 b) (Module.Dual K (w849910 k K)) where
  carrier := {ω | ∀ w ∈ N, ω w ∈ Y.w667821 b}
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂ w hw
    simpa using add_mem (h₁ w hw) (h₂ w hw)
  zero_mem' := fun w _ => by simp
  smul_mem' := by
    intro r ω h w hw
    change (r : K) * ω w ∈ Y.w667821 b
    exact mul_mem r.2 (h w hw)

def w182612 {n s : ℕ} (Y₀ Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.w667821 b)) (z : Fin n → K)
    (a : Fin n → ℕ) (l : Fin s) : Prop :=
  (∀ i, z i ∈ Y.w461946 b q ∧ z i ≠ 0 ∧
      ∀ w ∈ Y.w461946 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.w461946 b q →
        w / z i ∈ Y.w461946 b q) ∧
    (∀ w ∈ Y.w461946 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.w461946 b q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
    aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.w461946 b q ∧
      ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.w461946 b q

theorem w096905.local {n s d : ℕ} {Y₀ Y : v827334 k K}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} (h : w096905 Y₀ Y g d n) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.w667821 b) ∧
      ∃ b₀, Y₀.w667821 b₀ ≤ Y.w667821 b ∧ ∀ q : PrimeSpectrum (Y.w667821 b), q.asIdeal.IsMaximal →
        ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), w182612 Y₀ Y g d b₀ b q z a l :=
  h b

theorem w175805 (Y : v827334 k K) (b : Fin (Y.M + 1))
    (q : PrimeSpectrum (Y.w667821 b)) {w : K} (hw : w ∈ Y.w667821 b) : w ∈ Y.w461946 b q :=
  ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simpa using hw⟩

theorem w834210 (Y : v827334 k K) (b i : Fin (Y.M + 1)) : Y.x i / Y.x b ∈ Y.w667821 b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem w405404 (Y : v827334 k K) (b : Fin (Y.M + 1))
    {F : MvPolynomial (Fin (Y.M + 1)) k} {e : ℕ} (hF : F.IsHomogeneous e) :
    aeval Y.x F / Y.x b ^ e ∈ Y.w667821 b := by
  have h := w554757.w465852 hF (Y.x b)⁻¹ Y.x
  have hx : (Y.x b)⁻¹ • Y.x = fun i => Y.x i / Y.x b := by
    funext i
    simp [div_eq_inv_mul]
  rw [hx, inv_pow, ← div_eq_inv_mul] at h
  rw [← h, v827334.w667821, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨F, rfl⟩

theorem w929657 {s : ℕ} {Y₀ Y : v827334 k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {d : ℕ}
    (hg : ∀ l, (g l).IsHomogeneous d) {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    (hb : Y₀.w667821 b₀ ≤ Y.w667821 b) (l : Fin s) : w926546 Y₀ g d b₀ l ∈ Y.w667821 b :=
  hb (w405404 Y₀ b₀ (hg l))

end w439130.w772194.v795747.w337283
