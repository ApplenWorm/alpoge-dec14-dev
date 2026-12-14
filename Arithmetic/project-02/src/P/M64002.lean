import P.M39331
import P.M24576

noncomputable section

namespace w439130.v917244.w306963

open MvPolynomial w439130.V.w618655

abbrev v209447 (ι κ μ ν : Type) : Type := (ι × ι) ⊕ ((κ × μ) × ι) ⊕ ν

structure v999155 (ι κ μ ν F : Type) [Field F] where
  p : κ → μ → MvPolynomial ι ℤ
  e : κ → ℕ
  f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ
  n : ν → ℕ
  y : ι → F
  b₀ : ι
  hb₀ : y b₀ ≠ 0

namespace v999155

variable {ι κ μ ν F : Type} [Field F] (D : v999155 ι κ μ ν F)

def v952775 : v209447 ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.1) (Sum.elim (fun c => D.p c.1.1 c.1.2) fun i => (D.f i).1)

def den : v209447 ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.2) (Sum.elim (fun c => X c.2 ^ D.e c.1.1) fun i => (D.f i).2)

def v957260 : v209447 ι κ μ ν → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun c => D.e c.1.1) D.n)

def T : Type := {c : v209447 ι κ μ ν // aeval D.y (D.v952775 c) ≠ 0 ∧ aeval D.y (D.den c) ≠ 0}

open Classical in
instance [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] : Fintype D.T := Subtype.fintype _

def x (l : D.T) : F := aeval D.y (D.v952775 l.1) / aeval D.y (D.den l.1)

theorem v750773 (l : D.T) : D.x l ≠ 0 := div_ne_zero l.2.1 l.2.2

theorem w344097 (l : D.T) : D.x l * aeval D.y (D.den l.1) = aeval D.y (D.v952775 l.1) :=
  div_mul_cancel₀ _ l.2.2

def t : ι → F := (D.y D.b₀)⁻¹ • D.y

theorem w830381 : D.y D.b₀ • D.t = D.y := smul_inv_smul₀ D.hb₀ D.y

theorem w726164 (a : ι) : D.t a = D.y a / D.y D.b₀ := by
  simp [t, div_eq_inv_mul]

def v455516 (a : ι) (h : D.y a ≠ 0) : D.T := ⟨.inl (a, D.b₀), by simp [v952775, den, h, D.hb₀]⟩

theorem w877946 (a : ι) (h : D.y a ≠ 0) : D.x (D.v455516 a h) = D.t a := by
  simp [x, v455516, v952775, den, w726164]

open Classical in
def φ (a : ι) : MvPolynomial D.T ℤ := if h : D.y a ≠ 0 then X (D.v455516 a h) else 0

theorem w537598 (a : ι) : D.φ a = 0 ∨ ∃ l, D.φ a = X l := by
  unfold φ
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem w662557 (a : ι) : aeval D.x (D.φ a) = D.t a := by
  unfold φ
  split_ifs with h
  · rw [aeval_X, w877946]
  · rw [map_zero, w726164, not_not.mp h, zero_div]

def v204373 [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) (a : ι) : F := v680926 D.x V (D.φ a)

def v [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) : ι → F := D.y D.b₀ • D.v204373 V

def rel (l : D.T) : MvPolynomial D.T ℤ := X l * bind₁ D.φ (D.den l.1) - bind₁ D.φ (D.v952775 l.1)

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem w610308 (V : D.T → F) (a : ι) (h : D.y a ≠ 0) : D.v204373 V a = V (D.v455516 a h) := by
  unfold v204373 φ
  rw [dif_pos h, w760681]

theorem w548850 (V : D.T → F) (a : ι) (h : D.y a = 0) : D.v204373 V a = 0 := by
  unfold v204373 φ
  rw [dif_neg (not_not.mpr h), ← C_0, w085363]

theorem w394987 (P : MvPolynomial ι ℤ) : aeval D.x (bind₁ D.φ P) = aeval D.t P := by
  rw [aeval_bind₁, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.w662557]

theorem w574394 (V : D.T → F) (P : MvPolynomial ι ℤ) : v680926 D.x V (bind₁ D.φ P) = v680926 D.t (D.v204373 V) P := by
  rw [w998001, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.w662557]
  rfl

theorem w556276 {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    aeval D.y P = D.y D.b₀ ^ m * aeval D.t P := by
  have h := w399216 hP (D.y D.b₀) D.t
  rw [D.w830381] at h
  exact h

theorem w108273 (V : D.T → F) {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    v680926 D.y (D.v V) P = D.y D.b₀ ^ m * v680926 D.t (D.v204373 V) P := by
  have h := w423664 hP (D.y D.b₀) D.t (D.v204373 V)
  rw [D.w830381] at h
  exact h

theorem v829917 (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i)) (c : v209447 ι κ μ ν) :
    (D.v952775 c).IsHomogeneous (D.v957260 c) ∧ (D.den c).IsHomogeneous (D.v957260 c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨isHomogeneous_X ℤ a, isHomogeneous_X ℤ b⟩
  · have h := (isHomogeneous_X ℤ b).pow (D.e j)
    rw [one_mul] at h
    exact ⟨hp j k, h⟩
  · exact hf i

theorem w121678 {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ v992012 g (D.p j k))
    (hf : ∀ i, v992012 g (D.f i).1 ∧ v992012 g (D.f i).2) (c : v209447 ι κ μ ν) (hc : D.v952775 c ≠ 0) :
    v992012 g (D.v952775 c) ∧ v992012 g (D.den c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨w721313 a hg, w721313 b hg⟩
  · refine ⟨(hp j k).2, w766518 b ?_⟩
    have h := (hp j k).1.totalDegree hc
    rw [← h]
    exact (hp j k).2.1
  · exact hf i

theorem v930614 (l : D.T) : D.v952775 l.1 ≠ 0 := fun h => l.2.1 (by rw [h, map_zero])

theorem w906769 {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ v992012 g (D.p j k))
    (hf : ∀ i, v992012 g (D.f i).1 ∧ v992012 g (D.f i).2) (l : D.T) : v992012 (g + 1) (D.rel l) :=
  have h := D.w121678 hg hp hf l.1 (D.v930614 l)
  w923718 (w543855 h.1 D.φ D.w537598) (w543855 h.2 D.φ D.w537598) l

theorem w222027 (hom : ∀ c, (D.v952775 c).IsHomogeneous (D.v957260 c) ∧ (D.den c).IsHomogeneous (D.v957260 c)) (l : D.T) :
    aeval D.x (D.rel l) = 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  unfold rel
  rw [map_sub, map_mul, aeval_X, D.w394987, D.w394987]
  have h : D.y D.b₀ ^ D.v957260 l.1 * (D.x l * aeval D.t (D.den l.1) - aeval D.t (D.v952775 l.1)) = 0 := by
    have hx := D.w344097 l
    rw [D.w556276 hD, D.w556276 hN] at hx
    linear_combination hx
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ D.hb₀)

theorem v466447 (hom : ∀ c, (D.v952775 c).IsHomogeneous (D.v957260 c) ∧ (D.den c).IsHomogeneous (D.v957260 c)) {g : ℕ}
    (V : D.T → F) (hV : w718181 g D.x V) (hrel : ∀ l, v992012 g (D.rel l)) (l : D.T) :
    V l = (v680926 D.y (D.v V) (D.v952775 l.1) * aeval D.y (D.den l.1) -
      aeval D.y (D.v952775 l.1) * v680926 D.y (D.v V) (D.den l.1)) / aeval D.y (D.den l.1) ^ 2 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have h0 := hV _ (hrel l) (D.w222027 hom l)
  unfold rel at h0
  rw [w991753, w280072, w760681, aeval_X, D.w394987, D.w574394, D.w574394] at h0
  have h1 : V l * aeval D.y (D.den l.1) + D.x l * v680926 D.y (D.v V) (D.den l.1) -
      v680926 D.y (D.v V) (D.v952775 l.1) = 0 := by
    rw [D.w556276 hD, D.w108273 V hD, D.w108273 V hN]
    linear_combination D.y D.b₀ ^ D.v957260 l.1 * h0
  rw [eq_div_iff (pow_ne_zero 2 l.2.2)]
  linear_combination aeval D.y (D.den l.1) * h1 - v680926 D.y (D.v V) (D.den l.1) * D.w344097 l

theorem w175880 {g : ℕ} (V : D.T → F) (hV : w718181 g D.x V) {r : MvPolynomial ι ℤ} {m : ℕ}
    (hr : r.IsHomogeneous m) (hb : v992012 g r) (h0 : aeval D.y r = 0) : v680926 D.y (D.v V) r = 0 := by
  have h1 : aeval D.x (bind₁ D.φ r) = 0 := by
    rw [D.w394987]
    have h := D.w556276 hr
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ D.hb₀)
  have h2 := hV _ (w543855 hb D.φ D.w537598) h1
  rw [D.w574394] at h2
  rw [D.w108273 V hr, h2, mul_zero]

end Fin

end v999155

end w439130.v917244.w306963
