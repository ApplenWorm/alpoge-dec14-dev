import P.M85176
import P.M77392
import P.M33808
import P.M95536

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w561525.w027281
open w581521 w399838.K Matrix MvPolynomial w581521.w632733.K w581521.w569026.w725121
open w926680 (w380327)

theorem w615984 {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (x : κ → ℂ) : eval (t • x) P = t ^ j * eval x P :=
  W.w941637.w915046 (RingHom.id ℂ) h t x
theorem v500975 : w447711 := fun Y κ _ S s d R b n l h => by
  classical
  choose t t0 ta using fun y : S => (h y y.2).2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = t y • s y := ⟨_, fun _ => rfl⟩
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w407511 b) d 0 := ⟨l⟩
  have : ∀ y, w779472 ℂ (w407511 b) (x y) 0 := fun y => ⟨fun i => hx y ▸ ta y i.1⟩
  have k : w671894 (A 1 R) fun p : κ → ℂ => ∀ j : ℕ, j ≤ d → ∀ c : w463224 κ d → ℂ, (∀ m, c m ≠ 0 → Finsupp.weight 1 (w097175 m) = j) →
      (∀ y, eval (x y) (w855738 c) = 0) → eval p (w855738 c) = 0 := w078961 b
  intro _ p _ p' e H j hj P hP v
  have q := w063568 (hP.totalDegree_le.trans hj)
  refine q ▸ k () p () p' e (fun j hj c u v => ?_) j hj _ (fun m a => hP a) fun y => ?_
  · have hc : (w855738 c).IsHomogeneous j := fun μ a => by
      obtain ⟨m, rfl⟩ : μ ∈ Set.range (w097175 : w463224 κ d → _) := by_contra fun z => a (w137568 c z)
      exact u m (w873893 c m ▸ a)
    refine H j hj _ hc fun y hy => ?_
    have := v ⟨y, hy⟩
    rw [hx, w615984 hc] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (t0 _))
  · rw [q, hx, w615984 hP, v y y.2, mul_zero]

variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {k j : ℕ} {κ : Type} {s : w295602 D.n ℝ → κ → ℂ}
theorem w247115 (h : ∀ i, w380327 D Γ 1 k (s · i)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous j) : w380327 D Γ 1 (k * j) fun y => eval (s y) P := by
  refine w484330.2 ⟨?_, fun γ hγ y hy => ?_⟩
  · clear hP
    induction P using MvPolynomial.induction_on with
    | C r => simpa using (show (fun _ => r) ∈ D.w414667 from (w964983.P.w902096 D).algebraMap_mem _)
    | add p q hp hq => simp only [map_add]; exact (w964983.P.w902096 D).add_mem hp hq
    | mul_X p o hp => simp only [map_mul, eval_X]; exact (w964983.P.w902096 D).mul_mem hp (w484330.1 (h o)).1
  · rw [show s (v089970 γ y) = D.w825404 (w964983.v930430 D γ) y ^ k • s y from funext fun i => (w484330.1 (h i)).2 γ hγ y hy, w615984 hP, pow_mul]
theorem w979629 (w059037 : w632733.w363655) {f g : w295602 D.n ℝ → ℂ} (h : D.w750543 f) (h' : D.w750543 g) (e : ∀ y ∈ D.X, f y * g y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨β, hβ⟩ := (w059037 D).1
  obtain ⟨cd, c⟩ := w632733.K.ex w059037 hβ
  exact c.w979629 h h' e
theorem w573290 : w849206 := fun w059037 w425870 D Γ k κ _ s Δ d R S w986635 b n l hd fs w845117 ind ap w345994 => by
  have H := w425870 (W.v426578 D) (Δ * (k + 1) ^ W.v426578 D) _ κ D.X s
    (fun j j' P P' a a' e => w979629 w059037 (w247115 fs a).1.1 (w247115 fs a').1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    (fun j m P a i => (w845117 (k * j) m (fun y i => eval (s y) (P i)) (fun i => w247115 fs (a i)) i).trans (by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))) ind
  intro _ p _ p' e z
  exact H p' fun j hj P hP v => v500975 _ κ S s d R b n l ap () p () p' e
    (fun j hj P hP v => z j P hP (w345994 j hj _ (w247115 fs hP) v)) j (hj.trans hd) P hP fun y hy => v y (w986635 hy)

end w399838.w561525.w027281
