import P.M01579
import P.M92900

set_option autoImplicit false
noncomputable section
namespace w299695.C
open w810138 w810138.w468798 w810138.v028199 w810138.v028199.w123946 Matrix MvPolynomial Filter Topology
variable {g : ℕ}

def v593690 (n : ℕ) (A : w541248 g → Matrix (w932084 g) (w932084 g) ℂ) : Prop :=
  ∀ i j, ∃ P : MvPolynomial (w612121 g) ℂ, P.totalDegree ≤ n ∧ ∀ z, A z i j = eval z P

theorem v593690.w220534 (n : ℕ) (A : Matrix (w932084 g) (w932084 g) ℂ) : v593690 n fun _ : w541248 g => A := fun i j => ⟨C (A i j), by simp, by simp⟩

theorem v593690.v121055 {n : ℕ} {A B : w541248 g → Matrix (w932084 g) (w932084 g) ℂ} (h : v593690 n A) (h' : v593690 n B) : v593690 n fun z => A z - B z :=
  fun i j => by
    obtain ⟨P, a, b⟩ := h i j
    obtain ⟨Q, c, d⟩ := h' i j
    exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le a c), fun z => by simp [b, d]⟩

theorem v593690.mul {n m : ℕ} {A B : w541248 g → Matrix (w932084 g) (w932084 g) ℂ} (h : v593690 n A) (h' : v593690 m B) :
    v593690 (n + m) fun z => A z * B z := fun i j => by
  choose P a b using h i
  choose Q c d using fun k => h' k j
  exact ⟨∑ k, P k * Q k, totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (add_le_add (a k) (c k)),
    fun z => by simp [Matrix.mul_apply, b, d]⟩

theorem w436906 : v593690 1 fun z : w541248 g => w018871 (sym z) := by
  rintro (i | i) (j | j)
  exacts [⟨C ((1 : w300491 g) i j), by simp, by simp [w018871]⟩, ⟨-X (v498322 i j), by simp, by simp [w018871, w740389]⟩,
    ⟨0, by simp, by simp [w018871]⟩, ⟨0, by simp, by simp [w018871]⟩]

theorem v593690.v395425 {A Y B : w541248 g → Matrix (w932084 g) (w932084 g) ℂ} (h1 : v593690 1 A) (h2 : v593690 2 Y) (h3 : v593690 1 B) (k : w932084 g × w932084 g) :
    ∃ c : w202744 g → MvPolynomial (w612121 g) ℂ, (∀ e, (c e).totalDegree ≤ 4) ∧
      ∀ d z, (A z * w326220 d (Y z) * B z) k.1 k.2 = ∑ e, d e * eval z (c e) := by
  choose P a b using h1
  choose Q c d using h2
  choose R e f using h3
  refine ⟨fun u => P k.1 u.1.1 * Q u.2.1 u.2.2 * R u.1.2 k.2, fun u => (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add (a _ _) (c _ _))) (e _ _)), fun w z => ?_⟩
  have : ∀ i j, w326220 w (Y z) i j = ∑ q : w932084 g × w932084 g, w ((i, j), q) * Y z q.1 q.2 := fun _ _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, this, Finset.mul_sum, Finset.sum_mul, map_mul, ← b, ← d, ← f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem v959090 : ∃ c : w202744 g ⊕ w202744 g ⊕ w202744 g → w202744 g → MvPolynomial (w612121 g) ℂ, (∀ l e, (c l e).totalDegree ≤ 4) ∧
    ∀ d z, (∀ l, ∑ e, d e * eval z (c l e) = 0) ↔ w646443 (w326220 d) (w018871 (sym z)) := by
  have a1 := w436906 (g := g)
  have a2 := (v593690.w220534 1 1).v121055 a1
  choose w669257 d0 h0 using fun k : w202744 g => a1.v395425 ((v593690.w220534 2 (single k.1.1 k.1.2 1)).v121055
    ((a1.mul (v593690.w220534 0 (single k.1.1 k.1.2 1))).mul a2)) a2 k.2
  choose w588463 d1 h1 using fun k : w202744 g => a1.v395425 ((a2.mul (v593690.w220534 0 (single k.1.1 k.1.2 1))).mul a1) (v593690.w220534 1 1) k.2
  choose w678882 d2 h2 using fun k : w202744 g => (v593690.w220534 1 1).v395425 ((a2.mul (v593690.w220534 0 (single k.1.1 k.1.2 1))).mul a1) a2 k.2
  refine ⟨Sum.elim w669257 (Sum.elim w588463 w678882), by rintro (l | l | l); exacts [d0 l, d1 l, d2 l], fun d z => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← h0, ← h1, ← h2, Matrix.mul_one, Matrix.one_mul]
  rw [w992252 _ _ (w052353 _ _)]
  generalize w018871 (sym z) = U
  refine ⟨fun h => v309051 _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q =>
    ⟨Matrix.ext fun i j => h.1 (q, i, j), Matrix.ext fun i j => h.2.1 (q, i, j), Matrix.ext fun i j => h.2.2 (q, i, j)⟩,
    fun h => ⟨fun k => congrFun₂ (h _).1 _ _, fun k => congrFun₂ (h _).2.1 _ _, fun k => congrFun₂ (h _).2.2 _ _⟩⟩
  · rw [show Y + Y' - U * (Y + Y') * (1 - U) = (Y - U * Y * (1 - U)) + (Y' - U * Y' * (1 - U)) by noncomm_ring]
    simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
  · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero, and_self]

end w299695.C
