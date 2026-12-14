import P.M47108
import P.M80026
import P.M88826

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M : w870640} {A B C : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g : ℕ} {π : w811617 (Fin g) →+ v790910.w207321 A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev w634662 (n : Type) : Type := Σ _ : Fin 8, n

def w015127 (L : AddSubgroup (w811617 n)) (a : w811617 n) : Prop := ∀ b ∈ L, ∃ z : ℤ, w419095 a b = z

structure w430761 (L : AddSubgroup (w811617 n)) (T : w811617 (w634662 n) ≃ₗ[ℚ] w811617 (w634662 n)) (l : ℕ) : Prop where
  sp : ∀ a b, w419095 (T a) (T b) = w419095 a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, w314679 i (T a) ∈ L) → a ∈ w829584 _
  up : ∀ a ∈ w829584 _, ∀ i, l • w314679 i (T a) ∈ L
  keep : ∀ y : w811617 n →ₗ[ℚ] w811617 n, (∀ a ∈ L, y a ∈ L) → (∀ a, w015127 L a → w015127 L (y a)) →
    ∀ a ∈ w829584 _, T.symm (w259928 (fun _ : Fin 8 => y) (T a)) ∈ w829584 _

def w345075 : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def w501971 (L : AddSubgroup (w811617 n)) : AddSubgroup (w811617 n) where
  carrier := {a | ∀ b ∈ L, w435612 n a b ∈ w345075}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def w494798 (A : Matrix (Fin 4) (Fin 4) ℤ) : (Fin 4 → w811617 n) →ₗ[ℚ] Fin 4 → w811617 n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def w949087 : (Fin 4 → w811617 n) →ₗ[ℚ] (Fin 4 → w811617 n) →ₗ[ℚ] ℚ :=
  ∑ i, (w435612 n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
set_option linter.unusedSectionVars false
variable {G G' : AddSubgroup (w811617 n)} {u v : Fin 4 → w811617 n}

theorem w996530 (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → w811617 n) (i) :
    w494798 A u i = ∑ j, A i j • u j := by
  simp [w494798]

theorem w464977 (u v : Fin 4 → w811617 n) : w949087 u v = ∑ i, w435612 n (u i) (v i) := by
  simp [w949087]

theorem w506827 (u v : Fin 4 → w811617 n) : w949087 u v = -w949087 v u := by
  rw [w464977, w464977, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => w990808 _ _

theorem w331570 (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → w811617 n) :
    w949087 u (w494798 A v) = w949087 (w494798 Aᵀ u) v := by
  simp only [w464977, w996530, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem w479451 {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (h : A * A' = s • 1)
    (u : Fin 4 → w811617 n) : w494798 A (w494798 A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [w996530, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem w790733 (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) : w494798 A u i ∈ G :=
  w996530 A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem w699296 (h : ∀ i, u i ∈ w501971 G) (h' : ∀ i, v i ∈ G) : w949087 u v ∈ w345075 :=
  w464977 u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem w233884 (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ w501971 G) : w949087 u v ∈ w345075 :=
  w506827 u v ▸ neg_mem (w699296 h' h)

theorem w120925 (h : ∀ v : Fin 4 → w811617 n, (∀ i, v i ∈ G) → w949087 u v ∈ w345075) (i) : u i ∈ w501971 G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [w464977, Finset.sum_eq_single i (fun j _ c => by rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem w336209 {m : ℕ} (k : ∀ a ∈ w829584 n, m • a ∈ G) {a : w811617 n} (h : a ∈ w501971 G) : m • a ∈ w829584 n :=
  w255456 fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [w475927, map_nsmul]
    exact this

theorem w693449 (h : G ≤ w829584 n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ w829584 n, m • a ∈ G) {x : w811617 n}
    (q : x ∈ w501971 (w501971 G)) : x ∈ G := by
  have c : ∀ y : w811617 n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := w289458 m0 (Q := G.comap (nsmulAddMonoidHom m)) k (x := (m : ℚ)⁻¹ • x)
    (by rw [c]; exact w255456 fun b p => q b fun a r => w165144 p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [w475927, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [w475927, map_smul]
      exact this
  exact c x ▸ this

theorem w710608 (h : G ≤ w829584 n) {m : ℕ} (m0 : m ≠ 0) (k : ∀ a ∈ w829584 n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → w811617 n) :
    ((∀ i, u i ∈ w501971 G) ∧ ∀ i, (v - w494798 A u) i ∈ G) ↔ ∀ u' v' : Fin 4 → w811617 n,
      (∀ i, u' i ∈ w501971 G) → (∀ i, (v' - w494798 A u') i ∈ G) → w949087 u u' + w949087 v v' ∈ w345075 := by
  have le : G ≤ w501971 G := fun a p b q => w165144 (h p) (h q)
  have iso : ∀ u v : Fin 4 → w811617 n, (∀ i, u i ∈ w501971 G) → (∀ i, (v - w494798 A u) i ∈ G) →
      ∀ u' v' : Fin 4 → w811617 n, (∀ i, u' i ∈ w501971 G) → (∀ i, (v' - w494798 A u') i ∈ G) →
        w949087 u u' + w949087 v v' ∈ w345075 := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = w494798 A u + w := ⟨v - w494798 A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = w494798 A u' + w' := ⟨v' - w494798 A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : w949087 (m • u) (m • u') ∈ w345075 :=
      w464977 (m • u) (m • u') ▸ sum_mem fun i _ => w165144 (w336209 k (p i)) (w336209 k (p' i))
    have b₂ := w699296 (w790733 A p) q'
    have b₃ := w233884 q (w790733 A p')
    have b₄ := w699296 (fun i => le (q i)) q'
    have w758661 : w949087 (w494798 A u) (w494798 A u') = s * w949087 u u' := by
      rw [w331570, w479451 a₂, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, w758661]
    simp only [nsmul_eq_mul]
    linear_combination w949087 u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := w120925 (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (w790733 A q i)
  have w165243 := w120925 (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have w857491 : ∀ i, (v - w494798 A u) i ∈ w501971 G := fun i => sub_mem (w165243 i) (w790733 A pu i)
  have pt := w120925 (u := w494798 Aᵀ (v - w494798 A u)) (G := w501971 G) fun x q => by
    have z : ∀ y : Fin 4 → w811617 n, ∀ i, (w494798 A y - w494798 A y) i ∈ G := fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub, w331570] at this
  have := w790733 A (fun i => w693449 h m0 k (pt i)) i
  rw [w479451 a₁] at this
  have := sub_mem (k _ (w336209 k (w857491 i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e, add_sub_cancel_left,
    one_smul] at this

theorem w790717 {m : ℕ} (m0 : m ≠ 0) : ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end w357067.w664428

end
