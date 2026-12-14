import Mathlib
import P.M78877

set_option autoImplicit false
noncomputable section
namespace w399838.M.v129527
open Matrix

section w845688
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w581075 {κ : Type} [Fintype κ] (a b : κ → ℤ) (B : ℕ) (ha : ∀ k, |a k| ≤ B)
    (hb : ∀ k, |b k| ≤ B) : |∑ k, a k * b k| ≤ ((Fintype.card κ * B * B : ℕ) : ℤ) := by
  calc |∑ k, a k * b k| ≤ ∑ k, |a k * b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, ((B : ℤ) * B) := by
        apply Finset.sum_le_sum; intro k _; rw [abs_mul]
        exact mul_le_mul (ha k) (hb k) (abs_nonneg _) (by positivity)
    _ = ((Fintype.card κ * B * B : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring

def w095901 (v : ι → Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n × Fin n) ι ℤ := fun w837989 i => v i w837989.1 w837989.2

def w481862 (T : Matrix (Fin n) (Fin n) ℤ) : Fin n × Fin n → ℤ := fun w837989 => T w837989.1 w837989.2

theorem w621257 {α β : Type} [Fintype β] (M : Matrix α β ℤ) (w : β → ℤ) :
    M.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (w i : ℚ)) = fun i => ((M *ᵥ w) i : ℚ) := by
  funext i
  simp [mulVec, dotProduct]

theorem w886560 (v : ι → Matrix (Fin n) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (w573381 : ∀ i p q, |v i p q| ≤ B) (hT : ∀ p q, |T p q| ≤ B)
    (hli : LinearIndependent ℚ fun i => (v i).map (Int.cast : ℤ → ℚ))
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun i => (v i).map (Int.cast : ℤ → ℚ))) :
    ∃ (d : ℤ) (N : ι → ℤ), d ≠ 0 ∧
      |d| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) ∧
      (∀ i, |N i| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ)) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ i, ((N i : ℚ) / d) • (v i).map (Int.cast : ℤ → ℚ) := by
  classical
  set A : Matrix (Fin n × Fin n) ι ℤ := w095901 v with hA
  set G : Matrix ι ι ℤ := Aᵀ * A with hG
  set y : ι → ℤ := Aᵀ *ᵥ w481862 T with hy
  set w138673 : Matrix (Fin n × Fin n) ι ℚ := A.map (Int.cast : ℤ → ℚ) with w665042
  set w309457 : Matrix ι ι ℚ := G.map (Int.cast : ℤ → ℚ) with w305340
  have w091380 : w309457 = w138673ᵀ * w138673 := by
    rw [w305340, hG, w665042]
    ext i j
    simp [Matrix.mul_apply]
  obtain ⟨x₀, hx₀⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  have w347947 : w138673 *ᵥ x₀ = fun w837989 => (w481862 T w837989 : ℚ) := by
    funext w837989
    have := congrFun (congrFun hx₀ w837989.1) w837989.2
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
    rw [show ((w481862 T w837989 : ℤ) : ℚ) = ((T w837989.1 w837989.2 : ℤ) : ℚ) from rfl, ← this]
    simp [w665042, hA, w095901, mulVec, dotProduct, mul_comm]
  have w281511 : ∀ x : ι → ℚ, w138673 *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h0 : ∑ i, x i • (v i).map (Int.cast : ℤ → ℚ) = 0 := by
      ext p q
      have := congrFun hx (p, q)
      simpa [w665042, hA, w095901, mulVec, dotProduct, Matrix.sum_apply, mul_comm] using this
    funext i
    exact (Fintype.linearIndependent_iff.1 hli) x h0 i
  have w025026 : ∀ x : ι → ℚ, w309457 *ᵥ x = 0 → x = 0 := by
    intro x hx
    apply w281511
    have h1 : x ⬝ᵥ (w309457 *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [w091380, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
    exact dotProduct_self_eq_zero.1 h1
  have w877104 : w309457.det = ((G.det : ℤ) : ℚ) := by
    rw [w305340]
    exact (RingHom.map_det (Int.castRingHom ℚ) G).symm
  have hd : G.det ≠ 0 := by
    intro h0
    have : w309457.det = 0 := by rw [w877104, h0, Int.cast_zero]
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 this
    exact hx0 (w025026 x hx)
  have w075897 : ∀ i j, |G i j| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i j
    have h := w581075 (fun w837989 : Fin n × Fin n => A w837989 i) (fun w837989 => A w837989 j) B
      (fun w837989 => w573381 i w837989.1 w837989.2) (fun w837989 => w573381 j w837989.1 w837989.2)
    have e : G i j = ∑ w837989 : Fin n × Fin n, A w837989 i * A w837989 j := by simp [hG, Matrix.mul_apply]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have hyb : ∀ i, |y i| ≤ ((n * n * B * B : ℕ) : ℤ) := by
    intro i
    have h := w581075 (fun w837989 : Fin n × Fin n => A w837989 i) (fun w837989 => w481862 T w837989) B
      (fun w837989 => w573381 i w837989.1 w837989.2) (fun w837989 => hT w837989.1 w837989.2)
    have e : y i = ∑ w837989 : Fin n × Fin n, A w837989 i * w481862 T w837989 := by simp [hy, mulVec, dotProduct]
    rw [e]; refine h.trans (le_of_eq ?_); simp [Fintype.card_prod, Fintype.card_fin]
  have w557112 : ∀ M : Matrix ι ι ℤ, (∀ i j, |M i j| ≤ ((n * n * B * B : ℕ) : ℤ)) →
      |M.det| ≤ (((Fintype.card ι).factorial * (n * n * B * B) ^ Fintype.card ι : ℕ) : ℤ) := by
    intro M hM
    have h := Matrix.det_le (abv := AbsoluteValue.abs) hM
    simp only [AbsoluteValue.abs_apply, nsmul_eq_mul] at h
    refine h.trans (le_of_eq ?_); push_cast; ring
  have w467046 : w309457 *ᵥ x₀ = fun i => (y i : ℚ) := by
    rw [w091380, ← mulVec_mulVec, w347947, hy, ← w621257, w665042, Matrix.transpose_map]
  have w652731 : w309457 *ᵥ (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • fun i => (y i : ℚ) := by
    rw [w305340, w621257, mulVec_cramer]
    funext i; simp
  have w050337 : (fun i => (cramer G y i : ℚ)) = (G.det : ℚ) • x₀ := by
    have h : w309457 *ᵥ ((fun i => (cramer G y i : ℚ)) - (G.det : ℚ) • x₀) = 0 := by
      rw [mulVec_sub, mulVec_smul, w652731, w467046, sub_self]
    exact sub_eq_zero.1 (w025026 _ h)
  have hd' : (G.det : ℚ) ≠ 0 := by exact_mod_cast hd
  have hx : ∀ i, x₀ i = (cramer G y i : ℚ) / G.det := by
    intro i
    have h := congrFun w050337 i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [eq_div_iff hd', h]; ring
  refine ⟨G.det, cramer G y, hd, w557112 G w075897, ?_, ?_⟩
  · intro i
    rw [cramer_apply]
    apply w557112
    intro a b
    rw [updateCol_apply]
    split_ifs
    · exact hyb a
    · exact w075897 a b
  · rw [← hx₀]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]

end w845688

section w731238
variable {n : ℕ}

def w262178 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := γ.1.map (Int.cast : ℤ → ℚ)

theorem w472224 (a b : GL (Fin n) ℤ) : w262178 (a * b) = w262178 a * w262178 b := by
  ext i j
  simp [w262178, Units.val_mul, Matrix.mul_apply]

theorem w792283 : w262178 (1 : GL (Fin n) ℤ) = 1 := by
  simp [w262178]

theorem w779551 : Function.Injective (w262178 (n := n)) := by
  intro a b h
  apply Units.ext
  ext i j
  have := congrFun (congrFun h i) j
  simpa [w262178] using this

def w881017 (w400965 : Set (GL (Fin n) ℤ)) (k : ℕ) : Set (GL (Fin n) ℤ) :=
  {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ w400965) ∧ l.length ≤ k ∧ l.prod = γ}

def w989838 (w400965 : Set (GL (Fin n) ℤ)) (k : ℕ) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  Submodule.span ℚ (w262178 '' w881017 w400965 k)

variable (w400965 : Set (GL (Fin n) ℤ))

theorem w403149 {k k' : ℕ} (h : k ≤ k') : w881017 w400965 k ⊆ w881017 w400965 k' := by
  rintro γ ⟨l, hl, hlen, rfl⟩
  exact ⟨l, hl, hlen.trans h, rfl⟩

theorem w269658 : Monotone (w989838 w400965) := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (w403149 w400965 h))

theorem w123135 {g : GL (Fin n) ℤ} (hg : g ∈ w400965) (k : ℕ) :
    w989838 w400965 k ≤ (w989838 w400965 (k + 1)).comap (LinearMap.mulLeft ℚ (w262178 g)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  show w262178 g * w262178 l.prod ∈ w989838 w400965 (k + 1)
  rw [← w472224]
  refine Submodule.subset_span ⟨g * l.prod, ⟨g :: l, ?_, by simpa using hlen, by simp⟩, rfl⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hg
  · exact hl x hx

theorem w415059 (k : ℕ) (h : w989838 w400965 (k + 1) ≤ w989838 w400965 k) : w989838 w400965 (k + 2) ≤ w989838 w400965 (k + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, ⟨l, hl, hlen, rfl⟩, rfl⟩
  cases l with
  | nil => exact Submodule.subset_span ⟨1, ⟨[], by simp, by simp, rfl⟩, rfl⟩
  | cons g l' =>
    have hg : g ∈ w400965 := hl g (List.mem_cons_self ..)
    have hl' : ∀ x ∈ l', x ∈ w400965 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hlen' : l'.length ≤ k + 1 := by simpa using hlen
    have hm : w262178 l'.prod ∈ w989838 w400965 k := h (Submodule.subset_span ⟨l'.prod, ⟨l', hl', hlen', rfl⟩, rfl⟩)
    have := w123135 w400965 hg k hm
    simpa [List.prod_cons, w472224] using this

theorem w733740 (j : ℕ) (h : w989838 w400965 (j + 1) ≤ w989838 w400965 j) : ∀ m, j ≤ m → w989838 w400965 m ≤ w989838 w400965 j := by
  have hs : ∀ m, j ≤ m → w989838 w400965 (m + 1) ≤ w989838 w400965 m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact w415059 w400965 m ih
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (hs m hm).trans ih

theorem w326870 : ∃ j ≤ n * n, w989838 w400965 (j + 1) ≤ w989838 w400965 j := by
  by_contra hc
  push_neg at hc
  have key : ∀ j, j ≤ n * n + 1 → j ≤ Module.finrank ℚ (w989838 w400965 j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hlt : w989838 w400965 j < w989838 w400965 (j + 1) :=
        lt_of_le_not_ge (w269658 w400965 (Nat.le_succ j)) (hc j (by omega))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (by omega)
      omega
  have h1 := key (n * n + 1) le_rfl
  have h2 : Module.finrank ℚ (w989838 w400965 (n * n + 1)) ≤ n * n := by
    have := Submodule.finrank_le (w989838 w400965 (n * n + 1))
    simpa [Module.finrank_matrix] using this
  omega

theorem w908930 (m : ℕ) : w989838 w400965 m ≤ w989838 w400965 (n * n) := by
  obtain ⟨j, hj, h⟩ := w326870 w400965
  rcases le_total m (n * n) with hm | hm
  · exact w269658 w400965 hm
  · exact (w733740 w400965 j h m (hj.trans hm)).trans (w269658 w400965 hj)

def w290316 (hs : ∀ g ∈ w400965, g⁻¹ ∈ w400965) : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | ∃ l : List (GL (Fin n) ℤ), (∀ g ∈ l, g ∈ w400965) ∧ l.prod = γ}
  mul_mem' := by
    rintro _ _ ⟨l, hl, rfl⟩ ⟨l', hl', rfl⟩
    refine ⟨l ++ l', ?_, by simp⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hl x hx
    · exact hl' x hx
  one_mem' := ⟨[], by simp, rfl⟩
  inv_mem' := by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨(l.map (·⁻¹)).reverse, ?_, by simp [List.prod_inv_reverse]⟩
    intro x hx
    simp only [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hs y (hl y hy)

theorem w515569 (hs : ∀ g ∈ w400965, g⁻¹ ∈ w400965) :
    Submodule.span ℚ (w262178 '' (Subgroup.closure w400965 : Set (GL (Fin n) ℤ))) ≤ w989838 w400965 (n * n) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hc : Subgroup.closure w400965 ≤ w290316 w400965 hs :=
    (Subgroup.closure_le _).2 fun g hg => ⟨[g], by simpa using hg, by simp⟩
  obtain ⟨l, hl, rfl⟩ := hc hγ
  exact w908930 w400965 l.length (Submodule.subset_span ⟨l.prod, ⟨l, hl, le_rfl, rfl⟩, rfl⟩)

theorem w653887 (b : ℕ) (l : List (GL (Fin n) ℤ)) (hl : ∀ g ∈ l, ∀ i j, |g.1 i j| ≤ b) :
    ∀ i j, |l.prod.1 i j| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := by
  induction l with
  | nil =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | cons g l ih =>
    intro i j
    have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hg := hl g (List.mem_cons_self ..)
    rw [List.prod_cons, Units.val_mul, Matrix.mul_apply]
    calc |∑ r, g.1 i r * l.prod.1 r j| ≤ ∑ r, |g.1 i r * l.prod.1 r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin n, ((b : ℤ) * (((n * b + 1) ^ l.length : ℕ) : ℤ)) := by
          apply Finset.sum_le_sum; intro r _; rw [abs_mul]
          exact mul_le_mul (hg i r) (ih' r j) (abs_nonneg _) (by positivity)
      _ ≤ (((n * b + 1) ^ (g :: l).length : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, List.length_cons, pow_succ]
          push_cast
          have : (0 : ℤ) ≤ ((n : ℤ) * b + 1) ^ l.length := by positivity
          nlinarith

end w731238

section Core
variable {n : ℕ}

theorem w798207 (w400965 : Set (GL (Fin n) ℤ)) (hs : ∀ g ∈ w400965, g⁻¹ ∈ w400965) (b : ℕ)
    (hb : ∀ g ∈ w400965, ∀ i j, |g.1 i j| ≤ b) (T : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (hT : ∀ i j, |T i j| ≤ B) (hB : (n * b + 1) ^ (n * n) ≤ B)
    (hmem : T.map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (w262178 '' (Subgroup.closure w400965 : Set (GL (Fin n) ℤ)))) :
    ∃ (s : Finset (GL (Fin n) ℤ)) (c : GL (Fin n) ℤ → ℚ), (∀ γ ∈ s, γ ∈ w881017 w400965 (n * n) ∧
      ∃ d N : ℤ, d ≠ 0 ∧ |d| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧
        |N| ≤ (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) ∧ c γ = (N : ℚ) / d) ∧
      T.map (Int.cast : ℤ → ℚ) = ∑ γ ∈ s, c γ • w262178 γ := by
  classical
  have hW : T.map (Int.cast : ℤ → ℚ) ∈ w989838 w400965 (n * n) := w515569 w400965 hs hmem
  obtain ⟨bs, hbs, w477261, hli⟩ := exists_linearIndependent ℚ (w262178 '' w881017 w400965 (n * n))
  haveI : Finite bs := hli.finite
  letI : Fintype bs := Fintype.ofFinite bs
  have hch : ∀ m : bs, ∃ γ, γ ∈ w881017 w400965 (n * n) ∧ w262178 γ = m.1 := fun m => hbs m.2
  choose e he1 w441559 using hch
  have w442668 : Function.Injective e := by
    intro m m' h
    apply Subtype.ext
    rw [← w441559 m, ← w441559 m', h]
  set v : bs → Matrix (Fin n) (Fin n) ℤ := fun m => (e m).1 with w573381
  have w008990 : (fun m => (v m).map (Int.cast : ℤ → ℚ)) = ((↑) : bs → Matrix (Fin n) (Fin n) ℚ) := by
    funext m; exact w441559 m
  have w706168 : LinearIndependent ℚ fun m => (v m).map (Int.cast : ℤ → ℚ) := by rw [w008990]; exact hli
  have w393942 : T.map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ (Set.range fun m => (v m).map (Int.cast : ℤ → ℚ)) := by
    rw [w008990, Subtype.range_coe, w477261]; exact hW
  have hvb : ∀ m p q, |v m p q| ≤ B := by
    intro m p q
    obtain ⟨l, hl, hlen, hle⟩ := he1 m
    have h1 := w653887 b l (fun g hg => hb g (hl g hg)) p q
    rw [hle] at h1
    have h2 : (n * b + 1) ^ l.length ≤ (n * b + 1) ^ (n * n) := Nat.pow_le_pow_right (by omega) hlen
    calc |v m p q| ≤ (((n * b + 1) ^ l.length : ℕ) : ℤ) := h1
      _ ≤ (B : ℤ) := by exact_mod_cast h2.trans hB
  obtain ⟨d, N, hd, hdb, w285842, hrep⟩ := w886560 v T B hvb hT w706168 w393942
  have hk : Fintype.card bs ≤ n * n := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hH : (Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs ≤
      (n * n).factorial * (n * n * B * B + 1) ^ (n * n) := by
    apply Nat.mul_le_mul (Nat.factorial_le hk)
    calc (n * n * B * B) ^ Fintype.card bs ≤ (n * n * B * B + 1) ^ Fintype.card bs :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (n * n * B * B + 1) ^ (n * n) := Nat.pow_le_pow_right (Nat.succ_pos _) hk
  have w837062 : (((Fintype.card bs).factorial * (n * n * B * B) ^ Fintype.card bs : ℕ) : ℤ) ≤
      (((n * n).factorial * (n * n * B * B + 1) ^ (n * n) : ℕ) : ℤ) := by exact_mod_cast hH
  let c : GL (Fin n) ℤ → ℚ := fun γ => if h : ∃ m, e m = γ then (N h.choose : ℚ) / d else 0
  have hce : ∀ m, c (e m) = (N m : ℚ) / d := by
    intro m
    have h : ∃ m', e m' = e m := ⟨m, rfl⟩
    simp only [c, dif_pos h]
    rw [w442668 h.choose_spec]
  refine ⟨Finset.univ.image e, c, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hγ
    exact ⟨he1 m, d, N m, hd, hdb.trans w837062, (w285842 m).trans w837062, hce m⟩
  · rw [Finset.sum_image fun x _ y _ h => w442668 h, hrep]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hce m, show (v m).map (Int.cast : ℤ → ℚ) = w262178 (e m) from rfl]

end Core

section Num

theorem w390853 (z : ℕ) : 2 ^ z ≤ ack 3 z := by
  rw [ack_three]
  have h1 : 2 ^ (z + 3) = 8 * 2 ^ z := by ring
  have h2 : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  omega

theorem w491973 (x : ℕ) (hx : 10 ≤ x) : 3 * (x * x + 1) + 2 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [pow_succ]
    nlinarith

theorem w676416 (x : ℕ) (hx : 10 ≤ x) :
    (x * x).factorial * (x * x * ((x * x + 1) ^ (x * x)) * ((x * x + 1) ^ (x * x)) + 1) ^ (x * x) ≤
      ack 3 (ack 3 (ack 3 x)) := by
  set y := x * x + 1 with hy
  set B := y ^ (x * x) with hB
  have hy1 : 1 ≤ y := by omega
  have hxy : x * x ≤ y := by omega
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hy1
  have w349350 : B ≤ y ^ y := Nat.pow_le_pow_right hy1 hxy
  have h1 : x * x * B * B + 1 ≤ y ^ (2 * y + 1) := by
    have : x * x * B * B + 1 ≤ y * B * B := by
      have : 1 ≤ B * B := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    calc x * x * B * B + 1 ≤ y * B * B := this
      _ ≤ y * y ^ y * y ^ y := by gcongr
      _ = y ^ (2 * y + 1) := by ring
  have h2 : (x * x * B * B + 1) ^ (x * x) ≤ y ^ ((2 * y + 1) * y) := by
    calc (x * x * B * B + 1) ^ (x * x) ≤ (y ^ (2 * y + 1)) ^ (x * x) := Nat.pow_le_pow_left h1 _
      _ ≤ (y ^ (2 * y + 1)) ^ y := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hy1) hxy
      _ = y ^ ((2 * y + 1) * y) := by rw [← pow_mul]
  have h3 : (x * x).factorial ≤ y ^ y :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left hxy _).trans (Nat.pow_le_pow_right hy1 hxy))
  have h4 : (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ y ^ (y + (2 * y + 1) * y) := by
    rw [pow_add]; exact Nat.mul_le_mul h3 h2
  have h5 : y ^ (y + (2 * y + 1) * y) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have w911673 : y * (y + (2 * y + 1) * y) ≤ 2 ^ (3 * y + 2) := by
    have w315725 : y ≤ 2 ^ y := (Nat.lt_two_pow_self).le
    have : y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := by nlinarith
    calc y * (y + (2 * y + 1) * y) ≤ 4 * (y * y * y) := this
      _ ≤ 4 * (2 ^ y * 2 ^ y * 2 ^ y) := by gcongr
      _ = 2 ^ (3 * y + 2) := by ring
  have h7 : 3 * y + 2 ≤ 2 ^ x := w491973 x hx
  calc (x * x).factorial * (x * x * B * B + 1) ^ (x * x) ≤ 2 ^ (y * (y + (2 * y + 1) * y)) := h4.trans h5
    _ ≤ 2 ^ (2 ^ (2 ^ x)) := Nat.pow_le_pow_right (by norm_num)
        (w911673.trans (Nat.pow_le_pow_right (by norm_num) h7))
    _ ≤ ack 3 (ack 3 (ack 3 x)) := by
        refine (w390853 _).trans (ack_mono_right 3 ?_)
        refine (Nat.pow_le_pow_right (by norm_num) (w390853 x)).trans ?_
        exact w390853 _

end Num

section Final

theorem w796429 (K : ℕ) (d N : ℤ) (hd : d ≠ 0) (w041014 : |d| ≤ K) (w076243 : |N| ≤ K) (hK : 1 ≤ K) :
    w123946 K ((N : ℚ) / d) := by
  refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C N, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun P => Polynomial.coeff P 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h1
    simp at h1
    exact hd h1
  · have : (Polynomial.C d * Polynomial.X - Polynomial.C N).natDegree ≤ 1 := by compute_degree
    omega
  · intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs with h1 h0
    · exact absurd (h1.symm.trans h0) (by norm_num)
    · simpa using w041014
    · simpa using w076243
    · simp
  · have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    field_simp
    simp

theorem w459192 (x : ℕ) : ack 3 (ack 3 (ack 3 x)) ≤ A 9 x := by
  have w759487 : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  have hm : Monotone (ack 6) := ack_mono_right 6
  have h3 : ack 3 (ack 3 (ack 3 x)) ≤ (ack 6)^[3] x := by
    show ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 6 (ack 6 x))
    calc ack 3 (ack 3 (ack 3 x)) ≤ ack 6 (ack 3 (ack 3 x)) := ack_mono_left _ (by norm_num)
      _ ≤ ack 6 (ack 6 (ack 3 x)) := hm (ack_mono_left _ (by norm_num))
      _ ≤ ack 6 (ack 6 (ack 6 x)) := hm (hm (ack_mono_left _ (by norm_num)))
  have e : (ack 6)^[9] x = (ack 6)^[3] ((ack 6)^[6] x) := by rw [← Function.iterate_add_apply]
  unfold A; rw [e]
  exact h3.trans (hm.iterate 3 (Function.id_le_iterate_of_id_le w759487 6 x))

theorem w495019 {F : ℕ → ℕ} (g : w265480 F) (y : ℕ) : y ≤ F y := by
  have w759487 : id ≤ ack 6 := fun y => (lt_ack_right 6 y).le
  exact (Function.id_le_iterate_of_id_le w759487 9 y).trans (g.le y)

theorem w069331 {F : ℕ → ℕ} (g : w265480 F) (R : ℕ) : F (F R) ≤ w733626 F R := by
  have w759487 : id ≤ F := fun y => w495019 g y
  have e : F^[99] R = F^[97] (F^[2] R) := by rw [← Function.iterate_add_apply]
  unfold w733626; rw [e]
  exact Function.id_le_iterate_of_id_le w759487 97 _

theorem w929304 (F G : ℕ → ℕ) (g : w265480 F) (hG : ∀ R, w733626 F R ≤ G R) (red : w883958 F)
    (w570199 : w581521.v169275.w343389) : w343389 G := by
  intro D M R hSd w980278 hTi i
  obtain ⟨w886819, w201916, hy⟩ := hSd
  obtain ⟨hn, hc⟩ := w201916
  have gen := (red D R ⟨w886819, ⟨hn, hc⟩, hy⟩).2.2 M w980278.1 w980278.2.2
  have w593010 : R ≤ F R := w495019 g R
  have w709511 : 10 ≤ F R := by unfold w524132 at w886819; omega
  have hnx : D.n ≤ F R := hn.trans w593010
  let w400965 : Set (w581521.w473129 D.n) := {γ | γ ∈ D.w499190 M ∧ w421579 (F R) γ}
  have hs : ∀ g ∈ w400965, g⁻¹ ∈ w400965 := fun g hg =>
    ⟨inv_mem hg.1, fun a b => ⟨(hg.2 a b).2, by simpa using (hg.2 a b).1⟩⟩
  have hb : ∀ g ∈ w400965, ∀ a b, |g.1 a b| ≤ F R := fun g hg a b => (hg.2 a b).1
  have hT' : w581521.ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
    first
    | simp [w581521.ad, Pi.single_apply]
    | (unfold w581521.ad; simp [Pi.single_apply])
  have hmem : (D.L.c i).map (Int.cast : ℤ → ℚ) ∈
      Submodule.span ℚ (w262178 '' (Subgroup.closure w400965 : Set (w581521.w473129 D.n))) := by
    rw [← hT']
    refine Submodule.span_mono ?_ (w570199 D M w980278.1 w980278.2.1 hTi (Pi.single i 1))
    first
    | exact Set.image_mono fun γ hγ => gen.1 hγ
    | (rintro _ ⟨γ, hγ, rfl⟩; exact ⟨γ, gen.1 hγ, rfl⟩)
  have hxx : F R ≤ F R * F R + 1 := by nlinarith
  have w764911 : F R * F R + 1 ≤ (F R * F R + 1) ^ (F R * F R) :=
    Nat.le_self_pow (by positivity) _
  have w789912 : ∀ p q, |D.L.c i p q| ≤ (((F R * F R + 1) ^ (F R * F R) : ℕ) : ℤ) := by
    intro p q
    have h1 : R ≤ (F R * F R + 1) ^ (F R * F R) := w593010.trans (hxx.trans w764911)
    exact (hc i p q).trans (by exact_mod_cast h1)
  have w287275 : (D.n * F R + 1) ^ (D.n * D.n) ≤ (F R * F R + 1) ^ (F R * F R) := by
    have h1 : D.n * F R + 1 ≤ F R * F R + 1 := by have := Nat.mul_le_mul_right (F R) hnx; omega
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
  obtain ⟨s, c, w890153, heq⟩ := w798207 w400965 hs (F R) hb (D.L.c i) _ w789912 w287275 hmem
  set w720778 := (F R * F R + 1) ^ (F R * F R) with w996980
  have hH : (D.n * D.n).factorial * (D.n * D.n * w720778 * w720778 + 1) ^ (D.n * D.n) ≤ G R := by
    have h2 : D.n * D.n ≤ F R * F R := Nat.mul_le_mul hnx hnx
    have h3 : D.n * D.n * w720778 * w720778 + 1 ≤ F R * F R * w720778 * w720778 + 1 := by
      have := Nat.mul_le_mul_right w720778 (Nat.mul_le_mul_right w720778 h2); omega
    calc (D.n * D.n).factorial * (D.n * D.n * w720778 * w720778 + 1) ^ (D.n * D.n)
        ≤ (F R * F R).factorial * (F R * F R * w720778 * w720778 + 1) ^ (F R * F R) :=
          Nat.mul_le_mul (Nat.factorial_le h2)
            ((Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right (by omega) h2))
      _ ≤ ack 3 (ack 3 (ack 3 (F R))) := w676416 (F R) w709511
      _ ≤ A 9 (F R) := w459192 (F R)
      _ ≤ F (F R) := g.le (F R)
      _ ≤ w733626 F R := w069331 g R
      _ ≤ G R := hG R
  have w119855 : 1 ≤ (D.n * D.n).factorial * (D.n * D.n * w720778 * w720778 + 1) ^ (D.n * D.n) :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.succ_pos _) _)
  refine ⟨s, c, fun γ hγ => ?_, ?_⟩
  · obtain ⟨⟨l, hl, _, rfl⟩, d, N, hd, hdb, w285842, w615323⟩ := w890153 γ hγ
    refine ⟨(D.w499190 M).list_prod_mem fun g hg => (hl g hg).1, ?_⟩
    rw [w615323]
    have w387121 : ((((D.n * D.n).factorial * (D.n * D.n * w720778 * w720778 + 1) ^ (D.n * D.n) : ℕ) : ℤ)) ≤ (G R : ℤ) := by
      exact_mod_cast hH
    exact w796429 (G R) d N hd (hdb.trans w387121) (w285842.trans w387121) (w119855.trans hH)
  · rw [hT', heq]
    rfl

theorem w777853 (F : ℕ → ℕ) (g : w265480 F) (red : w883958 F) (w570199 : w581521.v169275.w343389) : w343389 (w733626 F) :=
  w929304 F (w733626 F) g (fun _ => le_rfl) red w570199

end Final

end w399838.M.v129527
