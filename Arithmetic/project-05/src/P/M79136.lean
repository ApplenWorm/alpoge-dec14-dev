import Mathlib.NumberTheory.SumFourSquares
import P.M08110

section
open w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M : w982096} {A B C : w667230 K} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g : ℕ} {π : w882018 (Fin g) →+ w316265 A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev w550196 (n : Type) : Type := Σ _ : Fin 8, n

def w725967 (L : AddSubgroup (w882018 n)) (a : w882018 n) : Prop :=
  ∀ b ∈ L, ∃ z : ℤ, w126535 a b = z

structure w015154 (L : AddSubgroup (w882018 n))
    (T : w882018 (w550196 n) ≃ₗ[ℚ] w882018 (w550196 n)) (l : ℕ) : Prop where
  sp : ∀ a b, w126535 (T a) (T b) = w126535 a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, w129427 i (T a) ∈ L) → a ∈ w429632 _
  up : ∀ a ∈ w429632 _, ∀ i, l • w129427 i (T a) ∈ L
  keep : ∀ y : w882018 n →ₗ[ℚ] w882018 n, (∀ a ∈ L, y a ∈ L) →
    (∀ a, w725967 L a → w725967 L (y a)) →
    ∀ a ∈ w429632 _, T.symm (w291295 (fun _ : Fin 8 => y) (T a)) ∈ w429632 _

def w991158 : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def w489908 (L : AddSubgroup (w882018 n)) : AddSubgroup (w882018 n) where
  carrier := {a | ∀ b ∈ L, w647451 n a b ∈ w991158}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def w001079 (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (Fin 4 → w882018 n) →ₗ[ℚ] Fin 4 → w882018 n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def w426816 : (Fin 4 → w882018 n) →ₗ[ℚ] (Fin 4 → w882018 n) →ₗ[ℚ] ℚ :=
  ∑ i, (w647451 n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
variable {G G' : AddSubgroup (w882018 n)} {u v : Fin 4 → w882018 n}

theorem w535168 (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → w882018 n) (i) :
    w001079 A u i = ∑ j, A i j • u j := by
  simp [w001079]

theorem w954620 (u v : Fin 4 → w882018 n) :
    w426816 u v = ∑ i, w647451 n (u i) (v i) := by
  simp [w426816]

theorem w561163 (u v : Fin 4 → w882018 n) :
    w426816 u v = -w426816 v u := by
  rw [w954620, w954620, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => w468252 _ _

theorem w630650 (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 →
    w882018 n) :
    w426816 u (w001079 A v) = w426816 (w001079 Aᵀ u) v := by
  simp only [w954620, w535168, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem w555200 {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ}
    (h : A * A' = s • 1)
    (u : Fin 4 → w882018 n) : w001079 A (w001079 A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [w535168, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem w867620 (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) :
    w001079 A u i ∈ G :=
  w535168 A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem w612344 (h : ∀ i, u i ∈ w489908 G) (h' : ∀ i, v i ∈ G) :
    w426816 u v ∈ w991158 :=
  w954620 u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem w983118 (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ w489908 G) :
    w426816 u v ∈ w991158 :=
  w561163 u v ▸ neg_mem (w612344 h' h)

theorem w083115 (h : ∀ v : Fin 4 → w882018 n, (∀ i, v i ∈ G) →
    w426816 u v ∈ w991158) (i) : u i ∈ w489908 G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [w954620, Finset.sum_eq_single i (fun j _ c => by
      rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem w966293 {m : ℕ} (k : ∀ a ∈ w429632 n,
    m • a ∈ G) {a : w882018 n} (h : a ∈ w489908 G) : m • a ∈ w429632 n :=
  w249960 fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [w435406, map_nsmul]
    exact this

theorem w862358 (h : G ≤ w429632 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ w429632 n, m • a ∈ G) {x : w882018 n}
    (q : x ∈ w489908 (w489908 G)) : x ∈ G := by
  have c : ∀ y : w882018 n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := w269633 m0 (Q := G.comap (nsmulAddMonoidHom m)) k
    (x := (m : ℚ)⁻¹ • x)
    (by
      rw [c]
      exact w249960 fun b p => q b fun a r =>
        w512212 p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [w435406, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [w435406, map_smul]
      exact this
  exact c x ▸ this

theorem w924950 (h : G ≤ w429632 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ w429632 n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → w882018 n) :
    ((∀ i, u i ∈ w489908 G) ∧ ∀ i, (v - w001079 A u) i ∈ G) ↔ ∀ u' v' : Fin 4 →
      w882018 n,
      (∀ i, u' i ∈ w489908 G) → (∀ i, (v' - w001079 A u') i ∈ G) →
        w426816 u u' + w426816 v v' ∈ w991158 := by
  have le : G ≤ w489908 G :=
    fun a p b q => w512212 (h p) (h q)
  have iso : ∀ u v : Fin 4 → w882018 n, (∀ i, u i ∈ w489908 G) →
    (∀ i, (v - w001079 A u) i ∈ G) →
      ∀ u' v' : Fin 4 → w882018 n, (∀ i, u' i ∈ w489908 G) →
        (∀ i, (v' - w001079 A u') i ∈ G) →
        w426816 u u' + w426816 v v' ∈ w991158 := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = w001079 A u + w := ⟨v - w001079 A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = w001079 A u' + w' := ⟨v' - w001079 A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : w426816 (m • u) (m • u') ∈ w991158 :=
      w954620 (m • u) (m • u') ▸ sum_mem fun i _ =>
        w512212 (w966293 k
          (p i)) (w966293 k (p' i))
    have b₂ := w612344 (w867620 A p) q'
    have b₃ := w983118 q (w867620 A p')
    have b₄ := w612344 (fun i => le (q i)) q'
    have w758661 : w426816 (w001079 A u) (w001079 A u') = s * w426816 u
      u' := by
      rw [w630650, w555200 a₂, map_zsmul,
        LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, w758661]
    simp only [nsmul_eq_mul]
    linear_combination w426816 u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := w083115 (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (w867620 A q i)
  have w165243 := w083115 (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have w857491 : ∀ i, (v - w001079 A u) i ∈ w489908 G :=
    fun i => sub_mem (w165243 i) (w867620 A pu i)
  have pt := w083115 (u := w001079 Aᵀ (v - w001079 A u))
    (G := w489908 G) fun x q => by
    have z : ∀ y : Fin 4 → w882018 n, ∀ i, (w001079 A y - w001079 A y) i ∈ G :=
      fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub,
      w630650] at this
  have := w867620 A (fun i => w862358 h m0 k (pt i)) i
  rw [w555200 a₁] at this
  have := sub_mem (k _ (w966293 k (w857491 i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e,
    add_sub_cancel_left,
    one_smul] at this

theorem w705348 {m : ℕ} (m0 : m ≠ 0) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end w403962.w864268.w552837

end

end

section
open w403962.v227629 w403962.w732699
open Matrix Module
noncomputable section
namespace w403962.w864268.w552837

variable {K M : w982096} {A B C : w667230 K} {e : w456366 →+* ℂ} {ε : ℚ →
    w456366} {g : ℕ} {X : w366926 M e ε (Fin g)}
  {π : w882018 (Fin g) →+ w316265 A}
variable {T : w882018 (w550196 (Fin g)) ≃ₗ[ℚ] w882018 (w550196 (Fin g))} {l : ℕ}

theorem w015154.w690454 (h : w054684 A X π)
    (z : w015154 π.ker T l) {γ : w558530 K} (f : w075739 A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (w126535 a b)) = ε (w126535 (U a) (U b))) →
      ∀ a, 8 • a ∈ w429632 _ →
        T.symm (w291295 (fun _ : Fin 8 => U) (T a)) - a ∈ w429632 _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.w691979.w178655 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have w355283 : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (w637421 fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, w381024,
      w381024, map_nsmul T,
      map_nsmul (w129427 i), hy]
  · obtain ⟨x, rfl⟩ := w860462 (m := 8) (by decide) x
    exact hy x ▸ w355283 x q
  obtain ⟨x, rfl⟩ := w860462 (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (w249960 fun w p => by
      simpa only [w435406, map_nsmul, LinearMap.smul_apply,
        smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := w860462 c0 b
  have w747348 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.w069986 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, w747348⟩)
  rw [← hs, ← map_nsmul] at w747348
  have w247127 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl w747348)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, w573381⟩ := w860462 (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := w639137 (k₁ (u1 x1)) (k₁ w247127)
  obtain ⟨z₂, e₂⟩ := w639137 (k₁ x1) (k₁ w247127)
  obtain ⟨z₃, e₃⟩ := q _ (w355283 v (w573381 ▸ w747348))
  obtain ⟨w094868, e₄⟩ := q _ w747348
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 w747348)
  have e₆ : w126535 x (c • s) = w094868 * (1 / 8) := by
    rw [← e₄, w435406 (8 • x), map_nsmul (w647451 _), LinearMap.smul_apply,
      nsmul_eq_mul, w435406]
    ring
  rw [e₆, (w287376 t _ _).1, map_zpow₀, f.2, ← (w287376 t _ _).1,
    ← e₆] at e₅
  have e₇ : ε (w126535 (U x) (U (c • s)) - w126535 x (c • s)) = 1 :=
    mul_right_cancel₀ (w287376 t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨w158059, e₈⟩ := (w196929 _).1 ((X.w457948.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have w437849 := congrArg (fun w => w126535 x (U w - w)) w573381
  refine ⟨z₁ - z₂ - z₃ + w158059, ?_⟩
  simp only [hy]
  simp only [w435406, map_sub, map_nsmul, LinearMap.sub_apply,
    LinearMap.smul_apply] at e₁ e₂ e₃ e₈ w437849 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ w437849 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - w437849

end w403962.w864268.w552837

end

end
