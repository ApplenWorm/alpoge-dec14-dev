import P.M04601
import P.M47962
import P.M75895

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w662836
open Matrix w581521.L w581521.w476069
open w692049 (w555103)
open v011509 (w112899)
variable {F : Type} [Field F] (O : ValuationSubring F) {a b c : Type} {n l : ℕ}
def w231743 (g : Matrix a b F) : Prop := ∀ i j, g i j ∈ O
def w287700 (E E' : Matrix (Fin n) b F) : Prop := ∃ k k' : w427199 n F, w231743 O k ∧ w231743 O k' ∧ k' * k = 1 ∧ E' = k * E
variable {O} {E E' E'' : Matrix (Fin n) b F}
theorem w231743.mul [Fintype b] {g : Matrix a b F} {h : Matrix b c F} (u : w231743 O g) (v : w231743 O h) : w231743 O (g * h) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (u i k) (v k j)
theorem w231743.add {g h : Matrix a b F} (u : w231743 O g) (v : w231743 O h) : w231743 O (g + h) := fun i j => add_mem (u i j) (v i j)
theorem w231743.v121055 {g h : Matrix a b F} (u : w231743 O g) (v : w231743 O h) : w231743 O (g - h) := fun i j => sub_mem (u i j) (v i j)
theorem w231743.smul {g : Matrix a b F} (u : w231743 O g) {x : F} (h : x ∈ O) : w231743 O (x • g) := fun i j => mul_mem h (u i j)
theorem w326861 {d : Fin n → F} (h : ∀ i, d i ∈ O) : w231743 O (diagonal d) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, zero_mem _]
theorem w008213 : w231743 O (1 : w427199 n F) := w326861 fun _ => one_mem _
theorem w287700.v419109 : w287700 O E E := ⟨1, 1, w008213, w008213, one_mul _, (Matrix.one_mul _).symm⟩
theorem w287700.symm : w287700 O E E' → w287700 O E' E := fun ⟨k, k', u, v, e, r⟩ =>
  ⟨k', k, v, u, mul_eq_one_comm.1 e, by rw [r, ← Matrix.mul_assoc, e, Matrix.one_mul]⟩
theorem w287700.trans : w287700 O E E' → w287700 O E' E'' → w287700 O E E'' := fun ⟨k, k', u, v, e, r⟩ ⟨h, h', u', v', e', r'⟩ =>
  ⟨h * k, k' * h', u'.mul u, v.mul v', by rw [mul_assoc, ← mul_assoc h', e', one_mul, e], by rw [r', r, Matrix.mul_assoc]⟩
theorem w287700.mul [Fintype b] (h : w287700 O E E') (g : Matrix b c F) : w287700 O (E * g) (E' * g) :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_assoc]⟩
theorem w287700.smul (h : w287700 O E E') (x : F) : w287700 O (x • E) (x • E') :=
  let ⟨k, k', u, v, e, r⟩ := h; ⟨k, k', u, v, e, by rw [r, Matrix.mul_smul]⟩
theorem w287700.v745273 {x : F} (z : x ≠ 0) (h : w287700 O (x • E) (x • E')) : w287700 O E E' := by
  simpa only [inv_smul_smul₀ z] using h.smul x⁻¹
theorem w501240 {W : Type} [CommRing W] {f : W →+* F} (h : ∀ w, f w ∈ O) {k : w427199 n W} (u : IsUnit k) : w287700 O E (k.map f * E) :=
  let ⟨k', e⟩ := u.exists_left_inv
  ⟨k.map f, k'.map f, fun _ _ => h _, fun _ _ => h _, by rw [← Matrix.map_mul, e]; exact map_one f.mapMatrix, rfl⟩

variable {A A' g g' : w427199 n F}
theorem proj (e : A' * A = 1) {x : Fin n → F} (hx : ∀ i, x i ∈ O) (S : Fin n → Prop) [DecidablePred S]
    (h : ∀ i j, S i → ¬ S j → ∃ c ∈ O, c * (x j - x i) = 1) (u : w231743 O (A * diagonal x * A')) :
    w231743 O (A * diagonal (fun i => if S i then 1 else 0) * A') := by
  have k : ∀ c ∈ O, w231743 O (A * diagonal (fun _ => c) * A') := fun c m => by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_eq_one_comm.1 e]; exact w008213.smul m
  let C : Subsemiring (Fin n → F) :=
    { carrier := {d | w231743 O (A * diagonal d * A')}
      mul_mem' := fun u v => by
        have := w231743.mul u v
        rwa [mul_assoc, ← mul_assoc A', ← mul_assoc A', e, one_mul, ← mul_assoc, mul_assoc A, diagonal_mul_diagonal] at this
      one_mem' := k 1 (one_mem _)
      add_mem' := fun u v => by have := w231743.add u v; rwa [← add_mul, ← mul_add, diagonal_add] at this
      zero_mem' := k 0 (zero_mem _) }
  let y : Fin n → C := fun i => ⟨x, u⟩ + ⟨_, k _ (neg_mem (hx i))⟩
  obtain ⟨r, s, t⟩ : IsCoprime (∏ i with S i, y i) (∏ j with ¬ S j, y j) :=
    .prod_left fun i hi => .prod_right fun j hj => by
      obtain ⟨c, m, q⟩ := h i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      exact ⟨⟨_, k c m⟩, ⟨_, k _ (neg_mem m)⟩, Subtype.ext (funext fun z => by
        show c * (x z + -x i) + -c * (x z + -x j) = 1
        linear_combination q)⟩
  have z : ∀ (T : Finset _) i, i ∈ T → (∏ j ∈ T, y j).1 i = 0 := fun T i m => by
    rw [SubmonoidClass.coe_finset_prod, Finset.prod_apply]
    exact Finset.prod_eq_zero m (add_neg_cancel _)
  have w : (fun i => if S i then 1 else 0) = (s * ∏ j with ¬ S j, y j).1 := funext fun i => by
    have q : r.1 i * (∏ i with S i, y i).1 i + s.1 i * (∏ j with ¬ S j, y j).1 i = 1 := congrFun (congrArg Subtype.val t) i
    show _ = s.1 i * (∏ j with ¬ S j, y j).1 i
    split_ifs with d
    · rwa [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero, zero_add, eq_comm] at q
    · rw [z _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, d⟩), mul_zero]
  exact w ▸ (s * ∏ j with ¬ S j, y j).2

variable {H : w555103 n l} {μ : Fin l → ℤ}
variable (H μ F) in
def w071842 (w : ℤ) : w427199 n F := diagonal fun i => if H.wt i ⬝ᵥ μ = w then 1 else 0
theorem w351105 (γ : w161820 H O.toSubring) (h : w954675 H.L g) (e : g * g' = 1) (u : w231743 O g) : w231743 O g' := by
  obtain ⟨κ, k⟩ := ((isUnit_iff_isUnit_det _).2 γ.w825663).exists_left_inv
  have k' : κ.map O.toSubring.subtype * w825663 H.L F = 1 := by
    rw [← w380013.w559729.w367697 O.toSubring.subtype, ← Matrix.map_mul, k]; exact map_one O.toSubring.subtype.mapMatrix
  rw [← one_mul g', ← k', ← h.w825663 e, mul_assoc, mul_assoc, e, mul_one]
  exact w231743.mul (fun i j => (κ i j).2) (w231743.mul (fun i j => u j i) fun i j => intCast_mem O _)
theorem w454723 (γ : w112899 H O.toSubring) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : w954675 H.L A) (e : A * A' = 1) (hk : g' ∈ G H ⊤ ⊤) (ia : w231743 O g)
    (e1 : A = g * g') (h1 : w231743 O (A * w071842 F H μ 1 * A')) (h2 : w231743 O (A * w071842 F H (-μ) 1 * A')) :
    ∃ m m', w954675 H.L m' ∧ m' * m = 1 ∧ m' ∈ w681938 H F (w095070 ⊤ μ) ∧ w231743 O (A * m) ∧ w231743 O (m' * A') := by
  have δ := (γ.map O.toSubring.subtype).tow161820
  have hP : ∀ j, w231743 O (A * w071842 F H μ (H.wt j ⬝ᵥ μ) * A') := fun j => by
    have := abs_le.1 (w j)
    obtain q | q | q : H.wt j ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ = -1 ∨ H.wt j ⬝ᵥ μ = 0 := by omega
    · rwa [q]
    · simpa only [q, w071842, dotProduct_neg, neg_eq_iff_eq_neg] using h2
    · have := (w008213.v121055 h1).v121055 h2
      rw [← e, ← sub_mul, ← sub_mul, ← mul_one_sub, ← mul_sub, w071842, w071842, ← diagonal_one, diagonal_sub, diagonal_sub] at this
      convert this using 3
      refine congrArg diagonal (funext fun i => ?_)
      have := abs_le.1 (w i)
      rw [q, dotProduct_neg]
      split_ifs <;> first | omega | simp
  obtain ⟨ρ, w575353, r1, -⟩ := γ.w739279.refine μ
  obtain ⟨k', hk', w219224, -⟩ := δ.w086024 hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := γ.w451289 (μ := ρ) (fun i a _ => w575353 i a) hk'
  have z : ∀ v ∈ w095070 ⊤ μ, v ∈ (⊤ : v574918 l) ∧ v ⬝ᵥ μ = 0 := fun v => v011509.w844146.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.w333524 z (mul_mem (δ.w438737 z (fun v a b => v011509.w844146.2 ⟨a, b⟩) r1 hu) (δ.w062299 z (w202949 ht)))
  obtain ⟨k₁, hk₁, w456038, -⟩ := δ.w086024 hk₀
  obtain ⟨m', hm', m1, w066881⟩ := δ.w086024 hm
  have b : w231743 O (A * (m * N)) := by
    rw [← e2, e1, mul_assoc, ← mul_one (u * t), ← w456038, ← mul_assoc (u * t), ← mul_assoc g', w219224, one_mul]
    exact ia.mul (w740360 γ.two hk₁)
  have c1 : ∀ s, w071842 F H μ s * m = m * w071842 F H μ s := fun s => Matrix.ext fun i j => by
    rw [w071842, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt i - H.wt j ∈ w095070 ⊤ μ
    · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (z _ c).2)]
    · rw [v011509.w433694 hm i j c, zero_mul, zero_mul]
  have w674330 : w231743 O (A * m) := fun i j => by
    have := (hP j).mul b i j
    rw [mul_assoc, ← mul_assoc A', mul_eq_one_comm.1 e, one_mul, mul_assoc, ← mul_assoc _ m, c1, mul_assoc, ← mul_assoc,
      Matrix.mul_apply] at this
    rw [← mul_one (A * m), Matrix.mul_apply]
    convert this using 3 with s
    rw [w071842, diagonal_mul]
    split_ifs with c
    · rw [one_mul, eq_comm, ← sub_eq_zero]
      exact (δ.w171840.1 hN).2 s j fun q => by have := q.2; rw [sub_dotProduct, c] at this; omega
    · rw [zero_mul]
      exact one_apply_ne fun q => c (q ▸ rfl)
  exact ⟨m, m', (δ.w484050 hm').1, w066881, v011509.w433694 hm', w674330, w351105 γ.tow161820 (h.mul (δ.w484050 hm).1) (v011509.w962140 e m1) w674330⟩
def w836959 : Prop := w380013.w280016 fun p n _ H μ _ _ => ∀ (F : Type) [Field F] (O : ValuationSubring F),
  (∀ d : ℕ, d.Coprime p → IsUnit (d : O.toSubring)) → w161820 H O.toSubring ∧ ∀ A A' : w427199 n F, w954675 H.L A → A * A' = 1 →
    w231743 O (A * w071842 F H μ 1 * A') → w231743 O (A * w071842 F H (-μ) 1 * A') →
    ∃ m m', w954675 H.L m' ∧ m' * m = 1 ∧ m' ∈ w681938 H F (w095070 ⊤ μ) ∧ w231743 O (A * m) ∧ w231743 O (m' * A')
theorem w320304 : w836959 := fun n l H σ => by
  obtain ⟨c, c0, h⟩ := w337615 n l H σ
  obtain ⟨c', h'⟩ := v011509.w321958 σ
  obtain ⟨𝒟, -, h⟩ := h ⊤
  refine ⟨c + c', by omega, fun _ p μ hp k w F _ O u => ?_⟩
  have v : ∀ c < p, IsUnit (c.factorial : O.toSubring) := fun c k => u _ (hp.coprime_factorial_of_lt k).symm
  have γ := h' c' le_rfl _ (v c' (by omega))
  obtain ⟨r, m, q⟩ := v011509.w684264 (v c (by omega))
  replace q : r * c.factorial = 1 := by simpa [mul_comm] using q
  refine ⟨γ.tow161820, fun A A' a e => ?_⟩
  obtain ⟨δ, ⟨-, k, hk, s⟩, -⟩ := (h F ⟨r, trivial, q⟩ A).1 ⟨⟨⟨A, A', e, mul_eq_one_comm.1 e⟩, rfl⟩, a⟩
  exact w454723 γ w a e (w749008 (γ.map O.toSubring.subtype).two ▸ hk) (w231743.smul (g := δ.map Int.cast) (fun _ _ => intCast_mem O _) m)
    (by rw [Matrix.smul_mul, ← s, smul_smul, q, one_smul])
theorem w693822 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} (w379032 : Function.Injective f) {M : w427199 n R}
    (h : w954675 H.L (f.mapMatrix M)) : w954675 H.L M :=
  w033987 fun i => sub_eq_zero.1 (Matrix.map_injective w379032 (show f.mapMatrix _ = f.mapMatrix _ by rw [w071569, h, sub_self, map_zero]))

end w581521.w556393.w662836
