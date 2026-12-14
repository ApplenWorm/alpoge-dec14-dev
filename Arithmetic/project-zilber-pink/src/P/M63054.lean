import P.M46554
import P.M07759
import P.M05009
import P.M49751
import P.M60207
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology Kronecker
open w299695 (E w524132 Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def v921748 (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ e : ℕ, Le j R e ∧ ∀ N, f N ≤ (N + 2) ^ e
section
variable {i j R : ℕ} {f h : ℕ → ℕ}
theorem v921748.mono (x : v921748 i R f) (y : i ≤ j := by decide) : v921748 j R f := x.imp fun _ x => ⟨x.1.mono y, x.2⟩
theorem v921748.const (R c : ℕ) (x : Le 2 R c := by first | exact w299695.Le.v570375 (by assumption) | (apply w299695.Le.v458496; decide)) :
    v921748 2 R fun _ => c := ⟨c, x, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem v921748.v011996 (R : ℕ) : v921748 0 R fun N => N := ⟨1, Le.v952775, fun N => by simp⟩
theorem v921748.mul : v921748 i R f → v921748 j R h → v921748 (max i j + 1) R fun N => f N * h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b, (x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _)),
    fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem v921748.add : v921748 i R f → v921748 j R h → v921748 (max i j + 1 + 1) R fun N => f N + h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b + 1, ((x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _))).add Le.v952775, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem v921748.pow' {k : ℕ} : v921748 i R f → Le j R k → v921748 (max i j + 1) R fun N => f N ^ k := fun ⟨a, x, ha⟩ y =>
  ⟨a * k, (x.mono (le_max_left _ _)).mul (y.mono (le_max_right _ _)),
    fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem v921748.pow (k : ℕ) (x : v921748 i R f) (y : k ≤ 65536 := by decide) : v921748 (max i 0 + 1) R fun N => f N ^ k :=
  x.pow' (Le.v458496 y)
theorem v921748.comp : v921748 i R f → v921748 j R h → v921748 (max (max j 2 + 1 + 1) i + 1) R fun N => f (h N) := fun ⟨_, x, ha⟩ hh =>
  ((hh.add (v921748.const R 2)).pow' x).imp fun _ hb => ⟨hb.1, fun N => (ha _).trans (hb.2 N)⟩
theorem v921748.val {N : ℕ} (x : v921748 i R f) (y : Le i R N) : Le (i + 1 + 2) R (f N) :=
  let ⟨_, a, b⟩ := x; ((y.add Le.v952775).pow (a.mono (Nat.le_succ i))).v558824 (b N)
end
theorem w728007 (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : v921748 6 R (w236842 κ) :=
  ((v921748.const R _ (Le.v576702 (j := 0) (Le.v570375 h))).mul
    (((v921748.v011996 R).add (v921748.const R 1)).pow' (Le.v570375 (j := 0) h))).mono
theorem w697355 (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : v921748 7 R (w091031 κ) :=
  ((w728007 R κ).comp ((v921748.const R (Fintype.card κ)).mul ((v921748.v011996 R).mul (v921748.v011996 R)))).mono
def w688233 (g r R : ℕ) : Prop := Fintype.card (w613553 g) ≤ R ∧ Fintype.card (w613553 g × w613553 g) ≤ R ∧ Fintype.card (w613553 g × Fin r) ≤ R ∧
  Fintype.card (Fin r × Fin r) ≤ R ∧ Fintype.card (w613553 (g + r)) ≤ R ∧ Fintype.card (w613553 (g + r) × w613553 (g + r)) ≤ R
theorem w141596 {R₀ R : ℕ} (hB : w524132 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) (h : E 1 R₀ ≤ R) : w688233 g r R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine le_trans (w299695.w938564 hB ?_) h <;>
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;>
    repeat' first | exact Le.v570375 hg | exact Le.v570375 hr | apply Le.mul | apply Le.add

theorem w861502 {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    w591806 (⊤ : Submodule ℚ (Matrix m n ℚ)) 1 := fun A _ => by
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (A i j) = A i j • single i j (1 : ℚ) by simp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, w980423 i j⟩)
theorem w625755 (m1 : w819929) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : w591806 q 1) (hs : w591806 s 1) :
    w591806 (w043171 (g := g) (r := r) m1 p q s) (1 + Fintype.card (w613553 g) * (1 * 1)) := by
  rintro _ ⟨⟨c, a, v, S⟩, ⟨h1, h2, h3, -⟩, rfl⟩
  have ib : ∀ a v S, w378386 1 a → w378386 1 v → w378386 1 S → w378386 (1 + Fintype.card (w613553 g) * (1 * 1)) (w906864 ℚ m1 ((0 : ℚ), a, v, S) : v460876 (g + r) ℚ) :=
    fun a v S x y z => by have := w600295 (k := 0) zero_le_one x y z; rwa [Nat.cast_zero] at this
  rw [show (c, a, v, S) = c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S) by simp, map_add, map_add, map_add,
    map_smul]
  let Z : Set (v460876 (g + r) ℚ) := {A ∈ w043171 m1 p q s | w378386 (1 + Fintype.card (w613553 g) * (1 * 1)) A}
  refine add_mem (add_mem (add_mem ?_
    (push (s := Z) hq (w906864 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, _, 0, 0),
      ⟨zero_mem _, m, zero_mem _, trivial⟩, rfl⟩, ib _ 0 0 ⟨B, b, rfl⟩ w416803 w416803⟩) a h2))
    (push (s := Z) hs (w906864 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, 0, _, 0),
      ⟨zero_mem _, zero_mem _, m, trivial⟩, rfl⟩, ib 0 _ 0 w416803 ⟨B, b, rfl⟩ w416803⟩) v h3))
    (push (s := Z) w861502 (w906864 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _) (fun B b _ =>
      ⟨⟨(0, 0, 0, _), ⟨zero_mem _, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ib 0 0 _ w416803 w416803 ⟨B, b, rfl⟩⟩) S trivial)
  rcases hp with rfl | rfl
  · rw [show c = 0 from h1, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, ⟨trivial, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ?_⟩)
    have := w600295 (g := g) (r := r) (k := 1) le_rfl w416803 w416803 w416803
    rwa [Nat.cast_one] at this
theorem w120168 (c : ℚ) (a v S) (j : Fin r) : v602622 c a v S *ᵥ low ℚ g j = (-c) • low ℚ g j := by
  ext i
  obtain ⟨x | x | x, rfl⟩ := (w694113 g r).surjective i <;>
    simp [show low ℚ g j = Pi.single (w694113 g r (.inr (.inl j))) 1 from rfl, v602622, w683382, one_apply, Pi.single_apply]
  split_ifs <;> simp
theorem w155285 (m1 : w819929) (R : ℕ) (hd : w688233 g r R) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : w591806 q 1) (hs : w591806 s 1) :
    ∃ f, v921748 14 R f ∧ ∀ U N, w273579 U N → w591806 (U ⊓ w043171 (g := g) (r := r) m1 p q s) (f N) := by
  obtain ⟨d1, -, -, -, -, w644158⟩ := hd
  exact ⟨_, ((w697355 R _ w644158).comp ((v921748.v011996 R).add ((w697355 R _ w644158).comp ((v921748.const R 1).add
    ((v921748.const R (Fintype.card (w613553 g))).mul (v921748.const R (1 * 1))))))).mono,
    fun _ _ hU => w191347 (hU.v467638 (w540013 (w625755 m1 hp hq hs)))⟩
theorem w729243 (m1 : w819929) (R : ℕ) (hd : w688233 g r R) {𝔭 : Submodule ℚ (v460876 (g + r) ℚ)} (h : ∀ A, A ∈ 𝔭 ↔ w155687 A) :
    ∃ f, v921748 17 R f ∧ ∀ U N, w273579 U N → w591806 (U ⊓ 𝔭) (f N) := by
  obtain ⟨f, pf, hf⟩ := w155285 m1 R hd (.inr rfl) w861502 w861502
  have w531433 := hd.2.2.2.2.1
  let Φ : v460876 (g + r) ℚ →ₗ[ℚ] v460876 (g + r) ℚ := LinearMap.mulRight ℚ (J (Fin (g + r)) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin (g + r)) ℚ)
  have e : w273579 (LinearMap.ker Φ) (Fintype.card (w613553 (g + r)) * (1 * 1) + Fintype.card (w613553 (g + r)) * (1 * 1)) :=
    ⟨Set.range fun p : w613553 (g + r) × w613553 (g + r) => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ Φ, by
      rintro _ ⟨p, rfl⟩
      exact w534772.2 fun a b => w534772.1 (((w980423 a b).v159054.mul w863697).add (w863697.mul (w980423 a b))) p.1 p.2,
    fun x => ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
      fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩⟩
  have n := (v921748.const R (Fintype.card (w613553 (g + r)))).mul (v921748.const R (1 * 1))
  refine ⟨_, (pf.comp ((v921748.v011996 R).add (n.add n))).mono, fun U N hU => ?_⟩
  have : 𝔭 = LinearMap.ker Φ ⊓ w043171 m1 ⊤ ⊤ ⊤ := Submodule.ext fun A => (h A).trans ⟨fun x => ⟨x.1, by
      obtain ⟨c, a, v, S, -, -, e⟩ := (w294847 m1).1 x
      exact (w778801 m1).2 ⟨c, trivial, a, trivial, v, trivial, S, e.symm⟩⟩, fun x => ⟨x.1, by
      obtain ⟨c, -, a, -, v, -, S, rfl⟩ := (w778801 m1).1 x.2
      exact ⟨-c, w120168 c a v S⟩⟩⟩
  rw [this, ← inf_assoc]
  exact hf _ _ (hU.v467638 e)

theorem w902565 (n : Type) [Fintype n] [DecidableEq n] (R : ℕ) (d1 : Fintype.card n ≤ R)
    (d2 : Fintype.card (n × n) ≤ R) : ∃ f, v921748 9 R f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    w591806 𝔪.toSubmodule N → w273579 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, v921748.mono ((v921748.const R (Fintype.card (n × n))).mul ((w697355 R (n × n)).mul
    (((v921748.const R (Fintype.card n)).mul ((v921748.const R 1).mul (v921748.v011996 R))).add
      ((v921748.const R (Fintype.card n)).mul ((v921748.v011996 R).mul (v921748.const R 1)))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := w540013 h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, w378386 N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact w534772.2 fun i j => (h1 l hl).val (((w980423 i j).mul hy).v121055 (hy.mul (w980423 i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)
theorem w228190 (s1 : v532899) (w624511 : w831177) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) (R₀ R : ℕ) (hB : w524132 R₀) (d0 : Fintype.card (m × n) ≤ R₀) (d1 : (c ^ 2)⁻¹ ≤ R₀) (hR : w299695.E 5 R₀ ≤ R) :
    ∃ f, v921748 11 R f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), w654877 c Q χ → w654877 c Q' χ' →
      (∀ x ∈ 𝒢, w973183 ℚ x ∈ U) → U ≤ Submodule.span ℚ (w973183 ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ w821985 ℝ U, Q * w343542 x * Q' = w973183 ℝ E * z * w973183 ℝ E') → w591806 U (f X) := by
  obtain ⟨C, d2, hC⟩ := w394268 (m × n) (c ^ 2) (by positivity) R₀ hB d0 d1
  have d3 : ⌈C⌉₊ ≤ R := (Nat.ceil_le.2 d2).trans hR
  have w485701 : Fintype.card (m × n) ≤ R := (w299695.w718892 5 d0).trans hR
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, v921748.mono ((v921748.const R ⌈C⌉₊).mul ((((w728007 R (m × n)).pow 2).mul (v921748.const R (Fintype.card (m × n)))).add (v921748.const R 1))),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 w731638 w969539 => ?_⟩
  have hw := ((w624511 m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => w406599 ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := w969539 _ (g1 x.1 x.2)
      refine ⟨w406599 ℝ z, w794988 ℝ g2 ((Submodule.span ℝ _).comap (w406599 ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [w801420]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [w343542, w801420] at e
        rw [← w'.1.eq, show w163463 (E ⊗ₖ E'ᵀ) = w973183 ℝ E ⊗ₖ (w973183 ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          w097720, ← e]
        exact w097720 Q Q' (w973183 ℝ x.1))
    fun x y => by rw [w097720, w305027]; exact w731638 _ x.2 _ y.2
  have w376869 := hC _ _ ((w236842 (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, w163463, ← w336280]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have w004267 : (D : ℚ) • w973183 ℚ x = ∑ k, (x k.1 k.2 : ℚ) • w973183 ℚ ((w406599 ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), w004267]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨w736057 (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (w376869 (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this
theorem w355582 (l1 : v804937) (w079641 : v972529) (w924829 : w311857) (s1 : v532899) (w624511 : w831177) (m1 : w819929) (w066881 : w867821) (w605206 : w537219)
    (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : w524132 R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) : ∃ f, v921748 29 R f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : w467740 g) b s N, s.IsSymm →
      w773707 (v453658 (v886128 γ.1) b s) 𝔨 𝔪 → w591806 𝔪.toSubmodule N → w496948 𝔨 T → v354052 c (v918804 T) → v599993 g r ∈ 𝔨.normalizer →
      w591806 (v918797 𝔨).toSubmodule (f N) ∧ w591806 (v527400 𝔨) (f N) ∧ w591806 (v638756 𝔨) (f N) := by
  have hd : w688233 g r R := w141596 hB hg hr₀ ((w299695.w848451 (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, w485701, w531433, w644158⟩ := id hd
  obtain ⟨u1, w780697, w991243, -⟩ : w688233 g r (E 2 R₀) := w141596 hB hg hr₀ (w299695.w848451 (by decide) _)
  obtain ⟨c1, u4, hc1, h4⟩ := w614009 g c hc R₀ hB hg hc'
  obtain ⟨c2, w801816, w009678, h1⟩ := w389975 (w613553 g) c1 hc1 _ (hB.E 2) u1 u4
  rw [w299695.w579519] at w801816
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  have w287050 : (min (min c1 c2) 1)⁻¹ ≤ E 3 R₀ := by
    rcases min_choice (min c1 c2) 1 with e | e <;> rw [e]
    · rcases min_choice c1 c2 with e | e <;> rw [e]
      exacts [w299695.w956890 u4, w801816]
    · rw [_root_.inv_one]; exact_mod_cast le_trans (by decide) (hB.E 3)
  have w886201 : (min (min c1 c2) 1 ^ 2)⁻¹ ≤ E 4 R₀ := by
    rw [← inv_pow]; exact w299695.w117147 hB (w299695.w090616.pow (w299695.w090616.v570375 (by positivity) w287050) Le.v952775)
  have w355283 : E 5 (E 4 R₀) ≤ R := (w299695.w579519 5 4 R₀).trans_le hR
  obtain ⟨w575353, w962033, hr0⟩ := w228190 s1 w624511 (w613553 g) (w613553 g) hc3 _ R (hB.E 4) (w299695.up w780697) w886201 w355283
  obtain ⟨r1, w578995, hr1⟩ := w228190 s1 w624511 (w613553 g) (Fin r) hc3 _ R (hB.E 4) (w299695.up w991243) w886201 w355283
  obtain ⟨w085608, w035813, w029106⟩ := w155285 m1 R hd (.inl rfl) w861502 w861502
  obtain ⟨f1, w289013, hf1⟩ := w155285 m1 R hd (q := ⊥) (.inl rfl) bot_le w861502
  obtain ⟨f2, pf2, hf2⟩ := w155285 m1 R hd (q := ⊥) (s := ⊥) (.inl rfl) bot_le bot_le
  have w450000 := w035813.comp (w697355 R (w613553 (g + r) × w613553 (g + r)))
  have w456038 := w289013.comp (w697355 R (w613553 (g + r) × w613553 (g + r)))
  have n0 := v921748.const R (Fintype.card (w613553 g))
  refine ⟨_, v921748.mono (((w962033.comp ((v921748.const R (Fintype.card (w613553 g × w613553 g))).mul
      ((n0.mul ((n0.mul ((v921748.const R 1).mul w450000)).mul (v921748.const R 1))).mul w450000))).add
    (w578995.comp ((v921748.const R (Fintype.card (w613553 g × Fin r))).mul ((n0.mul ((v921748.const R 1).mul w456038)).mul w456038)))).add
    (pf2.comp (w697355 R (w613553 (g + r) × w613553 (g + r))))), fun 𝔨 𝔪 T γ b s N hs w391106 hm hN hr hw => ?_⟩
  have hγ := ((w079641 g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := w605206 g r T hN.1
  obtain ⟨t1, -, -, w748634⟩ := a3 𝔨 hp hw
  obtain ⟨n1, w570428, -⟩ := (a2 _ _ _ t1).2.1 (w748634 hN).1
  have w579066 := (h4 _ hr).1
  have w247127 := (w624511 _ Unit c1 _ _ hc1 w579066).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have w187560 := (w624511 _ Unit c2 _ _ w009678 (h1 _ _ w579066).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have w850106 := (w624511 (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := w540013 hm
  have w674330 : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have w630743 := SymplecticGroup.mem_iff'.1 γ.2
  have w367541 := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : w973183 ℚ γ⁻¹.1 = (v886128 γ.1)⁻¹ := (w973586 γ).symm
  refine ⟨w799569 (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | w973183 ℚ z ∈ v918797 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ w085608 (w091031 (w613553 (g + r) × w613553 (g + r)) N)} _
      w247127 w187560 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    w799569 (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | w973183 ℚ z ∈ v527400 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (w091031 (w613553 (g + r) × w613553 (g + r)) N)} _
      w247127 w850106 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), w799569 (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (w391106 _).1 ((w058410 m1 hp).1 hx)
    rw [w580742 w066881 hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (w029106 _ _ e) (mulRightLinearMap _ ℚ (v886128 γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (v886128 γ.1)⁻¹ ∘ₗ w656684 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (w778801 m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (v886128 γ.1)⁻¹ * w656684 ℚ _ * v886128 γ.1
      rw [w590076, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (w778801 m1).1 hB'.2
      obtain ⟨v', S', w747348, -⟩ := v037707 m1 w066881 hγ b hs hp w391106 (e1.symm ▸ hB'.1 :)
      have e2 : w973183 ℚ (γ⁻¹.1 * w656684 ℤ B * γ.1) = (v886128 γ.1)⁻¹ * w656684 ℚ (w973183 ℚ B) * v886128 γ.1 := by
        rw [w336280, w336280, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, w590076]
        exact (w058410 m1 hp).2 (w582376 m1 hp hw w747348).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, w674330, Matrix.mul_one, ← Matrix.mul_assoc, w674330, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) w630743 w367541]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact w262487 (w844737 (w844737 w713230 hx.2) w713230) hy.2
  · refine ⟨_, (w924829 g _ _ n1).1 _ (w706163 hx), ?_⟩
    have e1 : (w814766 (v918804 T))⁻¹ = -(w040329 (v918804 T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [w814766, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (w040329 _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, w814766, w794504]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (w391106 _).1 ((w993607 m1).1 hx)
    rw [w186896 w066881 hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (v886128 γ.1)⁻¹ ∘ₗ w835325 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (w778801 m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, w866828, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (w778801 m1).1 hB'.2
      obtain ⟨v', S', w747348, -, w583709⟩ := v037707 m1 w066881 hγ b hs hp w391106 (e1.symm ▸ hB'.1 :)
      have e2 : w973183 ℚ (γ⁻¹.1 * w835325 ℤ B) = (v886128 γ.1)⁻¹ * w835325 ℚ (w973183 ℚ B) := by rw [w336280, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, w866828, ← (w583709 rfl rfl).1]
        exact (w582376 m1 hp hw w747348).2.1
      · rw [← Matrix.mul_assoc, w674330, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w630743]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact w262487 (w844737 w713230 hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (w570428 x hx).1, ?_⟩
    rw [w814766, w794504, w973183, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (w391106 _).1 ((w746400 m1).1 hx)
    rw [w186896 w066881 hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, w580215, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (w397738 0 0 0 x).symm (push (hf2 _ _ e) (w785456 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (w778801 m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (w778801 m1).1 hB'.2
    obtain ⟨v', S', w747348, -, w583709⟩ := v037707 m1 w066881 hγ b hs hp w391106 (e1.symm ▸ hB'.1 :)
    refine ⟨?_, w785456 ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, w397738, ← (w583709 rfl rfl).2 rfl]
    exact (w582376 m1 hp hw w747348).2.2
theorem w159504 (m1 : w819929) (w066881 : w867821) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) (g r : ℕ)
    (R : ℕ) (hd : w688233 g r R) : ∃ f, v921748 19 R f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : w467740 (g + r)) N, w419489 γ → w773707 (v886128 γ.1) 𝔥 𝔪 → w591806 𝔪.toSubmodule N → w668408 𝔥 T →
      ∃ (z : ℤ) (v : w772616 g r ℤ) (S : w599178 r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ v602622 (z : ℚ) 0 (w973183 ℚ v) (w973183 ℚ S) ∈ 𝔥 := by
  obtain ⟨d1, d2, d3, w485701, w531433, w644158⟩ := id hd
  obtain ⟨f, pf, hf⟩ := w155285 m1 R hd (q := ⊥) (.inr rfl) bot_le w861502
  refine ⟨_, v921748.mono ((pf.comp (w697355 R (w613553 (g + r) × w613553 (g + r)))).add (v921748.const R 1)), fun 𝔥 𝔪 T γ N hγ w391106 hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(w108492 _ 0 _ 0 (w973183 ℚ 0) 0 (w973183 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (w308319 ℚ).map_zero, (w308319 ℚ).map_zero⟩, w315849 m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := w263300 w066881 hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := w605206 g r T hA.1
  have w087246 := w679962 w066881 (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := w922011 (w315547 w087246) 𝔥
  obtain ⟨v, S, h3, -⟩ := v037707 m1 w066881 (one_mem _) v₀ h1 hA.2.1 c1 (((w743280 g r).2.2 _ ((w258653 g r T hA.1).2.2.2 _ w087246).1).2.1 𝔨
    ((((w399601 g r _ w087246).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, w391106, e, w186896 w066881 h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (w540013 hm)) (entryLinearMap ℚ ℚ (w694113 g r (.inr (.inr ⟨0, hr⟩))) (w694113 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (w778801 m1).1 hB'.2
      obtain ⟨v, S, w747348, w583709, -⟩ := v037707 m1 w066881 h0 b hs hA.2.1 (e ▸ w391106) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at w747348 w583709
      rw [← e, e1, w973586, v886128, v886128, ← w336280, ← w336280] at w583709
      have t1 := (w051862 t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, w835325 ℤ (γ⁻¹.1 * B * γ.1), w785456 ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (w866828 t 0 v S).symm.trans (congrArg (w835325 ℚ) w583709), (w397738 t 0 v S).symm.trans (congrArg (w785456 ℚ) w583709)] at w747348
      exact w747348) _ ⟨h3, (w778801 m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((w051862 _ _ _ _ _).symm.trans h4)
def w348179 (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔩 : Lie (g + r)) T N, w869835 c T → w496948 𝔩 T → w117227 𝔩 N →
  ∃ (q : ℕ) (v₀ : w772616 g r ℤ) (s₀ : w599178 r ℤ) (w431854 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    w773707 (v453658 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) w431854 𝔩 ∧ v599993 g r ∈ w431854.normalizer ∧
    (w668408 𝔩 T → v599993 g r ∈ w431854) ∧ w591806 (v918797 w431854).toSubmodule ((N + 2) ^ e) ∧ w591806 (v527400 w431854) ((N + 2) ^ e) ∧
    w591806 (v638756 w431854) ((N + 2) ^ e)
theorem w668472 (l1 : v804937) (w079641 : v972529) (w924829 : w311857) (s1 : v532899) (w624511 : w831177) (m1 : w819929) (w066881 : w867821) (w894543 : w907858)
    (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : w524132 R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) :
    ∃ e, Le 55 R e ∧ w348179 g r c e := by
  have hd : w688233 g r R := w141596 hB hg hr₀ ((w299695.w848451 (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, w485701, w531433, w644158⟩ := id hd
  obtain ⟨w548667, pp, hp⟩ := w355582 l1 w079641 w924829 s1 w624511 m1 w066881 w605206 g r hc R₀ hB hg hr₀ hc' R hR
  obtain ⟨f1, w289013, hf1⟩ := w159504 m1 w066881 w258653 w743280 w399601 w605206 g r R hd
  obtain ⟨𝔭, hp1, hp2⟩ := (w743280 g r).2.1
  obtain ⟨fn, w153357, hn⟩ := w902565 (w613553 (g + r)) R w531433 w644158
  obtain ⟨w379032, pi, hi⟩ := w729243 m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  have P0 := (v921748.v011996 R).add (pi.comp w153357)
  have w047994 := (v921748.const R (Fintype.card (w613553 g × Fin r))).mul ((w697355 R (w613553 g × Fin r)).comp (pp.comp P0))
  have w260135 := (v921748.const R (Fintype.card (Fin r × Fin r))).mul ((w697355 R (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := v921748.const R (Fintype.card (w613553 g))
  obtain ⟨e, w681963, he⟩ := (((v921748.const R 2).mul ((w289013.comp P0).pow 2)).mul ((((v921748.const R 1).add w047994).add w260135).add
    (n0.mul (n0.mul (((v921748.const R 1).add w047994).mul w047994))))).add pp
  refine ⟨e, w681963.mono (by decide), fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, w391106, hm⟩ := w062216 w079641 hS
  have w015134 := ((w066881 g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := w263300 w066881 hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → w773707 (v453658 1 b s) 𝔨 𝔥 → w773707 (v886128 γ.1) 𝔥 𝔫 → w591806 𝔫.toSubmodule M →
      w496948 𝔥 T → v599993 g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((w573579 b₀ (v886128 γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := w086033 c1 c2
      rwa [eγ, (((w066881 g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((w261821 w066881 w399601 hs c1 hT.1).1 h2)
      ((w902978 w079641 m1 w894543 hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, w731638, w969539⟩ : ∃ 𝔥 𝔫, w773707 (v886128 γ.1) 𝔥 𝔫 ∧ w591806 𝔫.toSubmodule (N + w379032 (fn N)) ∧ w668408 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (w668408 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : w668408 𝔩 T
    · exact ⟨𝔩, 𝔪, w391106, w799569 hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, w560602, -⟩ := (w743280 g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (w278286 (w315547 w015134) w391106 A) ?_,
      w799569 (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((w560602 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, w915672⟩ := w922011 (w315547 w015134) 𝔭
    obtain ⟨w395336, w905775⟩ := w648601 (w315547 w015134) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((w399601 g r _ w015134).2.2.2 _ _ w915672).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((w915672 A).1 h)),
      fun h => (hp1 _).2 (((((w399601 g r _ (w399601 g r _ w015134).1).2.2.2 _ _ (w066414 (w315547 w015134) w905775)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((w905775 A).2 h))⟩
  obtain ⟨z, v, S, z0, w617143, w020316⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have w209388 : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • w973183 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, w410163⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • w973183 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := w410163 ▸ ((w240889 m1 (g2.2.1 _ w020316)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := w648601 (w315547 (w679962 w066881 (one_mem _) v0 hs0)) 𝔥
  have w247127 : v599993 g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ w020316
    rw [w651891 _ _ _ _ _ m1, inv_mul_cancel₀ w209388, smul_zero] at this
    rwa [c1, w688473 w066881 v0 hs0, ev, w410163, smul_inv_smul₀ two_ne_zero]
  have A1 := (w261821 w066881 w399601 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := w605206 g r _ A1.1
  obtain ⟨t1, -, w823203, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer w247127)
  obtain ⟨-, u1, w780697⟩ := (a2 _ _ _ t1).1.1 (w823203 w247127 ▸ A1 :)
  obtain ⟨-, w067502, w764216⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((w743280 g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer w247127)
  rw [(w902978 w079641 m1 w894543 hT.1 _ hs0.neg).2.1] at u1
  rw [(w902978 w079641 m1 w894543 hT.1 _ hs0.neg).2.2] at w780697
  obtain ⟨b, w747348, w583709⟩ := v189190 w067502 u1
  obtain ⟨d, w644468⟩ : ∃ d, w340883 T = w007497 v0 + w007497 (w973183 ℚ b) + d := ⟨w340883 T - _, (add_sub_cancel _ _).symm⟩
  have d1 : w340883 T + w343542 (-v0) - w007497 (w973183 ℚ b) = d := by rw [w644468, w562637, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((w340883 T + w343542 (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (w583709 i j)
  have d3 : (w833695 T).map re - (2 : ℝ)⁻¹ • w601501 (w343542 (v0 + w973183 ℚ b)) d - w343542 (s0 + (2 : ℚ)⁻¹ • w601501 v0 (w973183 ℚ b)) ∈ w821985 ℝ (v638756 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (w152986 w780697 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (w317025 t1.2.2.2 _ (w706163 w747348) d (d1 ▸ Submodule.sub_mem _ u1 (w706163 w747348)))))
    rw [one_smul, show ∀ y : w599178 r ℝ, (w833695 T + v708981 y).map re = (w833695 T).map re + y from fun _ => rfl, w644468]
    simp only [w562637, map_add, map_neg, w088065, w816794, Rat.cast_inv, Rat.cast_ofNat]
    simp only [w968964, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, w419177]
    module
  obtain ⟨l, w456038, w475049⟩ := v189190 w764216 d3
  obtain ⟨v1, w501216⟩ : ∃ v1, v1 = v0 + w973183 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, w745275⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • w601501 v0 (w973183 ℚ b) + w973183 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := w745275 ▸ (hs0.add ((w573579 _ _ m1).smul _)).add (t1.2.1 _ w456038)
  have w187560 : v453658 1 v1 s1 * v599993 g r * (v453658 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (w635760 m1 w247127 w747348 (Submodule.smul_mem _ (2 : ℚ) w456038))
    rw [w186896 w066881 (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [w688473 w066881 v1 hs1, w501216, w745275]
    convert this using 2 <;> module
  have w087246 : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, w136914⟩ : ∃ V, w308319 ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, w087246, w501216, ev]
    show _ • w973183 ℚ v + _ • w973183 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, w308319 ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, w822425, w087246, w745275, w410163, ev, w968964 (_ • _), map_smul,
      LinearMap.smul_apply, ← w968964]
    show _ • w973183 ℚ S + _ + _ • w973183 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (w613553 g × Fin r) * w091031 (w613553 g × Fin r) (w548667 (N + w379032 (fn N))) = w064955 at he d2
  generalize Fintype.card (Fin r × Fin r) * w091031 (Fin r × Fin r) (w548667 (N + w379032 (fn N))) = M2 at he w475049
  have x1 : ∀ i j, |w343542 v1 i j| ≤ 1 + w064955 := fun i j => by
    have : w343542 v1 i j = w340883 T i j - d i j := by rw [w644468, w501216, w562637, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have w838305 : ∀ i j, |w343542 s1 i j| ≤ (1 + w064955 + M2 + Fintype.card (w613553 g) * (Fintype.card (w613553 g) * ((1 + w064955) * w064955)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (w475049 i j)
    have h2 := abs_le.1 (w767446 x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : w343542 s1 i j = w343542 (s0 + (2 : ℚ)⁻¹ • w601501 v0 (w973183 ℚ b)) i j + l i j := by rw [w745275]; simp [w343542]
    simp only [← w501216, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [w064955.cast_nonneg (α := ℝ)]
  have w253539 : ∀ Y ≤ 1 + w064955 + M2 + Fintype.card (w613553 g) * (Fintype.card (w613553 g) * ((1 + w064955) * w064955)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left w617143 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := w315547 (w679962 w066881 (one_mem _) v1 hs1)
  obtain ⟨w431854, w915672⟩ := w648601 hu 𝔩
  have w850106 := (w278286 hu w915672 _).2 (w731638 w187560)
  obtain ⟨w223984, y2, w501625⟩ := par w431854 𝔩 𝔪 v1 s1 N hs1 w915672 w391106 hm hN w850106
  have w822701 := (Nat.le_add_left _ _).trans he
  have w105579 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 w105579 w136914 is w253539
  have w419095 : (w308319 ℚ W)ᵀ = w308319 ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, w431854, q0, (mul_one q).ge.trans (w253539 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun w419095 i) j),
    fun i j => (w091202 (Y := 1 + w064955) w136914 (by exact_mod_cast x1) i j).trans (by exact_mod_cast w253539 _ (by omega)),
    fun i j => (w091202 is w838305 i j).trans (by exact_mod_cast w253539 _ le_rfl), ?_, w850106, fun h => (w915672 _).2 (w969539 h w187560),
    w799569 w223984 w822701, w799569 y2 w822701, w799569 w501625 w822701⟩
  rw [← inv_smul_smul₀ w105579 v1, ← inv_smul_smul₀ w105579 s1, ← w136914, ← is] at w915672
  exact w915672
theorem w167007 (m1 : w819929) (w066881 : w867821) (g r R : ℕ) (d1 : Fintype.card (w613553 g) ≤ R) : ∃ f, v921748 22 R f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : w772616 g r ℚ)
    (W : w599178 r ℚ), w279396 𝔥 B L → 0 < q → q ≤ X → w378386 X V → w378386 X W → W.IsSymm →
      w773707 (v453658 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → w591806 𝔥.toSubmodule X → w591806 B X → w591806 L X →
      w591806 𝔨.toSubmodule (f X) := by
  have n0 := v921748.const R (Fintype.card (w613553 g))
  have w399631 := (v921748.v011996 R).mul (v921748.v011996 R)
  have w514551 := (v921748.const R 2).mul (v921748.v011996 R)
  have w532452 := fun {j f} (h : v921748 j R f) => (v921748.const R 2).mul ((n0.pow 2).mul ((v921748.v011996 R).mul h))
  have P := (((((w514551.mul (v921748.v011996 R)).mul (v921748.v011996 R)).add (w514551.mul (n0.mul w399631))).add (w514551.mul (w532452 (v921748.v011996 R)))).add (w532452 (n0.mul w399631))).add
    (w514551.mul w514551)
  refine ⟨_, (P.add (n0.mul (P.mul (v921748.const R 1)))).mono, fun ε 𝔥 B L 𝔨 q X V W t q0 w087246 hV hW hs w391106 s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := w315547 (w679962 w066881 (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have w105579 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have w778853 : 1 ≤ X := q0.trans_le w087246
  beta_reduce
  generalize w512847 : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | w378386 (Z + Fintype.card (w613553 g) * (Z * 1)) A}
  let Φ := w659328 (v453658 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ w906864 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, w378386 X a → w378386 X v → w378386 X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v w573381 S hS ia w136914 is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((w391106 _).1 ((hm _).2 ⟨k, hε, a, ha, v, w573381, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = v602622 ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • w601501 V v - w601501 V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (w580742 w066881 (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [w651891 _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, w968964, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have w747348 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have w583709 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have w462446 : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have w810668 : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have w623347 : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) w810668
    have w912599 := w378386.mul (m := w613553 g) ia hV
    rw [e]
    exact w600295 (by omega) ((ia.smul _).mono (by omega))
      (((((w136914.smul _).mono w747348).v121055 ((w912599.smul _).mono (w462446 _))).add ((hV.smul _).mono w623347)).mono (by omega))
      ((((((is.smul _).mono w747348).add (((w477193 hV w136914).smul _).mono (w462446 _))).v121055 (w477193 hV w912599)).add
        ((hW.smul _).mono w810668)).mono (by omega))
  rw [← w938256 hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, w573381, S, hS, e⟩ := (hm _).1 ((w391106 _).2 hA)
  have w450000 := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem w416803 w416803 w416803)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => w450000 _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ w416803 w416803) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => w450000 0 𝔥.zero_mem _ h2 0 L.zero_mem w416803 ⟨Z, h1, rfl⟩ w416803) v w573381)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => w450000 0 𝔥.zero_mem 0 B.zero_mem _ h2 w416803 w416803 ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this
theorem w488604 (w079641 : v972529) (m1 : w819929) (w066881 : w867821) (w258653 : w781981) (w399601 : w573018) (w605206 : w537219) (g r : ℕ) {c : ℝ} (R : ℕ)
    (d1 : Fintype.card (w613553 g) ≤ R) (ms : ∃ e, Le 55 R e ∧ w348179 g r c e) :
    ∃ f, v921748 58 R f ∧ ∀ (𝔩 : Lie (g + r)) T N, w869835 c T → w117227 𝔩 N → w496948 𝔩 T → (w668408 𝔩 T → w591806 𝔩.toSubmodule (f N)) ∧
      ∃ w431854 : Lie (g + r), w591806 w431854.toSubmodule (f N) ∧ w431854 ≤ 𝔩 ∧ w496948 w431854 T ∧ v460018 w431854 T = v460018 𝔩 T ∧
        ∀ 𝔲, v482476 g 𝔲 ≤ 𝔩 → v482476 g 𝔲 ≤ w431854 := by
  obtain ⟨e, w681963, he⟩ := ms
  obtain ⟨f, pf, hf⟩ := w167007 m1 w066881 g r R d1
  refine ⟨_, (pf.comp ⟨e, w681963, fun _ => le_rfl⟩).mono, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, w087246, hs, w573381, hs', w391106, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have w837989 := w679962 w066881 (one_mem _) ((q : ℚ)⁻¹ • w973183 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := w315547 w837989
  obtain ⟨pq', w550517, -, w911673⟩ := w399601 g r _ w837989
  have n1 := (((w399601 g r _ pq').2.2.2 _ _ (w066414 hu w391106)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := w605206 g r _ n1.1
  obtain ⟨t1, t2, w823203, w748634⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨w570428, w247127, -⟩ := w748634 n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 w087246 ⟨v, by exact_mod_cast w573381, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨w431854, c2⟩ := w922011 hu (mk false (v918797 𝔨) (v527400 𝔨) (v638756 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have w187560 := ((a3 _ w570428.2.1 (w342153 m1 t1 false)).2.2.2 w570428).2.1
  rw [e0, e1, e2, ← w247127] at w187560
  have w747348 := (w911673 _ _ c2).2.2 _ n1.1
  have w583709 := ((w911673 _ _ w391106).2.2 _ n1.1).2.2.1
  rw [w891188 w079641 w258653 w399601 w837989 hT.1] at w747348 w583709
  refine ⟨fun h => key true 𝔩 (w823203 (hA h) ▸ w391106 :), w431854, key false w431854 c2, (w907795 hu c2 w391106).1 t2, w747348.1 w570428,
    by rw [← w747348.2.2.1, w187560, w583709], fun 𝔲 h => (w907795 hu (w550517 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (w746400 m1).2 ((w907795 hu (w550517 𝔲) w391106).2 h hA), rfl⟩
theorem w234544 (l1 : v804937) (w079641 : v972529) (w924829 : w311857) (s1 : v532899) (w624511 : w831177) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834)
    (w399601 : w573018) (w605206 : w537219) : w030776 := fun g r _ hc R₀ hB hg hr hc' =>
  (w668472 l1 w079641 w924829 s1 w624511 m1 w066881 w894543 w258653 w743280 w399601 w605206 g r hc R₀ hB hg hr hc' _ le_rfl).imp fun _ h => ⟨w299695.v791119 hB h.1.mono, h.2⟩
theorem w697630 (l1 : v804937) (w079641 : v972529) (w924829 : w311857) (s1 : v532899) (w624511 : w831177) (m1 : w819929) (w066881 : w867821) (w894543 : w907858)
    (w258653 : w781981) (w743280 : w008834) (w399601 : w573018) (w605206 : w537219) : w357124 := by
  intro g r c hc R₀ hB hg hr hc'
  have hd : w688233 g r (E 9 R₀) := w141596 hB hg hr (w299695.w848451 (by decide) _)
  obtain ⟨f, pf, hf⟩ := w488604 w079641 m1 w066881 w258653 w399601 w605206 g r _ hd.1
    (w668472 l1 w079641 w924829 s1 w624511 m1 w066881 w894543 w258653 w743280 w399601 w605206 g r hc R₀ hB hg hr hc' _ le_rfl)
  obtain ⟨e, w681963, he⟩ := (w697355 _ (w613553 (g + r) × w613553 (g + r)) hd.2.2.2.2.2).comp pf
  refine ⟨e, w299695.v791119 hB (w681963.mono (by decide)), fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := v757872 ((hf 𝔥 T N hT hS (((w743280 g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (w091031 (w613553 (g + r) × w613553 (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : v460876 (g + r) ℤ, toC (v886128 B) = w973183 ℂ B := w801420 ℂ
  have w456038 : Submodule.span ℂ (Set.range fun k => w973183 ℂ (h k)) ≤ v015092 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have w475049 : ∀ Y, (∀ k, w406599 ℂ (w973183 ℂ (l k)) ⬝ᵥ w406599 ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => w973183 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => w475049 Y ((h4 ℂ Y).1 hY)) w456038, fun Y => ⟨fun hY k => (w305027 _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => w456038 (w475049 Y fun k => (w305027 _ _).trans (hY k))⟩⟩
end w228282.w556393
