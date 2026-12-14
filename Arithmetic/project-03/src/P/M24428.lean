module
public import P.M33301
public import P.M36901

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField w387988.w897473 w439130.V

namespace w383581

section Val
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem w273828 {g : K} (h : g ∈ z.A) : z.val g = z.φ ⟨g, h⟩ := by
  simp only [v294081.val, h, ↓reduceDIte]

theorem v767216 : z.val 0 = 0 := by
  rw [w273828 z (zero_mem _)]
  exact map_zero z.φ

theorem v511997 : z.val 1 = 1 := by
  rw [w273828 z (one_mem _)]
  exact map_one z.φ

theorem v009364 (n : ℕ) : z.val (n : K) = n := by
  rw [w273828 z (natCast_mem _ n)]
  exact map_natCast z.φ n

theorem v854966 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [w273828 z (add_mem ha hb), w273828 z ha, w273828 z hb]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem v939105 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [w273828 z (mul_mem ha hb), w273828 z ha, w273828 z hb]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem v855644 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [w273828 z (pow_mem ha n), w273828 z ha]
  exact map_pow z.φ ⟨a, ha⟩ n

theorem v422543 {g : K} (hg : g ∈ z.A) (hi : g⁻¹ ∈ z.A) (h0 : g ≠ 0) : z.val g ≠ 0 := by
  intro h
  have := v939105 z hg hi
  rw [mul_inv_cancel₀ h0, v511997, h, zero_mul] at this
  exact one_ne_zero this

theorem v132512 {S : Subsemiring K} {x : K} (hx : x ∈ S) (p : K[X]) (hp : ∀ i, p.coeff i ∈ S) : p.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hp i) (pow_mem hx i)

end Val

section w216952
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] (D : Derivation k K K)
  (D' : Derivation ℤ F F) (z : v294081 K F) (s : F)

def w316019 (g : K) : F := D' (z.val g) - z.val (D g) * s

def w570515 : Subsemiring K where
  carrier := {g | g ∈ z.A ∧ D g ∈ z.A}
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  one_mem' := ⟨one_mem _, by rw [Derivation.map_one_eq_zero]; exact zero_mem _⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩

variable {D D' z s}

theorem w403317 : w316019 D D' z s 0 = 0 := by
  simp only [w316019, map_zero, v767216, zero_mul, sub_zero]

theorem w096994 : w316019 D D' z s 1 = 0 := by
  simp only [w316019, Derivation.map_one_eq_zero, v511997, v767216, zero_mul, sub_zero]

theorem w551969 {a b : K} (ha : a ∈ w570515 D z) (hb : b ∈ w570515 D z) :
    w316019 D D' z s (a + b) = w316019 D D' z s a + w316019 D D' z s b := by
  simp only [w316019]
  rw [v854966 z ha.1 hb.1, map_add, map_add, v854966 z ha.2 hb.2]
  ring

theorem w594848 {a b : K} (ha : a ∈ w570515 D z) (hb : b ∈ w570515 D z) :
    w316019 D D' z s (a * b) = z.val a * w316019 D D' z s b + z.val b * w316019 D D' z s a := by
  simp only [w316019]
  rw [v939105 z ha.1 hb.1]
  simp only [Derivation.leibniz, smul_eq_mul]
  rw [v854966 z (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2), v939105 z ha.1 hb.2, v939105 z hb.1 ha.2]
  ring

variable (D D' z s) in
def flat : Subsemiring K where
  carrier := {g | g ∈ w570515 D z ∧ w316019 D D' z s g = 0}
  zero_mem' := ⟨zero_mem _, w403317⟩
  one_mem' := ⟨one_mem _, w096994⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [w551969 ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [w594848 ha.1 hb.1, ha.2, hb.2, mul_zero, mul_zero, add_zero]⟩

theorem w575391 {y : K} (hy : y ∈ w570515 D z) (n : ℕ) :
    w316019 D D' z s (y ^ (n + 1)) = (n + 1) * z.val y ^ n * w316019 D D' z s y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, w594848 (pow_mem hy _) hy, ih, v855644 z hy.1]
    push_cast
    ring

theorem w810932 {y : K} (hy : y ∈ w570515 D z) (p : K[X]) (hp : ∀ i, p.coeff i ∈ flat D D' z s) :
    p.eval y ∈ w570515 D z ∧ (derivative p).eval y ∈ z.A ∧
      w316019 D D' z s (p.eval y) = z.val ((derivative p).eval y) * w316019 D D' z s y := by
  rw [p.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ (fun q : K[X] => q.eval y ∈ w570515 D z ∧ (derivative q).eval y ∈ z.A ∧
      w316019 D D' z s (q.eval y) = z.val ((derivative q).eval y) * w316019 D D' z s y) ?_ ?_ ?_
  · rintro q r ⟨hq, hq', w146431⟩ ⟨hr, hr', hrd⟩
    simp only [eval_add, derivative_add]
    refine ⟨add_mem hq hr, add_mem hq' hr', ?_⟩
    rw [w551969 hq hr, w146431, hrd, v854966 z hq' hr', add_mul]
  · refine ⟨by rw [eval_zero]; exact zero_mem _, by rw [derivative_zero, eval_zero]; exact zero_mem _, ?_⟩
    rw [eval_zero, derivative_zero, eval_zero, w403317, v767216, zero_mul]
  · intro i _
    have ha := hp i
    simp only [eval_mul, eval_C, eval_pow, eval_X, derivative_C_mul_X_pow]
    refine ⟨mul_mem ha.1 (pow_mem hy i), mul_mem (mul_mem ha.1.1 (natCast_mem _ i)) (pow_mem hy.1 _), ?_⟩
    rw [w594848 ha.1 (pow_mem hy i), ha.2, mul_zero, add_zero]
    cases i with
    | zero => simp [w096994, v767216]
    | succ m =>
      rw [w575391 hy m, v939105 z (mul_mem ha.1.1 (natCast_mem _ _)) (pow_mem hy.1 _),
        v939105 z ha.1.1 (natCast_mem _ _), v009364, v855644 z hy.1, Nat.add_sub_cancel]
      push_cast
      ring

end w216952

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w021680 (t y : K) : k[X][X] →+* K := eval₂RingHom (aeval t).toRingHom y

theorem w993745 (t y : K) (P : k[X][X]) : w021680 t y P = (P.map (aeval t).toRingHom).eval y := by
  rw [eval_map]
  rfl

theorem w414194 [CharZero k] {G : k[X][X]} {t y : K} (hM : w387988.w897473.w887255 G t y) :
    w021680 t y (derivative G) ≠ 0 := by
  have key : ∀ P : k[X][X], aeval y (P.map (aeval (AdjoinSimple.gen k t)).toRingHom) = w021680 t y P := by
    intro P
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => P.eval₂ f y) (RingHom.ext fun p => w283985.w227307 t p)
  have h := (w283985.v649186 hM).aeval_derivative_ne_zero (x := y) (by rw [key]; exact hM.root)
  rwa [derivative_map, key] at h

def w000383 (t y : K) : IntermediateField k K where
  carrier := {g | ∃ P Q : k[X][X], w021680 t y Q ≠ 0 ∧ g = w021680 t y P / w021680 t y Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' c := ⟨C (C c), 1, by simp, by simp [w021680]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    by_cases hP : w021680 t y P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, inv_div _ _⟩

theorem w137020 {G : k[X][X]} {t y : K} (hM : w387988.w897473.w887255 G t y) (g : K) :
    ∃ P Q : k[X][X], w021680 t y Q ≠ 0 ∧ g = w021680 t y P / w021680 t y Q := by
  have hle : k⟮t, y⟯ ≤ w000383 t y := by
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ⟨C X, 1, by simp, by simp [w021680]⟩
    · exact ⟨X, 1, by simp, by simp [w021680]⟩
  have hg : g ∈ k⟮t, y⟯ := by
    rw [hM.adjoin_eq]
    trivial
  exact hle hg

open Classical in
def w270035 (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).coeffs

open Classical in
theorem w654774 (P : k[X][X]) (i j : ℕ) (h : (P.coeff i).coeff j ≠ 0) :
    (P.coeff i).coeff j ∈ w270035 P := by
  refine Finset.mem_biUnion.mpr ⟨i, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

end Model

end w383581

open w383581 in
theorem w760351 : w383581 := by
  intro hP k K _ _ _ _ G t y D hM Γ
  classical
  choose P Q hQ hPQ using w137020 hM
  obtain ⟨Γ', w994983⟩ : ∃ Γ' : Finset K, Γ' = ({t, y, D y, (w021680 t y (derivative G))⁻¹} : Finset K) ∪ Γ ∪
      Γ.image (fun g => (w021680 t y (Q g))⁻¹) ∪ Γ.image (fun g => D (w021680 t y (Q g))⁻¹) := ⟨_, rfl⟩
  obtain ⟨w719322, w107990⟩ : ∃ w719322 : Finset k, w719322 = w270035 G ∪ Γ.biUnion (fun g => w270035 (P g) ∪ w270035 (Q g)) :=
    ⟨_, rfl⟩
  obtain ⟨Γ₀, B, hsub, hB, hBc, w424931⟩ := hP k K G t y hM Γ' w719322
  refine ⟨Γ₀, B, hB, hBc, fun F _ z₀ hz₀ t' y' hG hBt => ?_⟩
  obtain ⟨z, hz, w257393, ht, hy⟩ := w424931 F z₀ hz₀ t' y' hG hBt
  have hA : ∀ x ∈ Γ', x ∈ z.A := hz.1
  have w623877 : ∀ x ∈ ({t, y, D y, (w021680 t y (derivative G))⁻¹} : Finset K), x ∈ z.A := fun x hx =>
    hA x (by rw [w994983]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have w716933 : ∀ g ∈ Γ, g ∈ z.A := fun g hg =>
    hA g (by rw [w994983]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg)))
  refine ⟨z, ⟨w716933, hz.2⟩, w257393, ht, hy, fun D' w378312 hD' g hg => ?_⟩
  have hconst : ∀ c ∈ w719322, algebraMap k K c ∈ flat D D' z (D' t') := by
    intro c hc
    obtain ⟨w970366, w144612⟩ := w257393 c (hz₀.1 c (hsub hc))
    refine ⟨⟨w970366, by rw [Derivation.map_algebraMap]; exact zero_mem _⟩, ?_⟩
    simp only [w316019, Derivation.map_algebraMap, v767216, zero_mul, sub_zero, w144612, hD']
  have hcoeff : ∀ R : k[X][X], w270035 R ⊆ w719322 → ∀ i j,
      algebraMap k K ((R.coeff i).coeff j) ∈ flat D D' z (D' t') := by
    intro R hR i j
    by_cases h0 : (R.coeff i).coeff j = 0
    · rw [h0, map_zero]
      exact zero_mem _
    · exact hconst _ (hR (w654774 R i j h0))
  have htf : t ∈ flat D D' z (D' t') := by
    refine ⟨⟨w623877 t (by simp), by rw [w378312]; exact one_mem _⟩, ?_⟩
    simp only [w316019, w378312, v511997, one_mul, ht, sub_self]
  have hcf : ∀ R : k[X][X], w270035 R ⊆ w719322 → ∀ i, aeval t (R.coeff i) ∈ flat D D' z (D' t') := by
    intro R hR i
    rw [aeval_def, ← eval_map]
    exact v132512 htf _ fun j => by rw [coeff_map]; exact hcoeff R hR i j
  have w568790 : w270035 G ⊆ w719322 := by
    rw [w107990]
    exact Finset.subset_union_left
  have hyw : y ∈ w570515 D z := ⟨w623877 y (by simp), w623877 (D y) (by simp)⟩
  obtain ⟨-, w779249, w799057⟩ := w810932 hyw (G.map (aeval t).toRingHom)
    (fun i => by rw [coeff_map]; exact hcf G w568790 i)
  rw [derivative_map, ← w993745] at w779249 w799057
  rw [← w993745, show w021680 t y G = 0 from hM.root, w403317] at w799057
  have w713276 := v422543 z w779249 (w623877 _ (by simp)) (w414194 hM)
  have hyf : y ∈ flat D D' z (D' t') := ⟨hyw, (mul_eq_zero.mp w799057.symm).resolve_left w713276⟩
  have w107972 : ∀ R : k[X][X], w270035 R ⊆ w719322 → w021680 t y R ∈ flat D D' z (D' t') := by
    intro R hR
    rw [w993745]
    exact v132512 hyf _ fun i => by rw [coeff_map]; exact hcf R hR i
  have hPc : w270035 (P g) ⊆ w719322 := fun c hc => by
    rw [w107990]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_left _ hc⟩)
  have w894379 : w270035 (Q g) ⊆ w719322 := fun c hc => by
    rw [w107990]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_right _ hc⟩)
  have hQf := w107972 _ w894379
  have hinv : (w021680 t y (Q g))⁻¹ ∈ w570515 D z := by
    refine ⟨hA _ ?_, hA _ ?_⟩ <;> rw [w994983]
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
  have w184692 := w594848 (D' := D') (s := D' t') hQf.1 hinv
  rw [mul_inv_cancel₀ (hQ g), w096994, hQf.2, mul_zero, add_zero] at w184692
  have w755566 : (w021680 t y (Q g))⁻¹ ∈ flat D D' z (D' t') :=
    ⟨hinv, (mul_eq_zero.mp w184692.symm).resolve_left (v422543 z hQf.1.1 hinv.1 (hQ g))⟩
  have hgf : g ∈ flat D D' z (D' t') := by
    rw [hPQ g, div_eq_mul_inv]
    exact mul_mem (w107972 _ hPc) w755566
  exact sub_eq_zero.mp hgf.2

end w439130.w843312
