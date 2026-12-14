import P.M45589
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w593714 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def v246913 (x : ℂ) : ℝ := w958879 ![1, x]
section
variable (h0 : v019152) (k : w870640) [NumberField k] {x y : ℂ}
include h0
theorem w554253 (x : k) : v246913 x = Height.logHeight₁ x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![1, x], 1, one_ne_zero, Function.ne_iff.2 ⟨0, by simp⟩,
    fun i => by fin_cases i <;> simp, by
      rw [Height.logHeight_swap, Height.logHeight₁_eq_logHeight,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1
theorem w436419 (hx : x ∈ k) : 0 ≤ v246913 x :=
  (w554253 h0 k ⟨x, hx⟩).symm ▸ div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem w713040 (hx : x ∈ k) (hy : y ∈ k) : v246913 (x * y) ≤ v246913 x + v246913 y := by
  rw [w554253 h0 k ⟨x, hx⟩, w554253 h0 k ⟨y, hy⟩, ← add_div]
  rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : k) : ℂ) from rfl, w554253 h0 k]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)
theorem w912336 (hx : x ∈ k) (n : ℤ) : v246913 (x ^ n) = n.natAbs * v246913 x := by
  rw [w554253 h0 k ⟨x, hx⟩, ← mul_div_assoc, ← Height.logHeight₁_zpow, ← w554253 h0 k]
  exact congrArg v246913 (map_zpow₀ (algebraMap k ℂ) ⟨x, hx⟩ n).symm
theorem w938261 (hx : x ∈ k) {n : ℤ} (n0 : n ≠ 0) : v246913 x ≤ v246913 (x ^ n) := by
  rw [w912336 h0 k hx]
  exact le_mul_of_one_le_left (w436419 h0 k hx) (Nat.one_le_cast.2 (Int.natAbs_pos.2 n0))
variable {k} {κ : Type} [Fintype κ]
theorem w711638 (y : κ → k) : ht y = ∑ i, v246913 (y i) := by simp only [ht, w554253 h0 k, Finset.sum_div]
theorem w929707 (y : κ → k) (i : κ) : v246913 (y i) ≤ ht y :=
  w711638 h0 y ▸ Finset.single_le_sum (f := fun i => v246913 (y i)) (fun j _ => w436419 h0 k (y j).2) (Finset.mem_univ i)
end

theorem v852754 {a : ℤ} (a0 : a ≠ 0) (b : ℂ) : ∃ S : Finset ℂ, S.card ≤ a.natAbs ∧ ∀ x, x ^ a = b → x ∈ S := by
  have key : ∀ (n : ℕ) (b : ℂ), 0 < n → ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ x, x ^ n = b → x ∈ S := fun n b h =>
    ⟨(Polynomial.nthRoots n b).toFinset, (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n b),
      fun x e => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots h).2 e)⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simpa using key n b (by omega)
  · simpa [inv_eq_iff_eq_inv] using key n b⁻¹ (by omega)
theorem w782765 (k : w870640) [FiniteDimensional ℚ k] {a : ℤ} (a0 : a ≠ 0) {x : ℂ} (h : x ^ a ∈ k) : ∃ K : w870640,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * a.natAbs ∧ x ∈ K := by
  classical
  obtain ⟨S, c, m⟩ := v852754 a0 (x ^ a)
  obtain ⟨K, a, b, d, e⟩ := v414535 k Unit (fun _ => x) (S.image fun y _ => y) fun σ hσ =>
    Finset.mem_image_of_mem (fun y (_ : Unit) => y) (m _ (by rw [← map_zpow₀, hσ _ h]))
  exact ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans c)), e ()⟩
theorem w958366 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem w228187 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by rw [ex, ex, ← exp_int_mul]; congr 1; ring
theorem w714227 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem w287139 : ex 0 = 1 := by simp [ex]
theorem w809604 {x : ℂ} (h : x ≠ 0) : ∃ w, ex w = x :=
  ⟨log x / (2 * Real.pi * I), by rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log h]⟩

def w685159 {R : Type} [CommRing R] (f : w892880 r → R) : w599178 r R := of fun i j =>
  if i = j then 2 * f ⟨(i, i), le_rfl⟩ else f ⟨(min i j, max i j), min_le_max⟩ - f ⟨(i, i), le_rfl⟩ - f ⟨(j, j), le_rfl⟩
theorem w454217 {R : Type} [CommRing R] (f : w892880 r → R) : (w685159 f).IsSymm := IsSymm.ext fun i j => by
  by_cases e : i = j
  · rw [e]
  · simp only [w685159, of_apply, if_neg e, if_neg (Ne.symm e), min_comm j, max_comm j]; ring
theorem w364409 {R : Type} [CommRing R] (f : w892880 r → R) (m : w892880 r) :
    (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : R) else 0) ⬝ᵥ w685159 f *ᵥ (fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0) =
      2 * f m := by
  obtain ⟨⟨i, j⟩, h⟩ := m
  rcases eq_or_ne i j with rfl | w842588
  · have e : (fun k => if k = i ∨ k = i then (1 : R) else 0) = Pi.single i 1 := by ext k; simp [Pi.single_apply]
    simp only [e, single_dotProduct, mulVec_single_one, col_apply, one_mul]
    simp [w685159]
  have e : (fun k => if k = i ∨ k = j then (1 : R) else 0) = Pi.single i 1 + Pi.single j 1 := by
    ext k
    by_cases a : k = i
    · subst a; simp [w842588]
    · by_cases b : k = j
      · subst b; simp [a]
      · simp [a, b]
  simp only [e, mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, col_apply, Pi.add_apply]
  simp [w685159, w842588, w842588.symm, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h]
  ring
def w443216 (S : w300491 r) (o : w570889 r) : ℂ := (fun j => (v821038 o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (v821038 o j : ℂ)
theorem w633832 (c : ℂ) (S : w300491 r) (o : w570889 r) : w443216 (c • S) o = c * w443216 S o := by simp [w443216, smul_mulVec]
theorem w282966 (S : w300491 r) : w443216 S none = 0 := by simp [w443216, v821038, dotProduct]
theorem w858587 (f : w892880 r → ℂ) (m : w892880 r) : w443216 (w685159 f) (some m) = 2 * f m := by
  rw [← w364409]; simp only [w443216, v821038, Option.elim, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one, Rat.cast_zero]

section
variable (E : Ext)
include E
theorem w811916 (M : ℕ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm) (k : w247873 g r M) :
    co M (T + v394629 g S) k = co M T k * ex (w443216 S k.1 / 2) := by
  obtain ⟨m, e1, e2, w694113, -⟩ := shift E hT hS
  rw [(((E.b.2.1 g r).1 _ m).2.2.2 M k).1, (((E.b.2.1 g r).1 _ hT).2.2.2 M k).1, e1, e2, w694113, mul_assoc, ← w958366,
    ← add_div, add_mulVec, dotProduct_add]
  rfl
theorem w061898 {𝔲 𝔳 : Sub r} (h : 𝔲 ≤ 𝔳) : v482476 g 𝔲 ≤ v482476 g 𝔳 := fun _ x =>
  ((w933283 E).1 x).elim fun S s => (w933283 E).2 ⟨S, h s.1, s.2⟩
theorem w202625 {𝔳 : Sub r} (h : w886607 𝔳) : w146726 id (v482476 g 𝔳) ∧ ∀ N, w591806 𝔳 N → w591806 (v482476 g 𝔳).toSubmodule N := by
  have t : w279396 (⊥ : Lie 0) (⊥ : Submodule ℚ (w228282.w772616 0 r ℚ)) 𝔳 := ⟨fun _ _ => Subsingleton.elim _ _, h,
    fun _ _ _ _ => Subsingleton.elim _ _, fun v _ w _ => by rw [Subsingleton.elim v w, w601501, sub_self]; exact zero_mem _⟩
  have i : Function.Injective (Fin.elim0 : Fin 0 → Fin g) := fun a => a.elim0
  have e : v482476 g 𝔳 = w860810 (ih r Fin.elim0) (mk false ⊥ ⊥ 𝔳) := LieSubalgebra.ext _ _ fun A => by
    simp [w933283 E, w651348 (w510709 i), w048193 E t, w865639, w972818]
  rw [e]
  exact ⟨w440148 E t i fun _ b => b.elim0, fun N s => w635354 (w510709 i) (w070587 E ⟨t, bot_le, bot_le, s⟩)⟩
theorem w625678 {𝔲 𝔳 : Sub r} (hu : w886607 𝔲) {T T₁ : w300491 (g + r)} (hT : T ∈ w982834 g r) (le : v482476 g 𝔳 ≤ w240665 𝔲 T)
    (h : T₁ ∈ w228282.v460018 (v482476 g 𝔳) T) : w240665 (𝔲 ⊔ 𝔳) T₁ ≤ w240665 𝔲 T := by
  refine sup_le (((E.w222759.2.2.2.2.1 g r).2.2 T₁ h.1).2.1 _ ?_) fun x y => ?_
  · simpa using add_mem (w819045 le h.2) (((E.w222759.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1.2.2
  · obtain ⟨_, s0, rfl⟩ := (w933283 E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    simpa [w240665, w659188 _ _ _ _ _ _ _ _ E.w222759.1] using add_mem ((le_sup_right : v482476 g 𝔲 ≤ w240665 𝔲 T) ((w933283 E).2 ⟨S, s, rfl⟩) :
      _ ∈ w240665 𝔲 T) (le ((w933283 E).2 ⟨S', s', rfl⟩))
theorem w320906 {𝔳 : Sub r} (h : w886607 𝔳) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {A : v460876 (g + r) ℂ}
    (x : w779923 T - A ∈ w228282.v015092 (v482476 g 𝔳)) : ∃ X ∈ w982834 g r, w779923 X = A := by
  obtain ⟨S, s, e⟩ := (w980790 E).1 (neg_mem x)
  obtain ⟨X, a, b⟩ := w809121 E hT (w173464 h s)
  exact ⟨X, a, by rw [b, ← e]; abel⟩
theorem w828759 (w021248 : w363719) {𝔲 𝔳 : Sub r} (hu : w886607 𝔲) (w573381 : w886607 𝔳) {N : ℕ} (s : w591806 𝔳 N) {T T' T₁ T₁' : w300491 (g + r)}
    (hT : T ∈ w982834 g r) (hT' : T' ∈ w982834 g r) (le : v482476 g 𝔳 ≤ w240665 𝔲 T') (h : T₁ ∈ w228282.v460018 (v482476 g 𝔳) T)
    (h' : T₁' ∈ w228282.v460018 (v482476 g 𝔳) T') {Y : ℝ} (nb : w775760 (𝔲 ⊔ 𝔳) Y T₁ T₁') : w775760 𝔲 (N + Y) T T' := by
  obtain ⟨𝔞, N₀, hN, ad, sz, fib⟩ := nb
  obtain ⟨nil, sp⟩ := w202625 E (g := g) w573381
  have gb : ∀ {X X' : w300491 (g + r)}, X ∈ w982834 g r → X' ∈ w982834 g r →
      w228578 X X' ∈ w982834 _ _ ∧ w779923 (w228578 X X') = w496204 (w779923 X) (w779923 X') := fun x y =>
    ⟨((w021248 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((w021248 _ r _ r).1 _ _).2.2 (((w021248 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, w729349⟩ := w193539 Function.injective_id nil nil ad.2.1 (w622667 sz (Nat.le_add_left N₀ N))
    (sp _ (w799569 s (Nat.le_add_right N N₀))) (sp _ (w799569 s (Nat.le_add_right N N₀)))
  simp only [w273046, w785275] at w729349
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb hT hT').1, par, (gb hT hT').2 ▸ (w729349 _ _).2
    ⟨_, _, (gb h.1 h'.1).2 ▸ ad.2.2, by simpa using neg_mem h.2, by simpa using neg_mem h'.2⟩⟩, z,
    fun U ⟨mU, hU⟩ W w487940 w653472 => ⟨w487940, ?_⟩⟩
  obtain ⟨A', A, hA, n', n⟩ := (w729349 _ _).1 ((gb mU w487940).2 ▸ w653472.2.2)
  obtain ⟨X', x', rfl⟩ := w320906 E w573381 mU n'
  obtain ⟨X, x, rfl⟩ := w320906 E w573381 w487940 n
  have := (fib X' ⟨x', by
    convert sub_mem (w819045 (w061898 E le_sup_left) hU) (w819045 (w061898 E le_sup_right) (add_mem n' h.2)) using 1
    abel⟩ X x ⟨(gb x' x).1, ad.2.1, (gb x' x).2 ▸ hA⟩).2
  convert add_mem (w819045 (w625678 E hu hT' le h') this) (w819045 le (add_mem n h'.2)) using 1
  abel
theorem w208559 {𝔲 𝔳 : Sub r} (hu : w886607 𝔲) (le : 𝔳 ≤ 𝔲) {N B : ℕ} (s : w591806 𝔳 N) {T T₁ : w300491 (g + r)}
    (hT : T ∈ w982834 g r) (h : T₁ ∈ w228282.v460018 (v482476 g 𝔳) T) (i : w903345 𝔲 B T₁) : w903345 𝔲 (N + B) T := by
  obtain ⟨𝔫, w831843, sub, w131407, sz⟩ := i
  have w573381 : w886607 𝔳 := fun S x => hu S (le x)
  obtain ⟨nil, sp⟩ := w202625 E (g := g) w573381
  obtain ⟨𝔮, par, z, w729349⟩ := v208596 Function.injective_id nil w831843.2.1 (w622667 sz (Nat.le_add_left B N))
    (sp _ (w799569 s (Nat.le_add_right N B)))
  simp only [w273046, w785275] at w729349
  have w079641 : v482476 g 𝔳 ≤ w240665 𝔲 T := (w061898 E le).trans le_sup_right
  have ad : ∀ {𝔩 : Lie (g + r)} {X}, w228282.w496948 𝔩 X → ∀ a ∈ w228282.v015092 𝔩, w779923 X * a - a * w779923 X ∈ w228282.v015092 𝔩 := fun x a y =>
    w122610 (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) _ x.2.2 y
  refine ⟨𝔮, ⟨hT, par, fun A x => ?_⟩, fun X x => ⟨x.1, ?_⟩, fun x => w131407 fun X y => ⟨y.1, ?_⟩, z⟩
  · obtain ⟨a, y, n⟩ := (w729349 _).1 (w382815 x)
    refine (w729349 _).2 ⟨_, ad w831843 a y, ?_⟩
    have b := w593714 (w543863 Function.injective_id nil w831843.2.1) a ((w737639 (w510709 Function.injective_id)).2
      ⟨a, y, by rw [w273046, w785275]⟩) _ h.2
    convert add_mem (ad (((E.w222759.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔳 w573381).2.1 _ n) b using 1
    noncomm_ring
  · obtain ⟨a, y, n⟩ := (w729349 _).1 x.2
    obtain ⟨X₁, x₁, e⟩ := w320906 E w573381 x.1 (A := w779923 T₁ + a) (by convert sub_mem n h.2 using 1; abel)
    have := (sub ⟨x₁, by simpa [e] using y⟩).2
    rw [e, add_sub_cancel_left, ← sup_eq_left.2 le] at this
    simpa using add_mem (w819045 (w625678 E hu hT w079641 h) this) (w819045 w079641 n)
  · have := (x ⟨y.1, (w729349 _).2 ⟨_, y.2, by simpa using h.2⟩⟩).2
    simpa using sub_mem this (w819045 (w061898 E le) h.2)
theorem w674301 {𝔲 : Sub r} {Γ : Subgroup (w467740 (g + r))} (hΓ : ∀ γ ∈ Γ, w419489 γ) {T T' T₁ T₁' : w300491 (g + r)}
    (hT' : T' ∈ w982834 g r) (h : T₁ ∈ w228282.v460018 (v482476 g 𝔲) T) (h' : T₁' ∈ w228282.v460018 (v482476 g 𝔲) T')
    (o : T₁' ∈ w059429 Γ (w228282.v460018 (v482476 g 𝔲) T₁)) : T' ∈ w059429 Γ (w228282.v460018 (v482476 g 𝔲) T) := by
  obtain ⟨γ, hγ, X, x, rfl⟩ := o
  obtain ⟨-, a, -, b⟩ := E.w222759.2.2.2.2.2.1 g r _ ((E.w222759.2.1 g r).2.2.1 γ (hΓ γ hγ)).1
  have : T' ∈ w228282.v460018 (v482476 g 𝔲) (v089970 γ.1 X) := ⟨hT', by simpa using neg_mem h'.2⟩
  rw [(E.fr.hL2 _).1, ← ((b _ _ (a 𝔲)).2.2 X x.1).2.2.1] at this
  obtain ⟨X', x', rfl⟩ := this
  exact ⟨γ, hγ, X', ⟨x'.1, by simpa using add_mem (add_mem x'.2 x.2) h.2⟩, ((E.fr.hL2 _).1 _ _).symm⟩
end
end w228282.w580425
