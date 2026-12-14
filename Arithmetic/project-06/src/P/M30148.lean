module
public import P.M61427
public import P.M53852
public import P.M39825

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Filter Topology Polynomial
open scoped MatrixGroups Classical

namespace w461327.A
noncomputable section
variable {O : ValuationSubring ℂ} {N : ℕ}

theorem w506504 {q : ℂ[X]} (m : q.Monic) (h : ∀ i, q.coeff i ∈ O) {z : ℂ} (e : q.eval z = 0) : z ∈ O := by
  obtain ⟨r, r1, -, w080042⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap O ℂ) q).2 fun i => ⟨⟨_, h i⟩, rfl⟩) m
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨r, w080042, by rwa [← eval_map, r1]⟩ : IsIntegral O z)
  exact y.2
theorem w103971 {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n ∈ O) : z ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hn] at h

theorem w714672 (P : w196953) : P.u ≠ 0 := fun h => w803799 P.τ (by rw [← P.w739387, h]; simp)
theorem w309507 (P : w196953) : w949631 P.τ = P.c₄ ^ 3 := by
  rw [← w793698.2.2.2.1, w383786, ← P.w739387, w196953.c₄]; ring
theorem w014286 (P : w196953) : w949631 P.τ - 1728 = P.c₆ ^ 2 := by
  have h := P.w739387
  have := w714672 P
  rw [w062041] at h
  rw [w309507, w196953.c₄, w196953.c₆]
  field_simp
  linear_combination (-1728) * h
theorem w121997 (τ : ℍ) : ∃ P : w196953, P.τ = τ :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (w062041 τ) (by norm_num : 0 < 6); ⟨⟨τ, u, h⟩, rfl⟩
def v089970 (g : SL(2, ℤ)) (P : w196953) : w196953 := ⟨g • P.τ, v752461.w071800 g P.τ ^ 2 * P.u, by
  rw [(v752461.w392639 g P.τ).2.2, ← P.w739387]; ring⟩
theorem w260034 (g : SL(2, ℤ)) (P : w196953) : v752461.w071800 g P.τ ≠ 0 := fun h => w714672 (v089970 g P) (by simp [v089970, h])
theorem w208382 (g : SL(2, ℤ)) (P : w196953) : (v089970 g P).c₄ = P.c₄ := by
  have := w260034 g P
  simp only [v089970, w196953.c₄, (v752461.w392639 g P.τ).1]; field_simp
theorem w473306 (g : SL(2, ℤ)) (P : w196953) : (v089970 g P).c₆ = P.c₆ := by
  have := w260034 g P
  simp only [v089970, w196953.c₆, (v752461.w392639 g P.τ).2.1]; field_simp
def w227966 (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) : Fin 2 → ZMod N := v040221 N (g⁻¹).1 *ᵥ a
theorem w574632 (X Y : w935529) : v040221 N (X * Y) = v040221 N X * v040221 N Y := Matrix.map_mul (f := Int.castRingHom (ZMod N))
theorem w162224 (a : Fin 2 → ZMod N) : w227966 1 a = a := by simp [w227966, v040221]
theorem w516939 (g h : SL(2, ℤ)) (a : Fin 2 → ZMod N) : w227966 (g * h) a = w227966 h (w227966 g a) := by
  rw [w227966, _root_.mul_inv_rev]
  exact (congrArg (· *ᵥ a) (w574632 (h⁻¹).1 (g⁻¹).1)).trans (mulVec_mulVec ..).symm
theorem w107572 (g : SL(2, ℤ)) : Function.Injective (w227966 (N := N) g) := fun a b e => by
  simpa only [← w516939, mul_inv_cancel, w162224] using congrArg (w227966 g⁻¹) e
theorem w117234 (g : SL(2, ℤ)) {a : Fin 2 → ZMod N} (h : a ≠ 0) : w227966 g a ≠ 0 :=
  fun e => h (w107572 g (e.trans (mulVec_zero _).symm))
theorem w657151 [Fact (1 < N)] (g : SL(2, ℤ)) (P : w196953) (a : Fin 2 → ZMod N) : (v089970 g P).x N a = P.x N (w227966 g a) := by
  have := w260034 g P
  have e := v752461.w556463 N g (w227966 g a) P.τ
  rw [show g.1.map ((↑) : ℤ → ZMod N) *ᵥ w227966 g a = w227966 g⁻¹ (w227966 g a) by rw [w227966.eq_1 g⁻¹, inv_inv], ← w516939,
    mul_inv_cancel, w162224] at e
  simp only [v089970, w196953.x, e]; field_simp

variable (O N) in
def w599573 [Fact (1 < N)] : Subring (w196953 → ℂ) where
  carrier := {F | ∃ (f : ℍ → ℂ) (A : ℕ) (φ : PowerSeries O), w166815 N A f (φ.map O.subtype) ∧ ∀ P, F P = f P.τ}
  mul_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ * g τ, A + B, φ * ψ, by
    rw [map_mul]; exact a.mul (zero_lt_one.trans Fact.out) c, fun P => by rw [Pi.mul_apply, b, d]⟩
  add_mem' := fun ⟨f, A, φ, a, b⟩ ⟨g, B, ψ, c, d⟩ => ⟨fun τ => f τ + g τ, A + B, .X ^ B * φ + .X ^ A * ψ, by
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X]
    exact (a.w226038 B).add (add_comm B A ▸ c.w226038 A), fun P => by rw [Pi.add_apply, b, d]⟩
  neg_mem' := fun ⟨f, A, φ, a, b⟩ => ⟨fun τ => -1 * f τ, A, -φ, by simpa using a.v305283 (-1), fun P => by simp [b]⟩
  zero_mem' := ⟨0, 0, 0, fun τ => by simp, fun _ => rfl⟩
  one_mem' := ⟨1, 0, 1, fun τ => by
    simpa [PowerSeries.coeff_one] using hasSum_single (f := fun n : ℕ =>
      if n = 0 then Function.Periodic.qParam N τ ^ n else 0) 0 fun n h => if_neg h, fun _ => rfl⟩
variable [Fact (1 < N)]
theorem w687686 {f : ℍ → ℂ} {A : ℕ} {φ : PowerSeries ℂ} (h : w166815 N A f φ) (c : ∀ n, φ.coeff n ∈ O) :
    (fun P : w196953 => f P.τ) ∈ w599573 O N :=
  ⟨f, A, .mk fun n => ⟨_, c n⟩, by convert h; ext n; simp, fun _ => rfl⟩
theorem w728477 {f : ℍ → ℂ} {A : ℕ} {β : ℕ → ℂ} (h : w935909 N A f β) (c : ∀ n, β n ∈ O) :
    (fun P : w196953 => f P.τ) ∈ w599573 O N := w687686 (φ := .mk β) (fun τ => by simpa using h.2 τ) (by simpa using c)
theorem w094127 {c : ℂ} (h : c ∈ O) : (fun _ : w196953 => c) ∈ w599573 O N := by
  obtain ⟨f, A, φ, a, b⟩ := (w599573 O N).one_mem
  exact ⟨fun τ => c * f τ, A, .C ⟨c, h⟩ * φ, by simpa using a.v305283 c, fun P => by simp [← b]⟩
theorem w943734 {F : w196953 → ℂ} (h : F ∈ w599573 O N) (inv : ∀ g P, F (v089970 g P) = F P) :
    ∃ H : O[X], ∀ P, F P = aeval (w949631 P.τ) H := by
  obtain ⟨f, A, φ, a, b⟩ := h
  obtain ⟨H, -, -, e⟩ := w017905 O ⊤ N A (fun n => φ.coeff n) f (zero_lt_one.trans Fact.out)
    (fun g τ => by obtain ⟨P, rfl⟩ := w121997 τ; rw [← b, ← inv g, b]; rfl) (fun _ => trivial) fun τ => by simpa using a τ
  exact ⟨H, fun P => (b P).trans (e _)⟩
def v204373 (P : w196953) : ℂ := (2 * π) ^ 2 / P.u
variable (O N) in
def Hom (k : ℕ) (F : w196953 → ℂ) : Prop := ∃ φ ∈ w599573 O N, F = φ * v204373 ^ k
theorem Hom.mul {k l : ℕ} {F G : w196953 → ℂ} (a : Hom O N k F) (b : Hom O N l G) : Hom O N (k + l) (F * G) := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨ψ, b, rfl⟩ := b
  exact ⟨_, mul_mem a b, by ring⟩
theorem Hom.pow {k : ℕ} {F : w196953 → ℂ} (a : Hom O N k F) (n : ℕ) : Hom O N (k * n) (F ^ n) := by
  obtain ⟨φ, a, rfl⟩ := a
  exact ⟨_, pow_mem a n, by ring⟩
theorem Hom.v078602 {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → w196953 → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) :
    Hom O N k (∑ i ∈ s, F i) := by
  choose! φ a b using h
  exact ⟨_, sum_mem a, by rw [Finset.sum_mul]; exact Finset.sum_congr rfl b⟩
theorem Hom.coeff {ι : Type} {k : ℕ} {s : Finset ι} {F : ι → w196953 → ℂ} (h : ∀ i ∈ s, Hom O N k (F i)) (n : ℕ) :
    Hom O N (k * (s.card - n)) ((∏ i ∈ s, (X + C (F i))).coeff n) := by
  by_cases l : n ≤ s.card
  · rw [Finset.prod_X_add_C_coeff _ _ l]
    refine Hom.v078602 fun t ht => ?_
    obtain ⟨t1, t2⟩ := Finset.mem_powersetCard.1 ht
    choose! φ a b using h
    refine ⟨_, prod_mem fun i hi => a i (t1 hi), ?_⟩
    rw [Finset.prod_congr rfl fun i hi => b i (t1 hi), Finset.prod_mul_distrib, Finset.prod_const, t2, pow_mul]
  · refine ⟨0, zero_mem _, (coeff_eq_zero_of_natDegree_lt ((natDegree_prod_le _ _).trans_lt ?_)).trans (by simp)⟩
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_lt (by simpa using l)
    compute_degree
theorem Hom.w488423 {k : ℕ} {F : w196953 → ℂ} (a : Hom O N (6 * k) F) : F ∈ w599573 O N := by
  obtain ⟨φ, a, rfl⟩ := a
  obtain ⟨d, -, h⟩ := w131095 N (zero_lt_one.trans Fact.out)
  rw [pow_mul]
  refine mul_mem a (pow_mem ?_ k)
  convert w687686 (O := O) h (by simp) using 1
  funext P
  have : (π : ℂ) ≠ 0 := by simp
  rw [Pi.pow_apply, v204373, div_pow, P.w739387, w717956]; field_simp
theorem w869207 : Hom O N 2 w196953.c₄ := by
  obtain ⟨d, h⟩ := w567237 N (zero_lt_one.trans Fact.out)
  exact ⟨_, w687686 h (by simp), funext fun P => by simp only [w196953.c₄, w190058, Pi.mul_apply, Pi.pow_apply, v204373]; ring⟩
theorem w293610 : Hom O N 3 w196953.c₆ := by
  obtain ⟨d, h⟩ := w748881 N (zero_lt_one.trans Fact.out)
  exact ⟨_, w687686 h (by simp), funext fun P => by simp only [w196953.c₆, w491752, Pi.mul_apply, Pi.pow_apply, v204373]; ring⟩
end
end w461327.A
