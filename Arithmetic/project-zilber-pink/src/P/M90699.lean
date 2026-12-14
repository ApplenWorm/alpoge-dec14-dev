import P.M51725
import P.M50531
set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w559729
open Matrix Set w581521.w476069.w473444
open IsNilpotent (exp)
variable {n : ℕ} {K : Type} [Field K] [CharZero K] {A : w103826 n K} {g g' ω ω' ε : w427199 n K} {h s x y : w295602 n K} {c d : Fin n → ℤ}
variable (A) in
def w201609 : Subalgebra K (w427199 n K) := .centralizer K (range A)
theorem w327887 : ω ∈ w201609 A ↔ ∀ x, A x * ω = ω * A x := forall_mem_range
theorem w308977 (w : ω ∈ w201609 A) (x y) : A x *ᵥ ω *ᵥ y = ω *ᵥ A x *ᵥ y := by rw [mulVec_mulVec, w327887.1 w, mulVec_mulVec]
theorem w829584.w112261 (l : w829584 A) (w : ω ∈ w201609 A) (x) : A (ω *ᵥ x) = ω * A x := Matrix.ext_of_mulVec_single fun b => by
  rw [l.alt, w308977 w, ← mulVec_neg, ← l.alt, mulVec_mulVec]
theorem w829584.w155052 (l : w829584 A) (w : ω ∈ w201609 A) (w' : ω' ∈ w201609 A) (x) : ω *ᵥ ω' *ᵥ x = ω' *ᵥ ω *ᵥ x := sub_eq_zero.1 (l.inj (by
  rw [map_sub, l.w112261 w, ← w327887.1 w, l.w112261 w', l.w112261 w', l.w112261 w, mul_assoc, w327887.1 w, sub_self]))
theorem w715779 (e : w833574 K c * g = g * w833574 K c) : g ∈ w943200 K c {0} := fun a b f => by
  have := w536605 e a b
  rw [w833574, diagonal_mul, mul_diagonal] at this
  exact (mul_eq_zero.1 (show ((c a - c b : ℤ) : K) * g a b = 0 by push_cast; linear_combination this)).resolve_left (Int.cast_ne_zero.2 f)
theorem w637413 {k : ℤ} : y ∈ w734571 K c {k} ↔ w833574 K c *ᵥ y = (k : K) • y := ⟨fun a => funext fun b => by
    rw [w833574, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases f : c b = k
    · rw [f]
    · rw [a b f, mul_zero, mul_zero], fun e b f => by
  have := congrFun e b
  rw [w833574, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left fun z => f (Int.cast_injective z)⟩
theorem w725984 (r : w927134 A d) {k : ℤ} (a : y ∈ w734571 K d {k}) (e : k ≠ 0) : IsNilpotent (A y) :=
  e.lt_or_gt.elim (fun c => w957530 (w865053 r fun b f => a b fun z => f (lt_of_eq_of_lt z c))) fun c =>
    w957530 (d := -d) (w865053 (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) fun b f => a b fun z =>
      f (neg_neg_of_pos (lt_of_lt_of_eq c z.symm)))
theorem w829584.v201174 (l : w829584 A) (r : w927134 A c) : ∃ s, A s = w833574 K c := (l.v668078 fun x => by
  rw [w656361 x, w656361, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Matrix.ext fun a b => ?_
  simp only [w833574, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases z : A (Pi.single i 1) a b = 0
  · simp [z]
  · rw [r i a b z]; push_cast; ring).imp fun _ => Eq.symm
abbrev w418446 (B : w427199 n K) : Prop := ⨆ i : ℤ, Module.End.eigenspace B.mulVecLin i = ⊤
theorem w055904 {B : w427199 n K} (e : g * g' = 1) (f : g * w833574 K c = B * g) : w418446 B := eq_top_iff.2 fun v _ => by
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, pi_eq_sum_univ' (g' *ᵥ v), mulVec_sum]
  refine sum_mem fun b _ => Submodule.mem_iSup_of_mem (c b) (Module.End.mem_eigenspace_iff.2 ?_)
  rw [mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, mulVec_smul, w833574, w665387, smul_comm, mulVec_smul]
theorem low {E X Y : w427199 n K} (z : IsNilpotent E) (r1 : E * X = X * E + Y) (r2 : E * Y = Y * E - (2 : K) • E) {v w : w295602 n K} (k i : ℕ)
    (p : 0 < k + i) (a : E *ᵥ v = 0) (b : Y *ᵥ v = -((k : K) • v)) (e : E ^ i *ᵥ w = v) : v = 0 := by
  have : ∀ j : ℕ, ∃ w, E ^ (i + j) *ᵥ w = v := fun j => by
    induction j with
    | zero => exact ⟨w, e⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      have := congrArg (· *ᵥ w) (w176622 r1 r2 (i + j))
      have a' : E ^ (i + j + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
      simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, b] at this
      have q : (i + j + 1 : K) ≠ 0 := by exact_mod_cast (i + j).succ_ne_zero
      have q' : (k + i + j : K) ≠ 0 := by exact_mod_cast (show k + i + j ≠ 0 by omega)
      refine ⟨(-((i + j + 1) * (k + i + j) : K)⁻¹) • X *ᵥ w, ?_⟩
      rw [mulVec_smul, ← add_assoc, this]
      match_scalars; field_simp; ring
  obtain ⟨j, hj⟩ := z
  obtain ⟨w, hw⟩ := this j
  rw [← hw, pow_add, hj, mul_zero, zero_mulVec]
variable (A d) in
def v593690 : AddSubgroup (Fin n → ℤ) where
  carrier := {c | w927134 A c ∧ ∀ a, d a = 0 → c a = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun p q => ⟨fun i a b z => by simp only [Pi.add_apply, p.1 i a b z, q.1 i a b z]; ring, fun a z => by simp [p.2 a z, q.2 a z]⟩
  neg_mem' := fun p => ⟨fun i a b z => by simp only [Pi.neg_apply, p.1 i a b z, neg_add], fun a z => by simp [p.2 a z]⟩
variable (A h) in
def w413139 (s : w295602 n K) : Prop := w418446 (A s) ∧ ∀ b, A h *ᵥ b = 0 → A s *ᵥ b = 0
variable (A d) in
def w654877 (χ : (Fin n → ℤ) → ℤ) : Submodule K (w295602 n K) := ⨅ c ∈ v593690 A d, w734571 K c {χ c}
variable {χ χ' w322584 : (Fin n → ℤ) → ℤ}
theorem w719129 : y ∈ w654877 A d χ ↔ ∀ c ∈ v593690 A d, y ∈ w734571 K c {χ c} := by simp only [w654877, Submodule.mem_iInf]
theorem w497292 (a : x ∈ w654877 A d χ) (b : y ∈ w654877 A d χ') (e : ∀ c ∈ v593690 A d, χ c + χ' c = w322584 c) : A x *ᵥ y ∈ w654877 A d w322584 :=
  w719129.2 fun c p => w769001 (w865053 p.1 (w719129.1 a c p)) (w719129.1 b c p) (by rintro _ rfl _ rfl; exact e c p)
theorem w441731 (a) : (Pi.single a 1 : w295602 n K) ∈ w654877 A d (· a) := w719129.2 fun _ _ => w472070 rfl
theorem w788610 (k : ∀ c ∈ v593690 A d, g ∈ w943200 K c {0}) (b : y ∈ w654877 A d χ) : g *ᵥ y ∈ w654877 A d χ :=
  w719129.2 fun c p => w769001 (k c p) (w719129.1 b c p) (by rintro _ rfl _ rfl; exact zero_add _)
theorem w829584.w166224 (l : w829584 A) (w : ω ∈ w201609 A) (r : w927134 A c) : ω ∈ w943200 K c {0} := let ⟨s, e⟩ := l.v201174 r; w715779 (e ▸ w327887.1 w s)
variable (A) in
def w236054 : Submonoid (w427199 n K) := .closure {g | ∃ z, IsNilpotent (A z) ∧ g = exp (A z)}
theorem w712242 (z : IsNilpotent (A x)) (t : K) : exp (t • A x) ∈ w236054 A := Submonoid.subset_closure ⟨t • x, by
  rw [map_smul]; exact ⟨z.smul t, rfl⟩⟩
theorem w068510 {P : w427199 n K → Prop} (o : P 1) (r : ∀ z, IsNilpotent (A z) → P (exp (A z))) (m : ∀ a b, P a → P b → P (a * b)) (k : g ∈ w236054 A) :
    P g := Submonoid.closure_induction (motive := fun g _ => P g) (by rintro _ ⟨z, a, rfl⟩; exact r z a) o (fun a b _ _ => m a b) k
theorem w454906 (k : g ∈ w236054 A) : ∃ g' ∈ w236054 A, g * g' = 1 := w068510 (P := fun g => ∃ g' ∈ w236054 A, g * g' = 1) ⟨1, one_mem _, one_mul _⟩
  (fun z a => ⟨_, w712242 a (-1), by rw [neg_one_smul, a.exp_mul_exp_neg_self]⟩)
  (fun a b ⟨_, p, q⟩ ⟨_, r, t⟩ => ⟨_, mul_mem r p, by rw [mul_assoc, ← mul_assoc b, t, one_mul, q]⟩) k
theorem w581442 (k : g ∈ w236054 A) (w : ω ∈ w201609 A) : Commute ω g :=
  w068510 (.one_right _) (fun z _ => w449977 (w327887.1 w z).symm) (fun _ _ => .mul_right) k
theorem w829584.v665522 (l : w829584 A) (k : g ∈ w236054 A) : w954675 A g := w068510 (fun x => by simp) (fun _ => l.w354342) (fun _ _ => w954675.mul) k
theorem w954675.v665522 (a : w954675 A g) (e : g * g' = 1) {u} (k : u ∈ w236054 A) : ∃ v ∈ w236054 A, g * u = v * g :=
  w068510 (P := fun u => ∃ v ∈ w236054 A, g * u = v * g) ⟨1, one_mem _, by simp⟩
    (fun z b => ⟨_, Submonoid.subset_closure ⟨_, b.imp fun _ => a.v509967 e, rfl⟩, a.cexp e b⟩)
    (fun _ _ ⟨y, w223984, y2⟩ ⟨z, w617143, w020316⟩ => ⟨y * z, mul_mem w223984 w617143, by rw [← mul_assoc, y2, mul_assoc, w020316, mul_assoc]⟩) k
def v918804 (t : K) (c : Fin n → ℤ) : w427199 n K := diagonal fun a => t ^ c a
theorem w434081 {t : K} (t0 : t ≠ 0) (c c' : Fin n → ℤ) : v918804 t c * v918804 t c' = v918804 t (c + c') := by simp [v918804, zpow_add₀ t0]
theorem w385504 (t : K) : v918804 t (0 : Fin n → ℤ) = 1 := by simp [v918804]
variable (A h d ε) in
structure w467740 : Prop extends w829584 A where
  w779923 : A h = w833574 K d
  w481399 : ε ∈ w201609 A
  idem : ε * ε = ε
  fix : ε *ᵥ h = h
  w397363 : ∀ ω ∈ w201609 A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0
  w883369 : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span K {v | ∃ ω ∈ w201609 A, ∃ s, w413139 A h s ∧ v = ω *ᵥ s}
  w471465 : ∀ s, w413139 A h s → ∃ c, A s = w833574 K c
variable (σ : w467740 A ε h d)
include σ
theorem w467740.w396367 : d ∈ v593690 A d := ⟨σ.tow829584.w726233 σ.w779923, fun _ => id⟩
theorem w467740.v665726 : A h *ᵥ y = 0 ↔ y ∈ w734571 K d {0} := by rw [w637413, σ.w779923, Int.cast_zero, zero_smul]
theorem w467740.v201174 (k : w413139 A h s) : ∃ c ∈ v593690 A d, A s = w833574 K c := by
  obtain ⟨c, e⟩ := σ.w471465 s k
  refine ⟨c, ⟨σ.tow829584.w726233 e, fun a z => ?_⟩, e⟩
  simpa [e, w833574] using congrFun (k.2 (Pi.single a 1) (σ.v665726.2 (w472070 z))) a
theorem w467740.w648733 (k : c ∈ v593690 A d) : ∃ s, w413139 A h s ∧ A s = w833574 K c := by
  obtain ⟨s, e⟩ := σ.tow829584.v201174 k.1
  refine ⟨s, ⟨w055904 (one_mul 1) (by rw [e, one_mul, mul_one]), fun b z => ?_⟩, e⟩
  rw [e, w637413.1 (show b ∈ w734571 K c {0} from fun a f => σ.v665726.1 z a fun y => f (k.2 a y)), Int.cast_zero, zero_smul]
theorem w467740.v874003 (a : y ∈ w654877 A d χ) (e : χ d ≠ 0) : ε *ᵥ y = y := smul_right_injective _ (Int.cast_ne_zero (α := K).2 e) (by
  have := w637413.1 (w719129.1 a d σ.w396367)
  show (χ d : K) • ε *ᵥ y = (χ d : K) • y
  rw [← mulVec_smul, ← this, mulVec_mulVec, ← σ.w779923, ← σ.tow829584.w112261 σ.w481399, σ.fix])
theorem w467740.v089970 (χ) (a : ε *ᵥ x = x) (b : x ∈ w654877 A d 0) : (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ w201609 A, (∀ y ∈ w654877 A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ w654877 A d (-χ), A x *ᵥ y = -(φ *ᵥ y) := by
  refine Submodule.span_induction (p := fun x _ => (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ w201609 A, (∀ y ∈ w654877 A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ w654877 A d (-χ), A x *ᵥ y = -(φ *ᵥ y)) ?_ ⟨by simp, 0, zero_mem _, by simp⟩
    (fun x x' _ _ ⟨p, φ, p1, p2, w042049⟩ ⟨q, ψ, w087246, w105579, w358612⟩ => ⟨fun y z => by rw [map_add, add_mulVec, p y z, q y z, add_zero], _, add_mem p1 w087246,
      fun y z => by rw [map_add, add_mulVec, add_mulVec, p2 y z, w105579 y z], fun y z => by
        rw [map_add, add_mulVec, add_mulVec, w042049 y z, w358612 y z, neg_add]⟩)
    (fun t x _ ⟨p, φ, p1, p2, w042049⟩ => ⟨fun y z => by rw [map_smul, smul_mulVec, p y z, smul_zero], _, Subalgebra.smul_mem _ p1 t,
      fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, p2 y z], fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, w042049 y z, smul_neg]⟩)
    (σ.w883369 x a (σ.v665726.2 (w719129.1 b d σ.w396367)))
  rintro _ ⟨ω, w, s, k, rfl⟩
  obtain ⟨c, p, e⟩ := σ.v201174 k
  simp only [σ.tow829584.w112261 w, ← mulVec_mulVec]
  exact ⟨fun y z => by rw [k.2 y z, mulVec_zero], _, Subalgebra.smul_mem _ w (χ c), fun y z => by
    rw [e, w637413.1 (w719129.1 z c p), mulVec_smul, smul_mulVec], fun y z => by
    rw [e, w637413.1 (w719129.1 z c p), mulVec_smul, smul_mulVec, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem w467740.v485831 (ex : w926680.w507658) {t : K} (t0 : t ≠ 0) {a} (f : d a ≠ 0) : (∀ x ∈ w654877 A d (· a), ∃ φ ∈ w201609 A, x = φ *ᵥ Pi.single a 1) ∧
    ∃ η ∈ v593690 A d, η a = 2 ∧ v918804 t η ∈ w236054 A ∧ ∀ c ∈ v593690 A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b := by
  classical
  have l := σ.tow829584
  have x1 := w441731 (A := A) (d := d) a
  have x0 : (Pi.single a 1 : w295602 n K) ≠ 0 := by simp
  have w733626 := w149752 σ.w396367.1 f
  obtain ⟨y, w223984, y2⟩ : ∃ y ∈ w654877 A d (-(· a)), A (Pi.single a 1) *ᵥ A (Pi.single a 1) *ᵥ y = -((2 : K) • (Pi.single a 1 : w295602 n K)) := by
    obtain ⟨z, hz⟩ := l.v728589 w733626
    refine ⟨-((2 : K) • (v777704 K fun b => ∀ c ∈ v593690 A d, c b = -c a) *ᵥ z), neg_mem (Submodule.smul_mem _ _ (w719129.2 fun c p b q => ?_)), ?_⟩
    · rw [v777704, mulVec_diagonal, if_neg fun r => q (r c p), zero_mul]
    have : A (Pi.single a 1) * A (Pi.single a 1) * (v777704 K fun b => ∀ c ∈ v593690 A d, c b = -c a) = (v777704 K fun b => ∀ c ∈ v593690 A d, c b = c a) * (A (Pi.single a 1) * A (Pi.single a 1)) :=
      Matrix.ext fun s r => by
        rw [v777704, v777704, mul_diagonal, diagonal_mul, mul_comm]
        by_cases z : (A (Pi.single a 1) * A (Pi.single a 1)) s r = 0
        · rw [z, mul_zero, mul_zero]
        refine congrArg (· * _) (if_congr (forall₂_congr fun c p => ?_) rfl rfl)
        have : c s - c r = c a + c a := by_contra fun q => z (w047662 (S'' := {c a + c a}) (w865053 p.1 (w472070 (S := {c a}) rfl))
          (w865053 p.1 (w472070 (S := {c a}) rfl)) (by rintro _ rfl _ rfl; rfl) s r q)
        omega
    rw [mulVec_neg, mulVec_neg, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, this, ← mulVec_mulVec, ← mulVec_mulVec, hz, v777704, w665387,
      if_pos fun _ _ => rfl, one_smul]
  generalize (Pi.single a 1 : w295602 n K) = x at *
  have ny := w725984 σ.w396367.1 (w719129.1 w223984 d σ.w396367) (neg_ne_zero.2 f)
  have w445233 := σ.v874003 w223984 (neg_ne_zero.2 f)
  have w575353 := l.w059037 x y
  have r1 := l.alt y x
  obtain ⟨p0, φ, p1, p2, w042049⟩ := σ.v089970 (· a) (x := A x *ᵥ y) (by rw [← w308977 σ.w481399, w445233]) (w497292 x1 w223984 fun _ _ => add_neg_cancel _)
  have tr := l.v308409 x y
  generalize A x *ᵥ y = H at *
  have hx : A H *ᵥ x = (2 : K) • x := by rw [l.alt, y2, neg_neg]
  have w182631 : ∀ v, ε *ᵥ v = v → φ *ᵥ v = (2 : K) • v := fun v e => by
    have := congrArg (· *ᵥ v) (σ.w397363 (φ - (2 : K) • 1) (sub_mem p1 (Subalgebra.smul_mem _ (one_mem _) _)) x (σ.v874003 x1 f) x0 (by
      rw [sub_mulVec, ← p2 x x1, hx, smul_mulVec, one_mulVec, sub_self]))
    simpa only [← mulVec_mulVec, e, sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec, sub_eq_zero] using this
  have hy : A H *ᵥ y = -((2 : K) • y) := by rw [w042049 y w223984, w182631 y w445233]
  have r2 : A H * A y - A y * A H = -((2 : K) • A y) := by rw [← l.w059037, hy, map_neg, map_smul]
  obtain ⟨w087246, w105579⟩ := (ex K n _ _ _ w733626 ny w575353.symm).2 (by rw [← l.w059037, hx, map_smul]) r2
  obtain ⟨η, e1, e2⟩ := σ.v201174 ⟨w087246, p0⟩
  have w287158 : ∀ c ∈ v593690 A d, w833574 K c *ᵥ x = (c a : K) • x := fun c p => w637413.1 (w719129.1 x1 c p)
  have w694113 : η a = 2 := Int.cast_injective (α := K) (smul_left_injective K x0 (((w287158 η e1).symm.trans (e2 ▸ hx)).trans (by simp)))
  refine ⟨fun x' w247127 => ?_, η, e1, w694113, ?_, ?_⟩
  · obtain ⟨-, ψ, s1, -, w624511⟩ := σ.v089970 (· a) (x := A y *ᵥ x') (by rw [← w308977 σ.w481399, σ.v874003 w247127 f]) (w497292 w223984 w247127 fun _ _ => neg_add_cancel _)
    have w187560 := add_mem w247127 (Submodule.smul_mem _ (2 : K)⁻¹ (w788610 (fun c p => l.w166224 s1 p.1) x1))
    have lw := @low n K _ _ (A y) (A x) (-A H) ny (by rw [w575353]; abel) (by rw [mul_neg, neg_mul]; linear_combination (norm := abel1) r2)
    have z := lw (w := x' + (2 : K)⁻¹ • ψ *ᵥ x) 0 1 one_pos (by
      rw [l.alt, mulVec_add, mulVec_smul, w308977 s1, r1, map_add, map_smul, l.w112261 s1, map_neg, add_mulVec, w624511 y w223984, smul_mulVec,
        ← mulVec_mulVec, neg_mulVec, hy, neg_neg, mulVec_smul, inv_smul_smul₀ two_ne_zero, neg_add_cancel, neg_zero]) (by
      rw [neg_mulVec, p0 _ (σ.v665726.2 (w719129.1 (w497292 (w322584 := 0) w223984 w187560 fun _ _ => neg_add_cancel _) d σ.w396367)), Nat.cast_zero, zero_smul])
      (congrArg (· *ᵥ _) (pow_one _))
    have := lw 2 0 two_pos z (by rw [neg_mulVec, p2 _ w187560, w182631 _ (σ.v874003 w187560 f), Nat.cast_ofNat]) (by rw [pow_zero, one_mulVec])
    exact ⟨_, neg_mem (Subalgebra.smul_mem _ s1 (2 : K)⁻¹), by rw [neg_mulVec, smul_mulVec]; exact eq_neg_of_add_eq_zero_left this⟩
  · have m := w712242 w733626 (-1)
    have m' := w712242 ny 1
    rw [neg_one_smul] at m
    rw [one_smul] at m'
    convert mul_mem (mul_mem (mul_mem (w712242 w733626 t) (w712242 ny (-t⁻¹))) (w712242 w733626 t)) (mul_mem (mul_mem m m') m) using 1
    exact Matrix.ext_of_mulVec_single fun b => (w665387 _ _).trans (w105579 t (η b) _ t0 (by rw [e2, w833574, w665387])).symm
  have k : ∀ c ∈ v593690 A d, ((∑ b, η b * c b : ℤ) : K) = c a * (A y * A x).trace := fun c p => by
    obtain ⟨s, -, e⟩ := σ.w648733 p
    have := tr s
    rw [l.alt x, e, e2, w287158 c p, map_neg, map_smul, mul_neg, trace_neg, neg_neg, mul_smul_comm, trace_smul, w833574, w833574, diagonal_mul_diagonal,
      trace_diagonal] at this
    push_cast; exact this
  exact fun c p => Int.cast_injective (α := K) (by rw [Int.cast_mul, Int.cast_mul, k c p, k η e1, w694113]; ring)
omit σ in
theorem v189190 (D : AddSubgroup (Fin n → ℤ)) (η : Fin n → Fin n → ℤ) (m : ∀ a, η a ∈ D)
    (f : ∀ c ∈ D, ∀ a, 2 * ∑ b, η a b * c b = c a * ∑ b, η a b * η a b ∧ (∑ b, η a b * η a b = 0 → c a = 0)) (N : ℕ) :
    ∃ C : ℤ, ∀ c ∈ D, ∃ k : Fin n → ℤ, N ≠ 0 → ∀ b, -C ≤ c b - N * (2 * (∑ a, k a • η a) b) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun b => ∑ a, 2 * N * |η a b|
  refine ⟨C, fun c p => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℚ, ∀ a, r a * (∑ b, η a b * η a b : ℤ) = c a := ⟨fun a => c a / (∑ b, η a b * η a b : ℤ), fun a =>
    div_mul_cancel_of_imp fun z => Int.cast_eq_zero.2 ((f c p a).2 (Int.cast_eq_zero.1 z))⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → ℚ, ∀ b, δ b = c b - ∑ a, 2 * r a * η a b := ⟨_, fun _ => rfl⟩
  have o : ∀ e : Fin n → ℚ, ∑ b, δ b * e b = ∑ b, c b * e b - ∑ a, r a * (2 * ∑ b, η a b * e b) := fun e => by
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_left_comm]
  have w802905 : ∀ e ∈ D, ∑ b, (e b : ℚ) * δ b = 0 := fun e q => by
    rw [Finset.sum_congr rfl fun b _ => mul_comm _ (δ b), o, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrArg (Int.cast : ℤ → ℚ) (f e q a).1
    have t := hr a
    push_cast at this t
    rw [this, ← t]; ring
  have w538570 := o δ
  simp only [w802905 c p, w802905 _ (m _), mul_zero, Finset.sum_const_zero, sub_zero] at w538570
  refine ⟨fun a => ⌊r a / N⌋, fun w314287 b => (neg_le_neg (hC b)).trans ((Int.cast_le (R := ℚ)).1 ?_)⟩
  have w966260 : (0 : ℚ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero w314287)
  have e := hδ b
  rw [(Finset.sum_mul_self_eq_zero_iff _ _).1 w538570 b (Finset.mem_univ b), eq_comm, sub_eq_zero] at e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := (le_div_iff₀ w966260).1 (Int.floor_le (r a / N))
  have h2 := (div_lt_iff₀ w966260).1 (Int.lt_floor_add_one (r a / N))
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_le_iff_add_nonneg.1 (neg_abs_le (η a b : ℚ))), mul_nonneg (sub_nonneg.2 h2.le) (abs_nonneg (η a b : ℚ))]

end w581521.w209888.w559729
