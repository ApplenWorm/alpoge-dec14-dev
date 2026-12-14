import P.M72512
import P.M62833
import P.M24978
import P.M53921

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)

namespace w636311

section Eval
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {n : ℕ}

theorem w201548 {R R' : Type} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
    (φ : R →ₐ[K] R') (z : w300491 p ι R) (Q : v129527 K fun _ : ι => n) :
    φ (ev K (fun _ : ι => n) z Q) =
      ev K (fun _ : ι => n) (fun l => WittVector.map φ.toRingHom (z l)) Q := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

omit [Fact p.Prime] in
theorem w480998 {R : Type} [CommRing R] [Algebra K R] {z z' : w300491 p ι R}
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) (Q : v129527 K fun _ : ι => n) :
    ev K (fun _ : ι => n) z Q = ev K (fun _ : ι => n) z' Q := by
  have e : (fun v : v973332 fun _ : ι => n => (z v.1.1).coeff v.1.2) =
      fun v => (z' v.1.1).coeff v.1.2 := funext fun v => h _ _ v.2
  simp only [ev, e]
end Eval

section w579263
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w763967 {R : Type} [CommRing R] {a b : WittVector p R} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨j, hj⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

theorem w039605 {R R' α : Type} [CommRing R] [CommRing R']
    (f : WittVector p R →+* WittVector p R') {z z' : α → WittVector p R'}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p R)) :
    WittVector.truncate n (eval₂ f z P) = WittVector.truncate n (eval₂ f z' P) := by
  rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext l
  exact h l
end w579263

section Grading
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ}

omit [Fact p.Prime] in
theorem w598268 {κ : Type} (I J : v174850 fun _ : κ => m + 1) :
    index p m Γ (I + J) = index p m Γ I + index p m Γ J := by
  simp only [index, map_add]

variable (p m Γ) in
def w051582 (L : ℕ) (S κ : Type) [CommRing S] : Ideal (v129527 S fun _ : κ => m + 1) where
  carrier := {f | ∀ I, index p m Γ I < L → f.coeff I = 0}
  add_mem' := by
    intro f g hf hg I hI
    simp [hf I hI, hg I hI]
  zero_mem' := by
    intro I _
    simp
  smul_mem' := by
    classical
    intro c f hf I hI
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun w842588 hij => ?_
    have hle : index p m Γ w842588.2 ≤ index p m Γ I := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [← hij, w598268]
      omega
    rw [hf _ (lt_of_le_of_lt hle hI), mul_zero]

omit [Fact p.Prime] in
theorem w560287 {L : ℕ} {S κ : Type} [CommRing S] {f : v129527 S fun _ : κ => m + 1} :
    f ∈ w051582 p m Γ L S κ ↔ ∀ I, index p m Γ I < L → f.coeff I = 0 :=
  Iff.rfl

def w619721 (K R : Type) [Field K] [AddCommGroup R] [Module K R] (n : ℤ) : Submodule K R :=
  if 0 ≤ n then ⊤ else ⊥

variable {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

theorem w574209 {x : S} {n : ℤ} : x ∈ w619721 K S n ↔ (n < 0 → x = 0) := by
  by_cases h : 0 ≤ n
  · simp [w619721, h, not_lt.2 h]
  · simp [w619721, h, lt_of_not_ge h]

omit [Fact p.Prime] in
theorem w002050 : Monotone (w619721 K S) ∧ (1 : S) ∈ w619721 K S 0 ∧
    ∀ a b, w619721 K S a * w619721 K S b ≤ w619721 K S (a + b) := by
  refine ⟨fun a b hab => ?_, by simp [w619721], fun a b => ?_⟩
  · unfold w619721
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  · unfold w619721
    split_ifs <;> simp_all [Submodule.bot_mul, Submodule.mul_bot]; omega

def w148758 (p m Γ : ℕ) {κ : Type} (v : v973332 fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

omit [Fact p.Prime] in
theorem w468639 (I : v174850 fun _ : κ => m + 1) :
    Finsupp.weight (w148758 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, w148758, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rfl

variable (p m Γ K) in
def w334318 (γ : ℤ) (a : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    w619721 K S (Finsupp.weight (w148758 p m Γ) I - p ^ j * (γ - 2 * j))

theorem w219713 (γ : ℤ) : w334318 p m Γ K γ
    (0 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

omit [Fact p.Prime] in
theorem w334318.mono {γ γ' : ℤ} (h : γ' ≤ γ) {a : WittVector p (v129527 S fun _ : κ => m + 1)}
    (ha : w334318 p m Γ K γ a) : w334318 p m Γ K γ' a := by
  intro j hj I
  have := ha j hj I
  rw [w574209] at this ⊢
  intro hn
  refine this ?_
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [Fact p.Prime] in
theorem w170705 (I : v174850 fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight (w148758 p m Γ) I := by
  rw [w468639]
  exact Int.natCast_nonneg _

theorem w765979 (s : WittVector p S) :
    w334318 p m Γ K 0 (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) s) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff, coeff_C, w574209]
  intro hn
  split_ifs with hI
  · subst hI
    exfalso
    have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    simp only [map_zero] at hn
    nlinarith
  · rfl

theorem w678836 : w334318 p m Γ K 0 (1 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  simpa using w765979 (p := p) (m := m) (Γ := Γ) (K := K) (κ := κ) (1 : WittVector p S)

omit [Fact p.Prime] in
theorem w846076 (a : κ) : w334318 p m Γ K Γ (w317477 p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [w317477, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  rw [w574209]
  intro hn
  split_ifs with hI
  · exfalso
    subst hI
    have hw : Finsupp.weight (w148758 p m Γ)
        (Finsupp.single (⟨(a, j), Nat.lt_succ_of_le hj⟩ : v973332 fun _ : κ => m + 1) 1) =
        w148758 p m Γ (⟨(a, j), Nat.lt_succ_of_le hj⟩ : v973332 fun _ : κ => m + 1) := by
      rw [Finsupp.weight_apply]
      exact (Finsupp.sum_single_index (by simp)).trans (one_smul ℕ _)
    rw [hw] at hn
    simp only [w148758] at hn
    have h0 : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
    have h1 : (Γ : ℤ) - 2 * j ≤ ((Γ - 2 * j : ℕ) : ℤ) := by omega
    push_cast at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]
  · rfl
end Grading

section w910826
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

theorem w481459 (hSub : v697191) :
    (∀ γ (a b : WittVector p (v129527 S fun _ : κ => m + 1)), w334318 p m Γ K γ a →
      w334318 p m Γ K γ b → w334318 p m Γ K γ (a + b)) ∧
    ∀ γ γ' (a b : WittVector p (v129527 S fun _ : κ => m + 1)), w334318 p m Γ K γ a →
      w334318 p m Γ K γ' b → w334318 p m Γ K (γ + γ') (a * b) := by
  obtain ⟨hmono, h1, hmul⟩ := w002050 (K := K) (S := S)
  obtain ⟨w081924, w728137, -⟩ := hSub p m K S κ (w619721 K S) (w148758 p m Γ) hmono h1 hmul
  exact ⟨fun γ a b ha hb => (w081924 γ a b ha hb).1, w728137⟩

theorem w387416 (hSub : v697191) {α : Type} (s : Finset α)
    (f : α → WittVector p (v129527 S fun _ : κ => m + 1)) (γ : ℤ)
    (h : ∀ i ∈ s, w334318 p m Γ K γ (f i)) : w334318 p m Γ K γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w219713 γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w481459 hSub).1 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w690904 (hSub : v697191) {α : Type} (s : Finset α)
    (f : α → WittVector p (v129527 S fun _ : κ => m + 1)) (γ : α → ℤ)
    (h : ∀ i ∈ s, w334318 p m Γ K (γ i) (f i)) :
    w334318 p m Γ K (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w678836 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (w481459 hSub).2 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w649375 (hSub : v697191) {γ : ℤ} {a : WittVector p (v129527 S fun _ : κ => m + 1)}
    (ha : w334318 p m Γ K γ a) (n : ℕ) : w334318 p m Γ K (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using w678836 (p := p) (m := m) (Γ := Γ) (K := K) (S := S) (κ := κ)
  | succ n ih =>
    rw [pow_succ]
    have := (w481459 hSub).2 _ _ _ _ ih ha
    convert this using 1
    push_cast
    ring

theorem w619759 (hSub : v697191) {α : Type}
    (z : α → WittVector p (v129527 S fun _ : κ => m + 1)) (hz : ∀ l, w334318 p m Γ K Γ (z l))
    (P : MvPolynomial α (WittVector p S)) (D : ℕ) (hP : ∀ e ∈ P.support, D ≤ e.degree) :
    w334318 p m Γ K (D * Γ) (eval₂ (WittVector.map C) z P) := by
  classical
  rw [eval₂_eq]
  refine w387416 hSub _ _ _ fun e he => ?_
  have w220495 := (w481459 hSub).2 _ _ _ _ (w765979 (P.coeff e))
    (w690904 hSub e.support (fun i => z i ^ e i) _ fun i _ =>
        w649375 hSub (hz i) (e i))
  refine w220495.mono ?_
  have w795580 : (D : ℤ) ≤ ∑ i ∈ e.support, (e i : ℤ) := by
    have := hP e he
    rw [Finsupp.degree_apply] at this
    exact_mod_cast this
  rw [zero_add, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right w795580 (Int.natCast_nonneg Γ)

theorem w031270 (hSub : v697191) {σ ν : Type} [Fintype κ]
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (l : σ ⊕ ν) :
    w334318 p m Γ K Γ (w356242 p m v l) := by
  refine w387416 hSub _ _ _ fun a _ => ?_
  simpa using (w481459 hSub).2 _ _ _ _ (w765979 (v l a)) (w846076 a)
end w910826

end w636311

open w636311 in
theorem w300740 : w636311 := by
  intro _ hSub p _ m Γ θ k d K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v w I hΓ hk _ _ hg hI
  classical
  obtain ⟨r, hr⟩ : ∃ r : σ ⊕ ν → WittVector p (v129527 S fun _ : κ => m + 1), ∀ l, r l =
      eval₂ (WittVector.map C) (w356242 p m v) (aeval (w149587 p ρ x) (g l) - X l) :=
    ⟨_, fun _ => rfl⟩
  have hgy : ∀ l, eval₂ (WittVector.map C) (w161160 p m ρ x v) (g l) =
      w356242 p m v l + r l := by
    intro l
    have e := eval₂Hom_bind₁ (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1))
      (w356242 p m v) (w149587 p ρ x) (g l)
    simp only [coe_eval₂Hom, ← aeval_eq_bind₁] at e
    rw [hr, eval₂_sub, eval₂_X, e]
    show _ = _ + (eval₂ _ (w161160 p m ρ x v) (g l) - _)
    abel
  have w422802 : ∀ l, ∀ j < m + 1, (r l).coeff j ∈ w051582 p m Γ ((θ + 1) * p ^ m) S κ := by
    intro l j hj
    rw [w560287]
    intro I' hI'
    have hH := w619759 (m := m) (Γ := Γ) (K := K) hSub (w356242 p m v)
      (fun l => w031270 hSub v l) (aeval (w149587 p ρ x) (g l) - X l)
      ((θ + k + 1) * p ^ m + 1) (fun e he => (hg l).2.2.2 e he)
    have hm := hH j (Nat.lt_succ_iff.1 hj) I'
    rw [w574209, w468639] at hm
    rw [hr]
    refine hm ?_
    have hP : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have w967363 : k ≤ k * p ^ m := Nat.le_mul_of_pos_right _ hP
    have h2 : ((θ + k + 1) * p ^ m + 1) * 2 ≤ ((θ + k + 1) * p ^ m + 1) * Γ :=
      Nat.mul_le_mul_left _ (by omega)
    have h0 := Nat.zero_le (θ * p ^ m)
    have w619423 : (θ + 1) * p ^ m + 2 * m ≤ ((θ + k + 1) * p ^ m + 1) * Γ := by nlinarith
    have hjm : (j : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have w529567 : (((θ + 1) * p ^ m : ℕ) : ℤ) + 2 * m ≤
        (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ := by exact_mod_cast w619423
    have w410011 : (index p m Γ I' : ℤ) < (((θ + 1) * p ^ m : ℕ) : ℤ) := by exact_mod_cast hI'
    have hD : (0 : ℤ) ≤ (((θ + k + 1) * p ^ m + 1 : ℕ) : ℤ) * Γ - 2 * j := by
      have := Int.natCast_nonneg ((θ + 1) * p ^ m)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hpj hD]
  have hB : ev S (fun _ : σ ⊕ ν => m + 1) (w161160 p m ρ x v) (w800910 p m x g Q) =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + (w356242 p m v l + r l))
        Q := by
    set ψ := (ev S (fun _ : σ ⊕ ν => m + 1) (w161160 p m ρ x v)).restrictScalars K
      with hψ
    have w225531 : ∀ s : S, ψ (C s) = C s := fun s => by
      simp [hψ, ev, algebraMap_eq]
    have w357405 : (WittVector.map (p := p) ψ.toRingHom).comp
        (WittVector.map (C : S →+* v129527 S fun _ : σ ⊕ ν => m + 1)) =
          WittVector.map (p := p) (C : S →+* v129527 S fun _ : κ => m + 1) := by
      ext s n
      simp [WittVector.map_coeff, w225531]
    rw [w800910, show (ev S (fun _ : σ ⊕ ν => m + 1) (w161160 p m ρ x v))
      (ev K _ _ Q) = ψ (ev K _ _ Q) from rfl, w201548]
    refine w480998 (fun l j hj => ?_) Q
    have e1 : WittVector.map ψ.toRingHom (WittVector.map C (x l)) =
        WittVector.map (p := p) (C : S →+* v129527 S fun _ : κ => m + 1) (x l) := by
      rw [← RingHom.comp_apply, w357405]
    have e2 : WittVector.truncate (m + 1) (eval₂ (WittVector.map C)
        (fun i => WittVector.map ψ.toRingHom (w317477 p (fun _ : σ ⊕ ν => m + 1) S i)) (g l)) =
        WittVector.truncate (m + 1)
          (eval₂ (WittVector.map C) (w161160 p m ρ x v) (g l)) := by
      refine w039605 _ (fun l' => ?_) _
      rw [w763967]
      intro i hi
      simp only [WittVector.map_coeff, w317477, WittVector.coeff_mk, hi, dite_true, hψ, ev,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars']
      exact aeval_X _ (⟨(l', i), hi⟩ : v973332 fun _ : σ ⊕ ν => m + 1)
    rw [← hgy l]
    refine (w763967 (n := m + 1)).1 ?_ j hj
    rw [map_add, map_add, map_add, coe_eval₂Hom, MvPolynomial.hom_eval₂, w357405, e1, e2]
  have hD : ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) +
      (w356242 p m v l + r l)) Q - w578634 p m x v Q ∈ w051582 p m Γ
          ((θ + 1) * p ^ m) S κ := by
    rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk K, show w578634 p m x v Q =
      ev K (fun _ : σ ⊕ ν => m + 1) (fun l => WittVector.map C (x l) + w356242 p m v l) Q from rfl,
      w201548, w201548]
    refine w480998 (fun l j hj => ?_) Q
    refine (w763967 (n := m + 1)).1 ?_ j hj
    rw [← add_assoc, map_add, map_add (WittVector.truncate (m + 1))]
    have h0 : WittVector.truncate (m + 1)
        (WittVector.map (Ideal.Quotient.mkₐ K
            (w051582 p m Γ ((θ + 1) * p ^ m) S κ)).toRingHom
          (r l)) = WittVector.truncate (m + 1) 0 := by
      rw [w763967]
      intro i hi
      simp [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem.2 (w422802 l i hi)]
    rw [h0, map_zero, add_zero]
  have hc := (w560287.1 hD) I hI
  rw [coeff_sub, sub_eq_zero] at hc
  rw [hB, hc]

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)
open w549697

private theorem w657401 {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : v174850 fun _ : ι => m + 1) :
    ∑ l, w731930 p I l = Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem w176766 {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : v174850 fun _ : κ => m + 1) : 2 * ∑ k, w731930 p I k ≤ index p m Γ I := by
  rw [w657401, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem w873082 : w240619 := by
  intro w862524 hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [w407362 ρ x v A I' I]
  refine w333327 ρ x v A _ _ _ fun d hd => ⟨⟨w299399 hSub hΓ ρ x v A I' I d hd,
    w400680 hSub ρ x v A I' I d hd⟩, w890910 w862524 hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := w299399 hSub hΓ ρ x v A I' I d hd
  have h2 := w400680 hSub ρ x v A I' I d hd
  have h3 := w176766 (p := p) hΓ I
  have h4 := w176766 (p := p) hΓ I'
  rw [w657401] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => w731930 p I a)
  have w911673 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI w911673
  generalize k * p ^ m = C at w911673 ⊢
  omega

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630 w717044)

private lemma w381688 (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : w300491 p κ (w007973 K n ι)) (w666504 : (k : ℝ) < t) :
    w717044 p K n t k r = ⊥ := by
  have h : (w360719 p (fun _ : κ => n) K 1 t ⊓ w271546 p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [w360719, mem_restrictSupport_iff] at h₁
    rw [w271546, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ v957260 p 1 a := h₁ ha
    have e₂ : v957260 p 1 a ≤ k := h₂ ha
    linarith
  rw [w717044, h, Submodule.map_bot]

private lemma w591561 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : w300491 p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((w092630 p K (w317477 p (fun _ : ι => m + 1) K) P).coeff 0) =
      (w092630 p K x P).coeff 0 := by
  let f : w007973 K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (w092630 p K (w317477 p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (w092630 p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, w092630, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, w092630, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, w317477, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem w670852 : w960165 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x w666504 hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [w381688 p (m + 1) _ (by exact_mod_cast w666504), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have w513829 : (w092630 p K (w317477 p (fun _ : σ ⊕ ν => m + 1) K) (v882934 ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := w591561 p m x (v882934 ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ w513829)

end w439130.w078010

end
