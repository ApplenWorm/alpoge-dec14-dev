import P.M41489
import P.M56709
import P.M15703
import P.M40629
import P.M43795
set_option autoImplicit false

namespace w858682.P
end w858682.P
namespace w438756.P
open w858682 w858682.P
variable [v139598]
open MvPolynomial hiding funext
open w955610 E291425 w740347 w456828 w439130.V.w618655 w456828.C.w193593 Finset
noncomputable section
attribute [local irreducible] w456828.w731930
variable {A B : Type} {M e : ℕ}
theorem w353784 [CommRing A] [CommRing B] (φ : A →+* B) (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) :
    φ (w001209 c x) = w001209 (fun μ => φ (c μ)) fun l => φ (x l) := by
  simp only [w001209, map_sum, map_mul, apply_ite φ, map_prod, map_pow, map_zero]
theorem w927671 [Field A] [CommRing B] [Algebra A B] (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → B) :
    aeval x (C.w676138 c) = w001209 (fun μ => algebraMap A B (c μ)) x := by
  simp only [C.w676138, w001209, w901613.w544947, map_sum, map_smul, Algebra.smul_def, apply_ite (aeval x), map_prod, map_pow, map_zero, aeval_X,
    map_mul, AlgHom.commutes]
theorem w957142 [Field A] (c : (Fin (M + 1) → Fin (e + 1)) → A) : (C.w676138 c).IsHomogeneous e :=
  (homogeneousSubmodule _ A e).sum_mem fun μ _ => (homogeneousSubmodule _ A e).smul_mem _ (w901613.w622490 μ)
theorem w546770 [Field A] (O : ValuationSubring A) {c : (Fin (M + 1) → Fin (e + 1)) → A} (h : ∀ μ, c μ ∈ O) (x : Fin (M + 1) → A) :
    O.valuation (w001209 c x) ≤ w874281 O x ^ e := O.valuation.map_sum_le fun μ _ => by
  rw [map_mul]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h μ))).trans ?_
  split_ifs with q
  · rw [map_prod]
    exact (prod_le_prod fun l _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (w816080.w277953 O x l) _)).trans_eq
      ((prod_pow_eq_pow_sum _ _ _).trans (congrArg _ q))
  · exact (map_zero _).trans_le zero_le
theorem w754381 [Field A] {ι : Type} [Fintype ι] [Nonempty ι] (O : ValuationSubring A) (x : ι → A) : ∃ i, w874281 O x = O.valuation (x i) :=
  (exists_mem_eq_sup univ univ_nonempty fun i => O.valuation (x i)).imp fun _ h => h.2

section
variable {σ τ τ' : Type} [Fintype τ] [Fintype τ'] {j m : ℕ} {P Q : MvPolynomial σ ℤ}
def w654880 (j m : ℕ) (P : MvPolynomial σ ℤ) : Prop := v992012 (T j m) P
theorem w490915 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a + b ≤ T (j + 1) m := w560616 1 j ((Le.v570375 p).add (Le.v570375 q))
theorem v274435 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a * b ≤ T (j + 1) m := w560616 1 j ((Le.v570375 p).mul (Le.v570375 q))
theorem w224864 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a ^ b ≤ T (j + 2) m := w560616 2 j ((Le.v570375 p).pow (Le.v570375 q))
theorem v356603 {a : ℕ} (h : a ≤ m + 65536 := by omega) : a ≤ T j m := h.trans (w765902 j _)
theorem w654880.up {i : ℕ} (p : w654880 j m P) (h : j ≤ i := by omega) : w654880 i m P := w180293 (w459084 h le_rfl) p
theorem w122501 (i : σ) : w654880 j m (X i) := w180293 v356603 (w727740 i)
theorem w160612 : w654880 j m (1 : MvPolynomial σ ℤ) := w180293 zero_le w313180
theorem w654880.mul (p : w654880 j m P) (q : w654880 j m Q) : w654880 (j + 1) m (P * Q) := w180293 (w490915 le_rfl le_rfl) (w528888 p q)
theorem w654880.v121055 (p : w654880 j m P) (q : w654880 j m Q) : w654880 (j + 1) m (P - Q) := w180293 (w490915 le_rfl v356603) (w670820 p q)
theorem w654880.pow (p : w654880 j m P) {n : ℕ} (h : n ≤ T j m) : w654880 (j + 1) m (P ^ n) := w180293 (v274435 h le_rfl) (w590029 p n)
theorem w137100 {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, w654880 j m (f i)) : w654880 (j + 1) m (∑ i, f i) :=
  w180293 (w490915 le_rfl h) (w863732 p).1
theorem w662275 {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, w654880 j m (f i)) : w654880 (j + 1) m (∏ i, f i) :=
  w180293 (v274435 h le_rfl) (w863732 p).2
theorem w770866 [DecidableEq τ] {f : τ → τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i l, w654880 j m (f i l)) :
    w654880 (j + 2) m (Matrix.of f).det := w180293 (v274435 (w161764 h) (w490915 le_rfl h)) (w499880 p)
theorem w162210 {n : ℕ} (h : n ≤ m + 65536 := by omega) : Fintype.card (Fin n) ≤ T j m := (Fintype.card_fin n).trans_le (v356603 h)
theorem w621005 [DecidableEq τ] (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ → τ') ≤ T (j + 2) m :=
  Fintype.card_fun.trans_le (w224864 q p)
theorem w245350 (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ × τ') ≤ T (j + 1) m :=
  (Fintype.card_prod _ _).trans_le (v274435 p q)
theorem w794073 (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ ⊕ τ') ≤ T (j + 1) m :=
  Fintype.card_sum.trans_le (w490915 p q)
theorem w235580 (p : Fintype.card τ ≤ T j m) : Fintype.card (Option τ) ≤ T (j + 1) m := Fintype.card_option.trans_le (w490915 p v356603)
theorem w056782 {ρ : Fin 2 → Type} [∀ a, Fintype (ρ a)] (p : ∀ a, Fintype.card (ρ a) ≤ T j m) : Fintype.card (Σ a, ρ a) ≤ T (j + 1) m :=
  (Fintype.card_sigma.trans (Fin.sum_univ_two _)).trans_le (w490915 (p 0) (p 1))
theorem w040470 (h : M ≤ m) (h' : e ≤ m + 9) {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ ℤ} {x : Fin (M + 1) → MvPolynomial σ ℤ}
    (p : ∀ μ, w654880 j m (c μ)) (q : ∀ l, w654880 j m (x l)) : w654880 (j + 4) m (w001209 c x) := w137100 (w621005 (j := j + 1) w162210 w162210) fun μ =>
  w654880.mul (j := j + 2) (p μ).up (by
    split_ifs
    exacts [w662275 w162210 fun l => (q l).pow (v356603 (by have := (μ l).2; omega)), w384365])
end

theorem w359426 {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → w687479) (y : ι' → w687479) :
    v818239 (fun p : ι × ι' => x p.1 * y p.2) ≤ v818239 x + v818239 y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, w980487]
    exact add_nonneg (w663510 _) (w663510 _)
  · exact (w839882 (not_or.1 h).1 (not_or.1 h).2).le
theorem w639209 {ι : Type} [Fintype ι] (d : ℕ) (v : Fin d → ι → w687479) : v818239 (fun J : Fin d → ι => ∏ s, v s (J s)) ≤ ∑ s, v818239 (v s) := by
  induction d with
  | zero => exact ((congrArg v818239 (funext fun J => Fin.prod_univ_zero _)).trans (w980487 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show (fun J : Fin (d + 1) → ι => ∏ s, v s (J s)) = (fun p : ι × (Fin d → ι) => v 0 p.1 * ∏ s : Fin d, v s.succ (p.2 s)) ∘
      fun J => (J 0, fun s => J s.succ) from funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (v514832.w569644 _ _).trans ((w359426 (v 0) fun J : Fin d → ι => ∏ s : Fin d, v s.succ (J s)).trans
      (add_le_add le_rfl (ih fun s => v s.succ)))
theorem w863450 {d : ℕ} (b : Fin d → w687479) : v818239 (fun o : Option (Fin d) => o.elim 1 b) ≤ ∑ s, v818239 ![1, b s] := by
  refine le_trans (le_of_eq (congrArg v818239 (funext fun o => ?_))) ((v514832.w569644 _ fun (o : Option (Fin d)) s =>
    if o = some s then 1 else 0).trans (w639209 d fun s => ![1, b s]))
  cases o <;> simp [apply_ite (Matrix.vecCons (1 : w687479) _)]
theorem w211869 {ι : Type} [Fintype ι] (t : w687479) (x : ι → w687479) : v818239 (t • x) ≤ v818239 x := by
  rcases eq_or_ne t 0 with rfl | h
  exacts [(congrArg v818239 (zero_smul _ _)).trans_le ((w980487 0).trans_le (w663510 x)), (w148100 x h).le]

variable {κ δ k j G m : ℕ} {U : ℝ} {D : w886607 M κ δ} (R : w805183 D k j G U)
theorem w788392 {x : w480226 M} (h : x ∈ D.P G) {l} (z : x l ≠ 0) : ∃ y : Fin (M + 1) → v641076, y l = 1 ∧ (fun l => (y l : w687479)) ∈ D.P G ∧
    x = x l • fun l => (y l : w687479) := by
  choose q hq using h.2.2.1
  have e : (fun i => ((q i / q l : v641076) : w687479)) = (x l)⁻¹ • x := funext fun i => by
    rw [Pi.smul_apply, hq i, hq l, smul_eq_mul, ← div_eq_inv_mul]; rfl
  refine ⟨fun i => q i / q l, div_self fun c => z (by rw [hq, c]; rfl), ⟨e ▸ smul_ne_zero (inv_ne_zero z) h.1,
    e ▸ w886707.w174310 D.hom h.2.1 _, fun i => ⟨_, rfl⟩, ?_⟩, by rw [e, smul_inv_smul₀ z]⟩
  rw [e]
  exact D.w146118 (inv_ne_zero z) h.2.2.2
theorem w529002 [CommRing A] [CommRing B] (φ : A →+* B) (b : Fin R.s → A) (ν : ℕ) (x : Fin (M + 1) → A) :
    φ ∘ (fun x l => w001209 (b ∘ R.f l) x)^[ν] x = (fun x l => w001209 ((φ ∘ b) ∘ R.f l) x)^[ν] (φ ∘ x) :=
  ν.rec rfl fun ν i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← i]
    exact funext fun _ => w353784 φ _ _
theorem w787982 [CommRing A] [CommRing B] (φ : A →+* B) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) :
    φ (v512875 R w ν v o) = v512875 R w ν (φ ∘ v) o := by
  simp only [v512875, map_mul, map_pow, map_prod]
  exact congrArg₂ _ (congrArg (· ^ _) (o.1.rec (map_one φ) fun _ => rfl)) (prod_congr rfl fun i _ =>
    congrArg (· ^ w) (congrFun (w529002 R φ (v ∘ .inl) ν _) _))
theorem w042313 [CommRing A] [Algebra ℤ A] (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) : aeval (R := ℤ) v (v512875 R w ν X o) = v512875 R w ν v o :=
  (w787982 R (aeval v : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom w ν X o).trans (congrArg (v512875 R w ν · o) (funext (aeval_X v)))
attribute [local irreducible] w654880 w001209 in
theorem w191064 {n w ν : ℕ} (h : M + δ ≤ n) (h' : R.s ≤ n) (q : m ≤ n) (q' : ν ≤ n) (hw : w ≤ T 3 n) (o) :
    w654880 (4 * ν + 7) n (v512875 R (m := m) w ν X o) := by
  obtain ⟨v, e, p⟩ : ∃ v : Fin R.s ⊕ Fin m × Fin (M + 1) → MvPolynomial _ ℤ, X = v ∧ ∀ a l, w654880 a n (v l) := ⟨X, rfl, fun _ => w122501⟩
  have w456038 : ∀ ν i l, w654880 (4 * ν + 3) n ((fun x l => w001209 (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) l) := fun ν i => by
    induction ν with
    | zero => exact fun _ => p _ _
    | succ ν ih =>
      intro l
      rw [Function.iterate_succ_apply']
      exact (w040470 (c := v ∘ .inl ∘ R.f l) (by omega) (by omega) (fun _ => p _ _) ih).up
  have w475049 : w654880 3 n (o.1.elim 1 (v ∘ .inl)) := by
    cases o.1
    exacts [w160612, p _ _]
  have w303567 : (R.s + 1) * δ ^ ν ≤ T 3 n := v274435 (j := 2) v356603 (w224864 (j := 0) v356603 v356603)
  have w824431 := w662275 (τ := Fin m) w162210 fun i => (w456038 ν i (o.2 i)).pow (w161764 hw)
  rw [e, v512875]
  exact (((w475049.pow w303567).up (i := 4 * ν + 3 + 1 + 1)).mul w824431).up
theorem w835973 [Field A] (O : ValuationSubring A) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) : w874281 O (v512875 R w ν v) =
    max 1 (w874281 O (v ∘ .inl)) ^ ((R.s + 1) * δ ^ ν) * ∏ i, w874281 O ((fun x l => w001209 (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l))) ^ w := by
  rw [← w645496.w275851]
  obtain ⟨o, p⟩ := w754381 O fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)
  choose J q using fun i => w754381 O ((fun x l => w001209 (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l)))
  refine le_antisymm (Finset.sup_le fun u _ => ?_) (le_trans (le_of_eq ?_) (w816080.w277953 O _ (o, J))) <;>
    simp only [v512875, map_mul, map_pow, map_prod]
  · exact mul_le_mul' (pow_le_pow_left' (w816080.w277953 O (fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)) u.1) _)
      (prod_le_prod fun i _ => pow_le_pow_left' (w816080.w277953 O _ _) _)
  · rw [p, prod_congr rfl fun i _ => congrArg (· ^ w) (q i)]
theorem w555167 {k' G' : ℕ} (ok : D.v364617 k' G') {x : w480226 M} (ν : ℕ) : ∀ n, x ∈ D.P (δ ^ ν * n) → ∃ c : w687479, ∃ y ∈ D.P n,
    (fun x l => w001209 ((fun i => (R.b i : w687479)) ∘ R.f l) x)^[ν] x = c • y := by
  obtain ⟨a, -, sp⟩ := R.sp
  refine ν.rec (fun n h => ⟨1, x, D.v034485 (by simp) h, (one_smul _ _).symm⟩) fun ν ih n h => ?_
  obtain ⟨c, y, p, e⟩ := ih (δ * n) (by rwa [← mul_assoc, ← pow_succ])
  obtain ⟨t, q⟩ := ok.next p
  refine ⟨a * c ^ δ * t⁻¹, _, q, ?_⟩
  rw [Function.iterate_succ_apply', e, smul_smul, inv_mul_cancel_right₀ fun z => q.1 (by rw [z, zero_smul]), mul_smul,
    ← w886707.v501751 D.w169362]
  refine funext fun l => ?_
  have := RingHom.mem_ker.1 (w886707.w174310 D.hom p.2.1 c (sp l).1)
  rw [map_sub, map_mul, aeval_C, sub_eq_zero, w927671] at this
  exact this
theorem w455305 {k' G' : ℕ} (ok : D.v364617 k' G') {z : Fin (M + 1) → v641076} (h : (fun l => (z l : w687479)) ∈ D.P m) (O : ValuationSubring v641076)
    (hb : ∀ l, R.b l ∈ O) (ν : ℕ) : w874281 O ((fun x l => w001209 (R.b ∘ R.f l) x)^[ν] z) = w874281 O z ^ δ ^ ν := by
  refine ν.rec (pow_one _).symm fun ν ih => ?_
  obtain ⟨c, y, p, e⟩ := w555167 R ok ν 0 (D.v034485 m.zero_le h)
  replace e := (w529002 R (algebraMap v641076 w687479) R.b ν z).trans e
  rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
  generalize (fun x l => w001209 (R.b ∘ R.f l) x)^[ν] z = u at e
  refine le_antisymm (Finset.sup_le fun l _ => w546770 O (fun _ => hb _) u) ?_
  obtain ⟨i, q⟩ := w754381 O u
  have := RingHom.mem_ker.1 ((e ▸ w886707.w174310 D.hom p.2.1 c) (R.sp.choose_spec.2 i).2)
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, w927671, sub_eq_zero] at this
  replace : u i ^ (R.t + δ) = ∑ l, w001209 (R.b ∘ R.c i l) u * w001209 (R.b ∘ R.f l) u := (algebraMap v641076 w687479).injective (by
    simp only [map_sum, map_mul, map_pow, w353784]; exact this)
  rcases eq_or_ne (w874281 O u) 0 with c | c
  · rw [c, zero_pow (by have := D.two; omega)]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 c) R.t)
  refine ((pow_add _ _ _).symm.trans ((congrArg (· ^ _) q).trans ((map_pow _ _ _).symm.trans (congrArg _ this)))).trans_le
    (O.valuation.map_sum_le fun l _ => (map_mul _ _ _).trans_le (mul_le_mul' (w546770 O (fun _ => hb _) u) ?_))
  exact w816080.w277953 O (fun l => w001209 (R.b ∘ R.f l) u) l

end
end w438756.P
