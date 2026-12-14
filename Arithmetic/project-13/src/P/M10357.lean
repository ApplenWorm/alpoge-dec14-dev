import P.M14641
import P.M23488
import P.M08473
import P.M44118
import Q.M31110

section

noncomputable section
namespace w439130.V.v621234
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704
open w439130.w966260.Core (v827334 w647678)
open w439130.w966260.v542217 (w007973 v483322)

def w884527 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : v827334 γ s Φ B) (c : γ → S) (T : Fin s → S)
    (Θ : S) (v : Φ → S) :
    Prop := IsUnit (w021680 c T 𝓜.dl) ∧ w930919 c T Θ 𝓜.W = 0 ∧ ∀ f, w021680 c T 𝓜.dl * v f =
        w930919 c T Θ (𝓜.el f)

def v519249 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν]
    [Fintype κ] [DecidableEq κ]
  (Φ : w548559.w560912 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, w548559.w265716 Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : w300491 p ν (v129527 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ w360719 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (w731930 p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (w317477 p _ S)) (N i)).coeff j ∈ w360719 p _ S 1 t

def w567295 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → w647678 n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ w647678 n θ' θ

def w309416 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ]
    (n k : ℕ)
  (R : w007973 K n ζ), 0 < n → R ∈ w271546 p _ K 1 k → ∃ R' : w007973 K n (Option ζ),
      R' ∈ w548977 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : w300491 p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def w046125 : Prop := v483322 → w309416

end w439130.V.v621234

end

end

section

noncomputable section
namespace w439130.V.v621234.w731818
open w357961.w560388.w846893 MvPolynomial
open w439130.w966260.v542217 (w007973)

section weights

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : v973332 dep) : ℤ := (p : ℤ) ^ v.1.2

theorem w948664 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem w415493 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) :
    0 ≤ Finsupp.weight (w724118 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [w724118, nsmul_eq_mul]; positivity

theorem w092448 {ι : Type} {dep : ι → ℕ} {a : v174850 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (w724118 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have w573381 := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • w724118 p w := fun w _ => by
    simp only [w724118, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [w724118, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 w573381
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem w615456 {ι : Type} {n : ℕ} (hn : 0 < n) (a : v174850 fun _ : ι => n) :
    v957260 p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (w724118 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb => rw [w763942, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [v957260, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, w269440, w724118, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem w463160 {ι : Type} {n : ℕ} (hn : 0 < n) {a : v174850 fun _ : ι => n} {c : ℕ}
    (h : v957260 p 1 a ≤ c) : Finsupp.weight (w724118 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := w615456 (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (w724118 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem w601685 {ι : Type} {n : ℕ} (hn : 0 < n) {a : v174850 fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (w724118 p) a ≤ c * (p : ℤ) ^ (n - 1)) : v957260 p 1 a ≤ c := by
  have h1 := w615456 (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (w724118 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem w420796 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : w007973 K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (w548559.w178168 K (w724118 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ w271546 p _ K 1 c :=
  w606670.2 fun a ha => w601685 hn ((w548559.w731466.1 hf a ha).trans hx)

end weights

section w739323
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def w739323 : w548559.w560912 (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (w548559.w178168 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (w548559.w178168 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b =
        (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (w548559.w178168 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem w405972 : Monotone (w739323 K wz ws).F := by
  intro x y hxy f hf b
  exact w548559.w957124 wz (sub_le_sub_right hxy _) (hf b)

theorem w890533 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (w548559.w178168 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (w739323 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem w300543 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (w739323 K wz ws).F
    (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (w548559.w178168 K wz).one
  · exact zero_mem _

end w739323

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w850502 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : w300491 p ι B)
    (R : v129527 K dep) : ev K dep (w300491.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := w968919 (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem w122161 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : v174850 dep) :
    ev K dep (w317477 p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := w323136 (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem w772152 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : w300491 p ι B)
    (R : v129527 K dep) (I : v174850 dep) :
    (ev K dep (w300491.map (C : B →+* v129527 B dep) x + w317477 p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [v393700 (w300491.map C x) (w317477 p dep B) R (s := insert I (w073250 p dep K R).support)
      (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [w850502, w122161, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ w513829
    rw [w850502, w122161, coeff_C_mul, coeff_monomial, if_neg w513829, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem w753978 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : w548559.w560912 (v129527 R dep))
    {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : v973332 dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    w548559.w265716 Φ γ m (w317477 p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (w317477 p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [w317477, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (w317477 p dep R l).coeff j = 0 := by simp [w317477, hj]
    rw [hc]
    exact zero_mem _

theorem w942560 {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : w548559.w560912 S)
    (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : w300491 p ι S} {γ : ℤ}
    (hz : ∀ l, w548559.w265716 Φ γ (n - 1) (z l))
    (a : v174850 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (w724118 p) a) := by
  unfold ev
  refine Φ.w380315 hm hK (fun v => γ * w724118 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), w948664]

end taylor

end w439130.V.v621234.w731818

end

end

section

noncomputable section
namespace w439130.V.v621234
namespace w567295

open w439130.w966260.Core (w647678)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem w572502 {n : ℕ} {a b : WittVector p A} :
    w647678 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem w939005 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : w647678 m a b) :
    w647678 m (f.eval a) (f.eval b) := by
  rw [w572502] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem w912049 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]

theorem w998058 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

theorem w307491 (g : Polynomial (WittVector p A)) (j : ℕ)
    (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ
      ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, w912049, w912049,
      ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def v791119 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem w269708 [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A}
    (h0 : w647678 j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    w647678 (j + 1) (g.eval (v791119 g j θ)) 0 ∧ w647678 j (v791119 g j θ) θ := by
  have w918091 : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := w307491 g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) w918091
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [v791119, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse
                  (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, w998058,
            w998058,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj,
            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : w647678 j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse
            (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [w572502] at hz ⊢
    rw [v791119, map_add, hz, map_zero, add_zero]

def v480059 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => v791119 g (n + k) (v480059 g n θ k)

theorem w182638 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : w647678 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    w647678 (n + k) (g.eval (v480059 g n θ k)) 0 ∧ w647678 n (v480059 g n θ k) θ ∧
      ((Polynomial.derivative g).eval (v480059 g n θ k)).coeff 0 =
          ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := w269708 g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact w939005 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem w711940 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : w647678 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (w794563 : k ≤ l) : w647678 (n + k) (v480059 g n θ l) (v480059 g n θ k) := by
  induction l, w794563 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l w794563 ih =>
    have s := (w269708 g (j := n + l) (by omega) (w182638 g hn h0 hu l).1
      ((w182638 g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem w364708 : w439130.V.v621234.w567295 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (v480059 g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, w647678 (m + 1) (WittVector.mk p fun i => (v480059 g n θ (i + 1)).coeff i)
        (v480059 g n θ (m + 1)) :=
      fun m i hi => ((w711940 g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i
          (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [w939005 g (hθ i) i (Nat.lt_succ_self i), (w182638 g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (w182638 g hn h0 hu (i + 1)).2.1 i hi

end w567295
end w439130.V.v621234

end

end

section

noncomputable section
namespace w439130.V.v621234
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.w966260.v542217 (w007973 v483322 v462320)

theorem w895729 : w046125 := by
  intro w564485 p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', w795580, -, w000881⟩ := (w564485 p K n).2.2.2.2 k R hn hR
  refine ⟨R', w795580, ?_⟩
  let u : w300491 p (Option ζ) (w007973 K n (Option ζ)) := w317477 p (fun _ : Option ζ => n) K
  let Y : w300491 p ζ (w007973 K n (Option ζ)) := fun w => u (some w)
  let x' : w300491 p (Option ζ) (w007973 K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : v973332 fun _ : Option ζ => n) := by
    simp [u, w317477, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (w007973 K n (Option ζ))) :=
      ((algebraMap (w007973 K n (Option ζ)) (FractionRing (w007973 K n (Option ζ)))).comp
        (algebraMap K (w007973 K n (Option ζ)))).toAlgebra
    let φ : w007973 K n (Option ζ) →ₐ[K] FractionRing (w007973 K n (Option ζ)) :=
      { algebraMap (w007973 K n (Option ζ)) (FractionRing (w007973 K n (Option ζ))) with commutes' :=
          fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (w007973 K n (Option ζ)) (FractionRing (w007973 K n (Option ζ))) h
    have e0 :
        (w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ)))
          (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) x' none).coeff
        0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) x'
        (some w) =
        w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) x' none *
          w300491.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ)))
          (Y w * u none) =
        WittVector.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) (x' none) *
          WittVector.map (φ : w007973 K n (Option ζ) →+* FractionRing (w007973 K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [w968919, w000881 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, w968919]
  intro S _ _ x y
  let z : w300491 p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : w007973 K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact w920867 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [w968919, map_mul, map_pow, map_pow, w968919] at h1
  have e1 : ev K _ (w300491.map (ψ : w007973 K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : w007973 K n (Option ζ) →ₐ[K] S => f R') (w480998 fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : w007973 K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : w007973 K n (Option ζ) →+* S)
          (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (w300491.map (ψ : w007973 K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : w007973 K n ζ →ₐ[K] S => f R) (w480998 fun w => hu (some w))
  have w694113 : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact w695311 z _
  rw [e1, e2, w694113] at h1
  exact h1

end w439130.V.v621234

end

end
