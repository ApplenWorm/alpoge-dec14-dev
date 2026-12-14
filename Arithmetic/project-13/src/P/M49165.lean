import P.M72512
import P.M62833
import P.M23272
import P.M66072
import P.M03458
import P.M75001
import P.M26124
import P.M34490
import P.M93271
import P.M99769
import P.M05947
import P.M12801

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)

private def w100584 (p : ℕ) (m c : ℕ) (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (w : η → WittVector p S) (n : ℤ) : Submodule K S :=
  w714333 p K (m + 1) w (c * n / p ^ m)

private def w148758 (p m Γ : ℕ) {κ : Type} (v : v973332 fun _ : κ => m + 1) : ℤ :=
  (p : ℤ) ^ v.1.2 * (Γ - 2 * v.1.2)

private theorem w610392 (w862524 : v748001.w800262) {p : ℕ} [Fact p.Prime] {m c : ℕ} {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S) :
    Monotone (w100584 p m c K w) ∧ (1 : S) ∈ w100584 p m c K w 0 ∧
      ∀ a b, w100584 p m c K w a * w100584 p m c K w b ≤ w100584 p m c K w (a + b) := by
  obtain ⟨hmono, h1, hmul, -⟩ := w862524 p K (m + 1) η S w
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine ⟨fun a b hab => hmono ?_, by simpa [w100584] using h1, fun a b => ?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp.le
  · refine Submodule.mul_le.2 fun y hy z hz => ?_
    have := hmul _ _ y z hy hz
    simp only [w100584, Int.cast_add] at this ⊢
    convert this using 2
    ring

private def v897839 (p : ℕ) (m Γ c : ℕ) (K : Type) [Field K] {S η κ : Type}
    [CommRing S] [Algebra K S] (w : η → WittVector p S) (γ : ℤ)
    (a : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    w100584 p m c K w (Finsupp.weight (w148758 p m Γ) I - p ^ j * (γ - 2 * j))

section Graded
variable {p : ℕ} [Fact p.Prime] {m Γ c : ℕ} {K S η κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem v897839.mono (w862524 : v748001.w800262) {γ γ' : ℤ} (h : γ' ≤ γ)
    {a : WittVector p (v129527 S fun _ : κ => m + 1)} (ha : v897839 p m Γ c K w γ a) :
    v897839 p m Γ c K w γ' a := by
  intro j hj I
  refine (w610392 w862524 w).1 ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

omit [CharP K p] in
private theorem w458345 (γ : ℤ) :
    v897839 p m Γ c K w γ (0 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  intro j _ I
  simp

private theorem w054283 (w862524 : v748001.w800262) {n : ℕ} {D : ℝ} (hD : D ≤ c * n)
    {s : WittVector p S} (hs : w130144 p K (m + 1) w D s) :
    v897839 p m Γ c K w (-(n : ℤ)) (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with hI
  · subst hI
    refine (SetLike.le_def.1 ((w862524 p K (m + 1) η S w).1 ?_)) (hs j (Nat.lt_succ_of_le hj))
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
    simp only [map_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Int.cast_sub, Int.cast_ofNat]
    have e : D * p ^ (j + 1) / p ^ (m + 1) = D * p ^ j / p ^ m := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ w527694.le
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := pow_nonneg hp.le j
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right hD hpj, mul_nonneg (mul_nonneg hc hpj) hj0]
  · exact Submodule.zero_mem _

private theorem w601455 (w862524 : v748001.w800262) :
    v897839 p m Γ c K w 0 (1 : WittVector p (v129527 S fun _ : κ => m + 1)) := by
  have h := w054283 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) (κ := κ) (n := 0)
    (D := 0) w862524 (by simp) (s := ((1 : ℤ) : WittVector p S)) ((w862524 p K (m + 1) η S w).2.2.2.2.1 1)
  simpa using h

private theorem w965937 (w862524 : v748001.w800262) (hSub : v697191) {ι : Type} (s : Finset ι)
    (γ : ℤ) (f : ι → WittVector p (v129527 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, v897839 p m Γ c K w γ (f i)) : v897839 p m Γ c K w γ (∑ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := w610392 (p := p) (m := m) (c := c) (K := K) w862524 w
  obtain ⟨w081924, -, -⟩ := hSub p m K S κ (w100584 p m c K w) (w148758 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using w458345 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) γ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w081924 _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem w375384 (w862524 : v748001.w800262) (hSub : v697191) {ι : Type} (s : Finset ι)
    (γ : ι → ℤ) (f : ι → WittVector p (v129527 S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, v897839 p m Γ c K w (γ i) (f i)) :
    v897839 p m Γ c K w (∑ i ∈ s, γ i) (∏ i ∈ s, f i) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := w610392 (p := p) (m := m) (c := c) (K := K) w862524 w
  obtain ⟨-, w728137, -⟩ := hSub p m K S κ (w100584 p m c K w) (w148758 p m Γ) hmono h1 hmul
  induction s using Finset.induction_on with
  | empty => simpa using w601455 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) w862524
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact w728137 _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w526309 (w862524 : v748001.w800262) (hSub : v697191) {γ : ℤ}
    {a : WittVector p (v129527 S fun _ : κ => m + 1)} (ha : v897839 p m Γ c K w γ a) (e : ℕ) :
    v897839 p m Γ c K w (e * γ) (a ^ e) := by
  have h := w375384 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) w862524 hSub
    (Finset.range e) (fun _ => γ) (fun _ => a) (fun _ _ => ha)
  simpa using h

private theorem w674806 (w862524 : v748001.w800262) (a : κ) :
    v897839 p m Γ c K w (Γ : ℤ) (w317477 p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  simp only [w317477, WittVector.coeff_mk, Nat.lt_succ_of_le hj, dite_true, X, coeff_monomial]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : v973332 fun _ : κ => m + 1,
        Finsupp.weight (w148758 p m Γ) (Finsupp.single v 1) = w148758 p m Γ v := fun v => by
      simp [Finsupp.weight_apply]
    erw [hw]
    simp only [w148758, sub_self]
    simpa [w100584] using (w862524 p K (m + 1) η S w).2.1
  · exact Submodule.zero_mem _
private theorem w762550 (w862524 : v748001.w800262) (hSub : v697191) (d : κ →₀ ℕ) :
    v897839 p m Γ c K w (Γ * d.degree : ℤ)
      (∏ i ∈ d.support, w317477 p (fun _ : κ => m + 1) S i ^ d i) := by
  have h := w375384 (p := p) (m := m) (Γ := Γ) (c := c) (K := K) (w := w) w862524 hSub d.support
    (fun i => (d i : ℤ) * Γ) _ fun i _ => w526309 w862524 hSub (w674806 w862524 i) (d i)
  convert h using 1
  rw [Finsupp.degree_apply, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
end Graded

private theorem w292553 (w862524 : v748001.w800262) (hSub : v697191) {p : ℕ}
    [Fact p.Prime] {m Γ c c' : ℕ} {K S ι η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (hΓ : 1 ≤ Γ) (hc : c' ≤ c) (x : w300491 p ι S)
    (g : ι → MvPolynomial ι (WittVector p S)) (hx : ∀ l, w130144 p K (m + 1) w c' (x l))
    (hg : ∀ l, (g l).coeff 0 = 0 ∧ ∀ a, w130144 p K (m + 1) w (c * a.degree : ℕ) ((g l).coeff a))
    (l : ι) :
    v897839 p m Γ c K w (-1) (WittVector.map C (x l) +
      eval₂Hom (WittVector.map C) (w317477 p (fun _ : ι => m + 1) S) (g l)) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := w610392 (p := p) (m := m) (c := c) (K := K) w862524 w
  obtain ⟨w081924, w728137, -⟩ := hSub p m K S ι (w100584 p m c K w) (w148758 p m Γ) hmono h1 hmul
  have hxl : v897839 p m Γ c K w (-1) (WittVector.map (C : S →+* v129527 S fun _ : ι => m + 1) (x l)) := by
    simpa using w054283 (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := 1)
      (D := c') w862524 (by simpa using (Nat.cast_le.2 hc : (c' : ℝ) ≤ c)) (hx l)
  refine (w081924 _ _ _ hxl ?_).1
  rw [coe_eval₂Hom, eval₂_eq]
  refine w965937 w862524 hSub _ _ _ fun a ha => ?_
  have ha0 : a ≠ 0 := fun h => (mem_support_iff.1 ha) (h ▸ (hg l).1)
  have w795580 : 1 ≤ a.degree :=
    Nat.one_le_iff_ne_zero.2 fun h => ha0 ((Finsupp.degree_eq_zero_iff a).1 h)
  have w639332 := w054283 (p := p) (m := m) (Γ := Γ) (K := K) (w := w) (κ := ι) (n := a.degree)
    (D := ((c * a.degree : ℕ) : ℝ)) w862524 (by push_cast; rfl) ((hg l).2 a)
  refine v897839.mono w862524 ?_ (w728137 _ _ _ _ w639332 (w762550 w862524 hSub a))
  have w860464 : (1 : ℤ) ≤ a.degree := by exact_mod_cast w795580
  have w994983 : (1 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  nlinarith

private theorem w459997 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} {k : ℝ}
    (I : v174850 fun _ : ι => m + 1) (h : v957260 p 1 I ≤ k) :
    (Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) ≤ k * p ^ m := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have e : (Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I : ℝ) =
      v957260 p 1 I * p ^ m := by
    simp only [v957260, w269440, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      nsmul_eq_mul, Pi.one_apply, one_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_succ, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h w527694.le

private theorem w829400 {p m : ℕ} {ι : Type} (I : v174850 fun _ : ι => m + 1) :
    -((2 * m + 1 : ℕ) : ℤ) * Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I ≤
      Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 =>
        (p : ℤ) ^ v.1.2 * ((fun _ : ι => (-1 : ℤ)) v.1.1 - 2 * v.1.2)) I := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  have h0 : (0 : ℤ) ≤ (p : ℤ) ^ v.1.2 := pow_nonneg (Int.natCast_nonneg p) _
  have h1 : (0 : ℤ) ≤ (I v : ℤ) := Int.natCast_nonneg _
  have h2 : ((v.1.2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hj
  push_cast
  nlinarith [mul_nonneg h0 h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 h1)]

private theorem w122088 (w862524 : v748001.w800262) (hSub : v697191) {p : ℕ}
    [Fact p.Prime] {m Γ c k : ℕ} {K S ι κ η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
    {w : η → WittVector p S} (y : w300491 p ι (v129527 S fun _ : κ => m + 1))
    (hy : ∀ l, v897839 p m Γ c K w (-1) (y l)) (Q : w007973 K (m + 1) ι) (hQ : Q ∈ w271546 p _ K 1 k)
    (I : v174850 fun _ : κ => m + 1) :
    (ev K _ y Q).coeff I ∈ w100584 p m c K w
      (Finsupp.weight (w148758 p m Γ) I + (2 * m + 1 : ℕ) * k * p ^ m) := by
  classical
  obtain ⟨hmono, h1, hmul⟩ := w610392 (p := p) (m := m) (c := c) (K := K) w862524 w
  obtain ⟨-, -, w295639⟩ := hSub p m K S κ (w100584 p m c K w) (w148758 p m Γ) hmono h1 hmul
  have hm := w295639 ι (fun _ => -1) _ hy
  rw [Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun I' hI' => ?_
  rw [show monomial I' (Q.coeff I') = Q.coeff I' • monomial I' (1 : K) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul]
  refine Submodule.smul_mem _ _ (hmono ?_ (hm I' I))
  have w795580 : v957260 p 1 I' ≤ k := hQ hI'
  have hw := w459997 I' w795580
  have hw' : Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => (p : ℤ) ^ v.1.2) I' ≤ k * p ^ m := by
    exact_mod_cast hw
  have hn := w829400 (p := p) I'
  have : (0 : ℤ) ≤ ((2 * m + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  nlinarith

private theorem w473939 {p : ℕ} {m Γ : ℕ} {κ : Type} (hΓ : 2 * m ≤ Γ)
    (I : v174850 fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) = Finsupp.weight (w148758 p m Γ) I := by
  simp only [index, w148758, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem w384861 : w063572 := by
  intro w862524 hSub p _ m Γ θ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I' hΓ hk hQ hx hg hI
  classical
  have w772902 : c ≤ (c + k + 2) ^ 4 :=
    le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
  have w167635 := w292553 (Γ := Γ) (c := (c + k + 2) ^ 4) w862524 hSub (by omega) w772902 x g hx
    (fun l => ⟨(hg l).1, (hg l).2.1⟩)
  have hmem := w122088 w862524 hSub _ w167635 Q hQ I'
  unfold w100584 at hmem
  refine (w862524 p K (m + 1) η S w).1 ?_ hmem
  have hw : (Finsupp.weight (w148758 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℤ) * p ^ m := by
    rw [← w473939 (by omega)]
    have h : (index p m Γ I' : ℤ) ≤ ((θ + k + 1) * p ^ m : ℕ) := by exact_mod_cast hI
    push_cast at h ⊢
    nlinarith
  have hnum : θ + k + 1 + (2 * m + 1) * k ≤ (c + k + 2) ^ 2 := by nlinarith
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have w447218 : (((Finsupp.weight (w148758 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ) ≤
      ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) * p ^ m := by exact_mod_cast hw
  have w160013 : ((θ + k + 1 + (2 * m + 1) * k : ℕ) : ℝ) ≤ ((c + k + 2) ^ 2 : ℕ) := by
    exact_mod_cast hnum
  rw [div_le_iff₀ hp]
  have hC : (0 : ℝ) ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (((c + k + 2) ^ 4 : ℕ) : ℝ) *
        (((Finsupp.weight (w148758 p m Γ) I' : ℤ) + (2 * m + 1 : ℕ) * k * p ^ m : ℤ) : ℝ)
      ≤ (((c + k + 2) ^ 4 : ℕ) : ℝ) * (((c + k + 2) ^ 2 : ℕ) * p ^ m) :=
        mul_le_mul_of_nonneg_left (w447218.trans (mul_le_mul_of_nonneg_right w160013 hp.le)) hC
    _ = (((c + k + 2) ^ 6 : ℕ) : ℝ) * p ^ m := by push_cast; ring

end w439130.w078010

end

namespace w439130.w078010

theorem w743872 : w397808 := fun span sub _ inverse =>
  w566033 (w187037 span inverse) (w369375 span sub)
    (w128648 w865531 w040463
        w207599
      w985247 span sub)
    (w965432 span (w384861 span sub)
        (w300740 span sub)
      (w873082 span sub))
    w670852

end w439130.w078010

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma w543882 (hS : v748001.w800262) (a b : ℝ) :
    w714333 p K n x a * w714333 p K n x b ≤ w714333 p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma w653778 (hS : v748001.w800262) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * w714333 p K n x a) (hz : z ∈ w714333 p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * w714333 p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((w543882 hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma w356307 {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem w841717 : v748001.w800262 → w966617 → w331467 →
    w596013 → w442952 := by
  intro hS w351038 hBe w132871 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk
      hQ w736504 hδ
    ht hx w573381 hu hxs w336925 w285542 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have w181343 : w705243 p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, w736504, hδ, ht, hx, w573381, hu, hxs, w336925⟩
  obtain ⟨M, hsum, hidx, hw, w619423⟩ := w351038 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w
      w181343 hu₁
  have w800715 := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 w181343 hu₁ w285542
  have w796801 := w132871 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 w181343 hu₁ w800715
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have w624311 : N + δ ≤ k + 1 := by omega
  have w054873 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have w244328 : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    w356307 (by omega) (by norm_num) (by norm_num)
  have w640576 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    w356307 (by omega) (by norm_num) (by norm_num)
  have w755456 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    w356307 (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases w513829 : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := w800715 J w513829
    have h2 := hw J I (N + δ) w624311
    rw [mul_left_comm]
    exact w653778 hS h1 h2 (by exact_mod_cast w244328)
  · push_neg at w513829
    have h1 := w796801 J (lt_of_le_of_lt hJI hI)
    have h2 := w619423 J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((w504028 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (w504028 p m Q x u₁ e δ
            ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (w653778 hS ha h2 (by exact_mod_cast w755456))
      (w653778 hS hb h3 (by exact_mod_cast w640576))

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)

namespace w788373

lemma w930468 {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma w746771 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : v088177 ι) (D W : ℕ)
    (P₀ : Prop)
    (hL : κ.w225876 W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.v798554 D W ∧ v190655 p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩,
        Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [v088177.v798554, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [v088177.v798554, h]
    · exact w930468 (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [v088177.v798554, h]

end w788373

open w788373 in
theorem w196170 : w788373 := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ
      hk w285542 hI
  obtain ⟨hxu, -, w410702⟩ := hC.w117456.2 f
  obtain ⟨hy0, -, -, -⟩ := w410702 j
  have hsize := hC.size
  have w432260 := hC.degree_lt
  have w689286 := hC.w849280.2.2.2.1 f
  obtain ⟨N, δ, w168020, w799798, hδ, hN⟩ := w746771 p (P.shape f) D W _ w689286
      (by have := hC.w147500; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W :=
          Finset.sum_le_sum fun l _ => w689286.1 l
      _ = (s + r) * W := by simp
  have w858299 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have w446003 : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have w570746 : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [w570746] at hk
  have hQ : Q ∈ w271546 p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, w731930 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.w113122.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have w736504 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.w113122.2.2.2 _ _ N w799798)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have w003287 : ∀ l a, z.u (P.shape f).real * P.w667821 z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f
          (none, a)) := by
    intro l a
    simp only [w308973.w667821]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have w054873 := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x
      (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.w667821 z j f) w 𝔅 I hΓ
        (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ w736504 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) w003287 hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) w285542 hI
  rw [w168020] at w054873
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) w054873
  have hsub := (hL p K (m + 1) _ S (P.v493246 z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f))
        (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.v493246 z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end w439130.w078010

end
