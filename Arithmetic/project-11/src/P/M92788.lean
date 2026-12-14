import P.M22050
import P.M07462
import P.M91036

section

noncomputable section
namespace w403962.w820376.w057328.w339330
open w439130 w439130.V w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655
open w357961.w080701 (w702044)

section w206673
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem w629416 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (w002467 c x) = w002467 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [w002467]
  · intro i; cases i <;> simp [w002467]

theorem w377777 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (w002467 c x f) = w002467 (φ ∘ c) (φ ∘ x) f := by
  rw [← w629416]; rfl

theorem w417466 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (w678977 c x Θ a) = w678977 (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [w678977, Polynomial.hom_eval₂, w629416]

theorem w807605 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : w215010 I c) : w215010 I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem w232533 {Φ B : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : w957938.w320435 𝓜 c T Θ v) :
    w957938.w320435 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← w377777]; exact h1.map φ, by rw [← w417466, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← w377777, ← w417466, ← map_mul, h3 f]

theorem w483446 {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (w081924 : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have w313712 : (1 : R) ∈ V 0 := by simpa using hint 1
  have w462571 : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using w313712
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have w728137 : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using w313712
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (w462571 _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine w081924 _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (w728137 d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl

end w206673

section w678714
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
theorem w796526 {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : w494645.w685856 p K n y c w) (hc : c ≤ c') : w494645.w685856 p K n y c' w :=
        by
  intro j hj
  refine w494645.w251555 p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem w568852 (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, w494645.w685856 p K n y 1 (c i))
    (hx : ∀ i, w494645.w685856 p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : w494645.w685856 p K n y d (w002467 c x f) := by
  obtain ⟨-, -, -, -, hint, w031502, w602226, -⟩ := w494645.w129323 p K n η S y
  have h := w483446 (fun e : ℕ => {w | w494645.w685856 p K n y e w})
    (fun a b hab w hw => w796526 hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (w031502 e a b ha hb).1) (fun e e' a b ha hb => w602226 e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact w796526 h hf

theorem w486776 (y : η → WittVector p S) {ι : Type} (t : Finset ι)
    (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, w494645.w685856 p K n y c (f i)) : w494645.w685856 p K n y c (∑ i ∈
        t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, w031502, -⟩ := w494645.w129323 p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using w796526 (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (w031502 c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

theorem w489246 (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, w494645.w685856 p K n y 1 (c i))
    (hx : ∀ i, w494645.w685856 p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g
        : ℕ}
    (ha : w596923 g a) {Θ : WittVector p S} {e : ℕ} (hΘ : w494645.w685856 p K n y e Θ) :
    w494645.w685856 p K n y ((g + g * e : ℕ) : ℝ) (w678977 c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, w602226, -⟩ := w494645.w129323 p K n η S y
  have w462571 : ∀ k : ℕ, w494645.w685856 p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := w602226 _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : w678977 c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1),
      w002467 c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine w486776 y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := w602226 _ _ _ _ (w568852 y c x hc hx _ (ha.2 k).1) (w462571 k)
  refine w796526 h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g

omit [CharP K p] in
theorem w181832 {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : w494645.w685856 p K n y c w) : w494645.w685856 p K n y c
        (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem w421746 (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    w494645.w685856 p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine w494645.w251555 p K n y ?_ (w494645.w386298 p n y _)
  positivity

end w678714

section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]

def v455937 (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : w300491 p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → v129527 K (fun _ : Fin s => n), (∀ j, A j ∈ w271546 p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}

variable {T : w300491 p (Fin s) S} {θ : S} {N : ℕ}

theorem w879107 [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : v129527 K dep) ∈ w271546 p dep K 1 r := by
  classical
  refine w606670.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [v957260] using hr
  · exact absurd rfl hd

theorem w222390 [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ v455937 K n T θ N r) :
    z ∈ v455937 K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => w606670.2 fun d hd => (w606670.1 (hA j) d hd).trans h, rfl⟩

theorem w133189 (r : ℝ) : (0 : S) ∈ v455937 K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

theorem w612859 {r : ℝ} {z z' : S} (hz : z ∈ v455937 K n T θ N r)
    (hz' : z' ∈ v455937 K n T θ N r) :
    z + z' ∈ v455937 K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem w506355 {r : ℝ} (k : K) {z : S} (hz : z ∈ v455937 K n T θ N r) :
    k • z ∈ v455937 K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]

theorem w645658 {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ v455937 K n T θ N r) :
    ∑ i ∈ t, f i ∈ v455937 K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w133189 r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact w612859 (h i (Finset.mem_insert_self i t))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem w765471 [Fact p.Prime] {r d : ℝ} {Q : v129527 K (fun _ : Fin s => n)}
    (hQ : Q ∈ w271546 p _ K 1 d) {z : S}
    (hz : z ∈ v455937 K n T θ N r) :
    ev K _ T Q * z ∈ v455937 K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => w294710 hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem w537419 [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ v455937 K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using w879107 (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem w110679 [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → v129527 K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ w271546 p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ))
    (e : ℕ) :
    θ ^ e ∈ v455937 K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact w222390 (by positivity) (w537419 he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ v455937 K n T θ N ((N + m : ℕ) * w) →
        -z ∈ v455937 K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using w506355 (-1 : K) hz
    refine hneg _ (w645658 _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := w765471 (hω k) (ih (k + m) (by omega))
    refine w222390 ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith

theorem w097619 [Fact p.Prime] {g : ℕ} (ω : Fin N → v129527 K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ w271546 p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ w494645.w714333 p K n (fun o : Option (Fin s) =>
        o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ v455937 K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine w645658 _ _ fun a ha => ?_
  have w795580 : v957260 p 1 a ≤ r := (w606670.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine w506355 _ ?_
  rcases w494645.w628448 p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact w133189 _
  have hb : 0 ≤ v957260 p 1 b := w073840 (fun _ => zero_le_one) b
  have w125084 : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have w295639 : monomial b (1 : K) ∈ w271546 p (fun _ : Fin s => n) K 1 (v957260 p 1 b) :=
      w606670.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := w765471 w295639 (w110679 (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine w222390 ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]

end Reduction

end w403962.w820376.w057328.w339330
