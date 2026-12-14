module
public import P.M85885

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.Core

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem w152028 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : w007973 K n ι} (h : A ∈ w271546 p _ K ω x)
    (hxy : x ≤ y) : A ∈ w271546 p _ K ω y :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hxy

private theorem w911624 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → w007973 K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ w271546 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ w271546 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w539713 (Submodule.zero_mem (w271546 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w294710 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private theorem w810229 {ι : Type} {M : Submodule K (w007973 K n ι)} {c c' : ℝ} {x y : w007973 K n ι}
    (hx : x ∈ M * w271546 p _ K 1 c) (hy : y ∈ w271546 p _ K 1 c') : x * y ∈ M * w271546 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (w294710 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

private theorem w502681 {ι κ : Type} (r : w300491 p κ (w007973 K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : w783971 p K n b r * w271546 p _ K 1 c ≤ w783971 p K n k r * w271546 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => w152028 h (by exact_mod_cast hb)))
    fun _ h => w152028 h hc

private theorem w625663 {ι κ : Type} (r : w300491 p κ (w007973 K n ι)) (t : ℝ) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') : w717044 p K n t b r * w271546 p _ K 1 c ≤ w717044 p K n t k r * w271546 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => w152028 h (by exact_mod_cast hb)))
    fun _ h => w152028 h hc

private def v412643 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : v973332 fun _ : ι => n := ⟨(l, j), h⟩

private theorem w200313 {ι : Type} (hn : 0 < n) (l : ι) :
    (w317477 p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1) ∈ w271546 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (w317477 p (fun _ : ι => n) K l).coeff 0 = (X (v412643 l 0 hn) : w007973 K n ι) := dif_pos hn
  rw [hu, X_pow_eq_monomial]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [w269440, v412643, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

private theorem w033638 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((w317477 p (fun _ : α => n) K a).coeff j) =
      (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (w317477 p (fun _ : α => n) K a).coeff j = X (v412643 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (w317477 p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (w317477 p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

private def w991068 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

private theorem w417358 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    w991068 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

private theorem w298595 [CharP K p] {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) : w445050 p K n (β := β) den ∈ w271546 p (fun _ : α ⊕ β => n) K 1 N := by
  have key : w445050 p K n (β := β) den = ((w991068 p n (w007973 K n (α ⊕ β))).comp
      (w092630 p K fun a => w317477 p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, w092630, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((w991068 p n (w007973 K n (α ⊕ β))).comp (WittVector.map (algebraMap K (w007973 K n (α ⊕ β)))))
      (den.coeff m) = algebraMap K (w007973 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, w417358, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w152028 (w911624 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => w539713 (w200313 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

theorem w284137 : w197960 := by
  intro n k θ a p _ K _ _ α β _ _ den num T P R u₀ _ w564485 w121691 hn hθ hden hnum _ spec hP hR hV E k' hE hk' X hX
  obtain ⟨c, rfl⟩ : ∃ c, θ = c + 1 := ⟨θ - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (a + (c + 1)) * (k + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = n * (b - (c + 1)) * (c + 1) := ⟨_, rfl⟩
  have hloc : w553117 n k (c + 1) a = n * b * (c + 1) := by rw [w553117, hb]
  have w795580 : w450973 n k (c + 1) a =
      (k + 2) * (b * (n * k + 1)) + a + (a + (c + 1)) * k + (n * k + k + 2) * (c + 1) := by rw [w450973, hb]
  rw [w795580] at hk'
  have w511358 : c + 1 ≤ b := by
    rw [hb]
    exact le_trans (Nat.le_add_left _ a) (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  have hbc : b ≤ b * (n * k + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos _)
  have w720662 : e ≤ E := by
    rw [he]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) ?_
    rw [← hloc]
    exact hE
  have w759457 : k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k = k * E := by
    have h1 : k * (n * (b - (c + 1))) * (c + 1) = k * e := by rw [he]; ring
    rw [h1, mul_comm (E - e) k, ← Nat.mul_add, Nat.add_sub_cancel' w720662]
  have h2 : (n * k + k + 2) * (c + 1) = (n * k + k + 1) * (c + 1) + (c + 1) := by ring
  have hU : w397321 p K n (β := β) u₀ ∈ w271546 p _ K 1 1 := w200313 (p := p) (K := K) hn (Sum.inl u₀ : α ⊕ β)
  have w547519 : w445050 p K n (β := β) den ∈ w271546 p _ K 1 k := w298595 hn hden
  have w275348 : w397321 p K n (β := β) u₀ = pull p K n Sum.inl ((w317477 p (fun _ : α => n) K u₀).coeff 0 ^ p ^ (n - 1)) := by
    show (w317477 p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1) = _
    rw [map_pow, w033638]
  have hg : (w092630 p K (w317477 p (fun _ : α ⊕ β => n) K) (MvPolynomial.X (Sum.inl u₀))).coeff 0 ^ p ^ (n - 1) =
      w397321 p K n (β := β) u₀ := by
    show _ = (w317477 p (fun _ : α ⊕ β => n) K (.inl u₀)).coeff 0 ^ p ^ (n - 1)
    rw [w092630, eval₂Hom_X']
  have w184002 : w138053 p K n den num
      (P ^ (a + (c + 1)) - w397321 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero] at h
    simp only [map_sub, map_mul, map_pow, h, mul_pow, sub_self]
  have w767568 : P ^ (a + (c + 1)) - w397321 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)) ∈
      w271546 p _ K 1 (b : ℝ) := by
    have h1 : (a + (c + 1)) * k ≤ b := by rw [hb]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    have h3 : (a + (c + 1)) * 1 + (a + (c + 1)) * k ≤ b := le_of_eq (by rw [hb]; ring)
    refine sub_mem (w152028 (w539713 hP _) ?_) (w152028 (w294710 (w539713 hU _) (w539713 hR _)) ?_)
    · exact_mod_cast h1
    · exact_mod_cast h3
  have w433252 : T (P ^ (a + (c + 1)) - w397321 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) =
      T (P ^ (a + (c + 1))) - w397321 p K n (β := β) u₀ ^ (a + (c + 1)) * T (R ^ (a + (c + 1))) := by
    rw [map_sub, w275348, ← map_pow (pull p K n (Sum.inl : α → α ⊕ β)), spec.pull]
  have w857782 := spec.w717044 b _ w511358 w767568 w184002
  have w163184 : w445050 p K n (β := β) den ^ (n * (b - (c + 1))) *
      T (P ^ (a + (c + 1)) - w397321 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1))) - 0 * 0 ∈
      w717044 p K n ((c + 1 : ℕ) : ℝ) (b * (n * k + 1)) (rel p K n den num) *
        w271546 p _ K 1 ((b * (n * k + 1) : ℕ) : ℝ) := by
    rw [mul_zero, sub_zero]
    exact w625663 _ _ hbc (by exact_mod_cast (le_of_eq (by ring) : b + n * k * b ≤ b * (n * k + 1))) w857782
  have hW := spec.deg 1 1 _ (R ^ (a + (c + 1))) zero_le_one (fun _ => ⟨zero_le_one, le_rfl⟩) (w539713 hR _)
  have gen : ∀ I : v174850 fun _ : α ⊕ β => n, v957260 p 1 I ≤ ((c + 1 : ℕ) : ℝ) - 1 →
      ∃ B ∈ w271546 p _ K 1 k', w397321 p K n (β := β) u₀ ^ a * B ∈ w271546 p _ K 1 k' ∧
        w445050 p K n (β := β) den ^ E * (D p K I (T (P ^ (a + (c + 1)))) - w397321 p K n (β := β) u₀ ^ a * B) ∈
          w783971 p K n k' (rel p K n den num) * w271546 p _ K 1 k' := by
    intro I hI
    have hIc : v957260 p 1 I ≤ (c : ℝ) := by push_cast at hI; linarith
    have w488540 : v957260 p 1 I < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hC := w121691 w564485 p K n α β den num k (n * (b - (c + 1))) c (b * (n * k + 1)) _ 0 0 I hn hden hnum
      (zero_mem _) w163184 hIc
    have hC' := (mul_le_mul' (sup_le (show Submodule.span K _ ≤ w783971 p K n (b * (n * k + 1)) (rel p K n den num) by
      rw [Submodule.span_le]
      rintro x ⟨I', -, rfl⟩
      rw [map_zero]
      exact zero_mem _) le_rfl) le_rfl) hC
    obtain ⟨-, w482950⟩ := (w564485 p K n).2.2.1 (MvPolynomial.X (Sum.inl u₀) : MvPolynomial (α ⊕ β) (WittVector p K)) 1
      (c + 1) (T (R ^ (a + (c + 1)))) I hn (totalDegree_X _).le w488540
    have h3 := w482950 a _ hW
    rw [hg] at h3
    obtain ⟨B, hB, w969555⟩ := Submodule.mem_span_singleton_mul.1 h3
    have w421561 : (a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1) ≤ k' := by omega
    refine ⟨B, w152028 hB (by exact_mod_cast w421561), w152028 (w294710 (w539713 hU a) hB) ?_, ?_⟩
    · have h4 : a * 1 + ((a + (c + 1)) * k + 1 * ((n * k + k + 1) * (c + 1)) + 1 * (c + 1)) ≤ k' := by omega
      exact_mod_cast h4
    have hX : D p K I (T (P ^ (a + (c + 1)))) - w397321 p K n (β := β) u₀ ^ a * B =
        D p K I (T (P ^ (a + (c + 1)) - w397321 p K n (β := β) u₀ ^ (a + (c + 1)) * R ^ (a + (c + 1)))) := by
      rw [w969555, w433252, map_sub]
    have hsplit : ∀ Y : w007973 K n (α ⊕ β), w445050 p K n (β := β) den ^ E * Y =
        w445050 p K n (β := β) den ^ (n * (b - (c + 1)) * (c + 1)) * Y * w445050 p K n (β := β) den ^ (E - e) := by
      intro Y
      rw [he] at w720662 ⊢
      rw [mul_comm _ (w445050 p K n (β := β) den ^ (E - _)), ← mul_assoc, ← pow_add, Nat.sub_add_cancel w720662]
    rw [hX, hsplit]
    have h5 : (k + 2) * (b * (n * k + 1)) + k * (n * (b - (c + 1))) * (c + 1) + (E - e) * k ≤ k' := by
      rw [add_assoc, w759457]
      exact le_trans (by omega) hk'
    have w051119 : b * (n * k + 1) ≤ k' :=
      le_trans (Nat.le_mul_of_pos_left (b * (n * k + 1)) (by omega : 0 < k + 2)) (le_trans (by omega) hk')
    refine w502681 _ w051119 ?_ (w810229 hC' (w539713 w547519 _))
    exact_mod_cast h5
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    exact gen I hI
  | zero =>
    refine ⟨0, zero_mem _, by rw [mul_zero]; exact zero_mem _, ?_⟩
    rw [mul_zero, sub_zero, mul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨B₁, hB₁, hU₁, h₁⟩ := hx
    obtain ⟨B₂, hB₂, hU₂, h₂⟩ := hy
    refine ⟨B₁ + B₂, add_mem hB₁ hB₂, by rw [mul_add]; exact add_mem hU₁ hU₂, ?_⟩
    have e' : w445050 p K n (β := β) den ^ E * (x + y - w397321 p K n (β := β) u₀ ^ a * (B₁ + B₂)) =
        w445050 p K n (β := β) den ^ E * (x - w397321 p K n (β := β) u₀ ^ a * B₁) +
          w445050 p K n (β := β) den ^ E * (y - w397321 p K n (β := β) u₀ ^ a * B₂) := by ring
    rw [e']
    exact add_mem h₁ h₂
  | smul r x _ hx =>
    obtain ⟨B, hB, hU', h⟩ := hx
    refine ⟨r • B, Submodule.smul_mem _ r hB, by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hU', ?_⟩
    rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
    exact Submodule.smul_mem _ r h

end w439130.w966260.w279396
