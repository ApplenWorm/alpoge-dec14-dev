import P.M38878

section

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

section w630204
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

private theorem w282860 {Q : v129527 K dep} {γ γ' : ℝ} (h : Q ∈ w271546 p dep K 1 γ) (hγ : γ ≤ γ') :
    Q ∈ w271546 p dep K 1 γ' :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hγ

private theorem w504994 : (1 : v129527 K dep) ∈ w271546 p dep K 1 0 := by
  simpa using w539713 (p := p) (ω := 1) (γ := 0) (Q := (0 : v129527 K dep)) (zero_mem _) 0

private theorem w198412 {S T C V : v129527 K dep} (hS : S ∈ w271546 p dep K 1 1)
    (hT : T ∈ w271546 p dep K 1 1)
    (hC : C ∈ w271546 p dep K 1 1) (hV : V ∈ w271546 p dep K 1 1) :
    ∀ a G : ℕ, ∃ α β : v129527 K dep, α ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      (S * T + C * V) ^ (a + G) = T ^ a * α + V ^ G * β := by
  have hST : S * T ∈ w271546 p dep K 1 2 := w282860 (w294710 hS hT) (by norm_num)
  have w634210 : C * V ∈ w271546 p dep K 1 2 := w282860 (w294710 hC hV) (by norm_num)
  have hx : S * T + C * V ∈ w271546 p dep K 1 2 := Submodule.add_mem _ hST w634210
  intro a
  induction a with
  | zero =>
    intro G
    refine ⟨(S * T + C * V) ^ G, 0, w282860 (w539713 hx G) (by push_cast; linarith),
        zero_mem _, by simp⟩
  | succ a iha =>
    intro G
    induction G with
    | zero =>
      refine ⟨0, (S * T + C * V) ^ (a + 1), zero_mem _,
        w282860 (w539713 hx (a + 1)) (by push_cast; linarith), by simp⟩
    | succ G w997838 =>
      obtain ⟨α₁, β₁, hα₁, hβ₁, e₁⟩ := iha (G + 1)
      obtain ⟨α₂, β₂, hα₂, w791227, e₂⟩ := w997838
      refine ⟨S * α₁ + C * V * α₂, S * T * β₁ + C * β₂, ?_, ?_, ?_⟩
      · refine Submodule.add_mem _ (w282860 (w294710 hS hα₁) ?_)
            (w282860 (w294710 w634210 hα₂) ?_) <;>
          push_cast <;> linarith
      · refine Submodule.add_mem _ (w282860 (w294710 hST hβ₁) ?_)
            (w282860 (w294710 hC w791227) ?_) <;>
          push_cast <;> linarith
      · have h₁ : a + (G + 1) = a + G + 1 := by omega
        have h₂ : a + 1 + G = a + G + 1 := by omega
        have h₃ : a + 1 + (G + 1) = a + G + 1 + 1 := by omega
        rw [h₁] at e₁
        rw [h₂] at e₂
        rw [h₃]
        linear_combination (S * T) * e₁ + (C * V) * e₂

private theorem w080378 {B : v129527 K dep} (hB : B ∈ w271546 p dep K 1 2) (N : ℕ) :
    ∃ γ : v129527 K dep, γ ∈ w271546 p dep K 1 (2 * (N : ℝ)) ∧ (1 + B) ^ N = 1 + B * γ := by
  have h1B : 1 + B ∈ w271546 p dep K 1 2 :=
    Submodule.add_mem _ (w282860 w504994 (by norm_num)) hB
  induction N with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    obtain ⟨γ, hγ, e⟩ := ih
    refine ⟨γ + (1 + B) ^ N, Submodule.add_mem _ (w282860 hγ (by push_cast; linarith))
      (w282860 (w539713 h1B N) (by push_cast; linarith)), ?_⟩
    linear_combination e

private theorem w481887 {S T C V B : v129527 K dep} (hS : S ∈ w271546 p dep K 1 1)
    (hT : T ∈ w271546 p dep K 1 1)
    (hC : C ∈ w271546 p dep K 1 1) (hV : V ∈ w271546 p dep K 1 1) (hB : B = S * T + C * V - 1) (a G : ℕ) :
    ∃ α β γ : v129527 K dep, α ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
        β ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧
      γ ∈ w271546 p dep K 1 (2 * ((a : ℝ) + G)) ∧ 1 = T ^ a * α + V ^ G * β + B * γ := by
  have hx : S * T + C * V ∈ w271546 p dep K 1 2 :=
    Submodule.add_mem _ (w282860 (w294710 hS hT) (by norm_num))
        (w282860 (w294710 hC hV) (by norm_num))
  have hB' : B ∈ w271546 p dep K 1 2 := by
    rw [hB]
    exact Submodule.sub_mem _ hx (w282860 w504994 (by norm_num))
  obtain ⟨α, β, hα, hβ, e₁⟩ := w198412 hS hT hC hV a G
  obtain ⟨γ, hγ, e₂⟩ := w080378 hB' (a + G)
  refine ⟨α, β, -γ, hα, hβ, Submodule.neg_mem _ (w282860 hγ (by push_cast; linarith)), ?_⟩
  have e₃ : S * T + C * V = 1 + B := by rw [hB]; ring
  rw [e₃] at e₁
  linear_combination e₁ - e₂

private theorem w693008 (v : v973332 dep) (k : ℕ) (hk : (k : ℝ) * w269440 p v ≤ 1) :
    (X v ^ k : v129527 K dep) ∈ w271546 p dep K 1 1 := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  unfold v957260
  rw [Finsupp.weight_single, nsmul_eq_mul]
  simpa using hk

end w630204

section place
variable {ι φ : Type} {s n : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

private theorem w999666 (hn : 0 < n) (l : w056039 ι φ s) :
    (w317477 p (fun _ : w056039 ι φ s => n) K l).coeff 0 =
        X (⟨(l, 0), hn⟩ : v973332 fun _ : w056039 ι φ s => n) := by
  simp only [w317477, WittVector.coeff_mk]
  exact dif_pos hn

private theorem w380712 (hn : 0 < n) (l : w056039 ι φ s) :
    (X (⟨(l, 0), hn⟩ : v973332 fun _ : w056039 ι φ s => n) ^ p ^ (n - 1) : v129527 K fun _ : w056039 ι φ s => n) ∈
      w271546 p (fun _ : w056039 ι φ s => n) K 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine w693008 _ _ (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show ((p ^ (m + 1 - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) = 1
  rw [Nat.add_sub_cancel, zero_add, pow_one, pow_succ]
  push_cast
  field_simp

end place

theorem w775501 : w861151 := by
  intro ι κ φ _ _ _ n s k hn τ ρ u p _ j f a G
  haveI : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  haveI : CharP (v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ (w080701.w702044 p)) p
  haveI : ExpChar (v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n) p :=
      ExpChar.prime (Fact.out : p.Prime)
  let x : w056039 ι φ s → v129527 (w080701.w702044 p) fun _ : w056039 ι φ s => n :=
    fun l => X (⟨(l, 0), hn⟩ : v973332 fun _ : w056039 ι φ s => n)
  have w640775 : w199037 p _ (w080701.w702044 p) (X (w147868 j f 0)) = x (w147868 j f 0) ^ p ^ (n - 1) := by
    rw [w199037, aeval_X, w999666 p (w080701.w702044 p) hn]
    rfl
  have w108427 : w858058 p (w080701.w702044 p) n hn = x w568198 ^ p ^ (n - 1) := rfl
  have w712491 : w913770 (s := s) n k τ ρ u (Sum.inr ((j, f), 1)) =
      X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1 := rfl
  have hcoeff : (w307856 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
      x (w147868 j f 2) * x w568198 + x (w147868 j f 3) * x (w147868 j f 0) - 1 := by
    have e : (w307856 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0 =
        WittVector.constantCoeff (aeval (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p))
          (X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1 :
              MvPolynomial (w056039 ι φ s) ℤ)) := by
      rw [w307856, w712491]
      rfl
    rw [e]
    simp only [map_sub, map_add, map_mul, map_one, aeval_X]
    have hc : ∀ l, WittVector.constantCoeff
        (w317477 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) l) = x l :=
      fun l => w999666 p (w080701.w702044 p) hn l
    rw [hc, hc, hc, hc]
  have hB : ((w307856 (s := s) p n k τ ρ u (Sum.inr ((j, f), 1))).coeff 0) ^ p ^ (n - 1) =
      x (w147868 j f 2) ^ p ^ (n - 1) * w858058 p (w080701.w702044 p) n hn +
        x (w147868 j f 3) ^ p ^ (n - 1) * w199037 p _ (w080701.w702044 p) (X (w147868 j f 0)) - 1 := by
    rw [hcoeff, w640775, w108427, sub_pow_char_pow, add_pow_char_pow, mul_pow, mul_pow, one_pow]
  have hx : ∀ l, x l ^ p ^ (n - 1) ∈ w271546 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) 1 1 :=
    fun l => w380712 p (w080701.w702044 p) hn l
  have hT : w858058 p (w080701.w702044 p) n hn ∈ w271546 p (fun _ : w056039 ι φ s => n)
      (w080701.w702044 p) 1 1 := hx w568198
  have hV : w199037 p _ (w080701.w702044 p) (X (w147868 j f 0)) ∈ w271546 p (fun _ : w056039 ι φ s => n)
      (w080701.w702044 p) 1 1 := by
    rw [w640775]
    exact hx _
  exact w481887 (hx _) hT (hx _) hV hB a G

end w439130.E.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)

theorem w689686 (m : ℕ) :
    w544844 (φ := φ) (s := s) p n k τ (Finsupp.single (v356603 n hn) m) = m := by
  unfold w544844
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [v356603, w568198, w562748]

theorem w380653 (a b : v174850 (fun _ : w056039 ι φ s => n)) :
    w544844 p n k τ (a + b) = w544844 p n k τ a + w544844 p n k τ b := by
  unfold w544844
  exact map_add _ a b

theorem w981591 (F : v129527 K (fun _ : w056039 ι φ s => n))
    (S : Finset (v174850 (fun _ : w056039 ι φ s => n)))
    (hS : F.support ⊆ S) :
    w904492 p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a))
        (F.coeff a) := by
  unfold w904492
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]

theorem w588248 (F G : v129527 K (fun _ : w056039 ι φ s => n)) :
    w904492 p K n k hn τ N (F + G) = w904492 p K n k hn τ N F + w904492 p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1,
        notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [w981591 p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    w981591 p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    w981591 p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]

theorem w028274 (c : K) (F : v129527 K (fun _ : w056039 ι φ s => n)) :
    w904492 p K n k hn τ N (c • F) = c • w904492 p K n k hn τ N F := by
  rw [w981591 p K n k hn τ N (c • F) F.support support_smul, w904492, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]

def w904492.v335044 : v129527 K (fun _ : w056039 ι φ s => n) →ₗ[K] v129527 K (fun _ : w056039 ι φ s => n) where
  toFun := w904492 p K n k hn τ N
  map_add' := w588248 p K n k hn τ N
  map_smul' := w028274 p K n k hn τ N

theorem w595468 {α : Type*} (S : Finset α) (f : α → v129527 K (fun _ : w056039 ι φ s => n)) :
    w904492 p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, w904492 p K n k hn τ N (f i) :=
  map_sum (w904492.v335044 p K n k hn τ N) f S

theorem w000143 (b : v174850 (fun _ : w056039 ι φ s => n)) (c : K) :
    w904492 p K n k hn τ N (monomial b c) = monomial
        (b + Finsupp.single (v356603 n hn) (N - w544844 p n k τ b)) c := by
  classical
  rw [w981591 p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton,
      MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem w323204 (F : v129527 K (fun _ : w056039 ι φ s => n))
    (S : Set (v174850 (fun _ : w056039 ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a) ∈ S) :
    w904492 p K n k hn τ N F ∈ restrictSupport K S := by
  unfold w904492
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha

theorem w692740 {F : v129527 K (fun _ : w056039 ι φ s => n)} (hF : F ∈ w713174 p K n k τ N)
    {a : v174850 (fun _ : w056039 ι φ s => n)} (ha : a ∈ F.support) : w544844 p n k τ a ≤ N := by
  unfold w713174 at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)

theorem w712910 (N' : ℕ) {F G : v129527 K (fun _ : w056039 ι φ s => n)} (hF : F ∈ w713174 p K n k τ N)
    (hG : G ∈ w713174 p K n k τ N') :
    w904492 p K n k hn τ (N + N') (F * G) = w904492 p K n k hn τ N F * w904492 p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support,
      monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, w981591 p K n k hn τ N F F.support subset_rfl,
    w981591 p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [w595468, w000143]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := w692740 p K n k τ N hF ha
  have h2 := w692740 p K n k τ N' hG hb
  rw [monomial_mul, w380653,
    show N + N' - (w544844 p n k τ a + w544844 p n k τ b) =
        (N - w544844 p n k τ a) + (N' - w544844 p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel

theorem w118094 : w904492 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (v356603 n hn) ^ N := by
  rw [← C_1, C_apply, w000143, X_pow_eq_monomial]
  congr 1
  simp [w544844]

theorem w986761 {F : v129527 K (fun _ : w056039 ι φ s => n)} (hF : F ∈ w713174 p K n k τ N) :
    w904492 p K n k hn τ N F ∈ w067364 p K n k τ N := by
  unfold w067364
  refine w323204 p K n k hn τ N F _ fun a ha => ?_
  show w544844 p n k τ (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) = N
  rw [w380653, w689686]
  have := w692740 p K n k τ N hF ha
  omega

theorem w838944 (ω : w056039 ι φ s → ℝ) (a : v174850 (fun _ : w056039 ι φ s => n)) (m : ℕ) :
    v957260 p ω (a + Finsupp.single (v356603 n hn) m) =
            v957260 p ω a + m * (ω w568198 * w269440 p (v356603 (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold v957260
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl

theorem w630300 : w269440 p (v356603 (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [w269440, v356603, zero_add, pow_one]
  rw [hpn]
  field_simp

theorem w453763 {F : v129527 K (fun _ : w056039 ι φ s => n)} (d : ℝ) (hF : F ∈ w271546 p _ K 1 d) :
    w904492 p K n k hn τ N F ∈ w271546 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold w271546 at hF ⊢
  refine w323204 p K n k hn τ N F _ fun a ha => ?_
  have h1 : v957260 p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show v957260 p 1 (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [w838944, w630300 p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - w544844 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - w544844 p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith

theorem w732742 {F : v129527 K (fun _ : w056039 ι φ s => n)} (d : ℝ)
    (hF : F ∈ w271546 p _ K (w077719 (ι := ι) (φ := φ) (s := s)) d) :
    w904492 p K n k hn τ N F ∈ w271546 p _ K (w077719 (ι := ι) (φ := φ) (s := s)) d := by
  unfold w271546 at hF ⊢
  refine w323204 p K n k hn τ N F _ fun a ha => ?_
  have h1 : v957260 p w077719 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show v957260 p w077719 (a + Finsupp.single (v356603 n hn) (N - w544844 p n k τ a)) ≤ d
  have h0 : w077719 (ι := ι) (φ := φ) (s := s) w568198 = 0 := rfl
  rw [w838944, h0, zero_mul, mul_zero, add_zero]
  exact h1

include hn in
theorem w250995 (a : v174850 (fun _ : w056039 ι φ s => n)) :
    v957260 p (w183838 n k τ) a = (w544844 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [v957260, w544844, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : w183838 n k τ l = (w562748 n k τ l : ℝ) := by rcases l with l | u | q <;> simp [w183838, w562748]
  simp only [w269440, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp

include hn in
theorem w065528 (F : v129527 K (fun _ : w056039 ι φ s => n)) (E : ℕ) :
    F ∈ w271546 p _ K (w183838 n k τ) E ↔ F ∈ w713174 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have w181343 : {a : v174850 (fun _ : w056039 ι φ s => n) | v957260 p (w183838 n k τ) a ≤ (E : ℝ)} =
      {a | w544844 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, w250995 p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold w271546 w713174
  rw [w181343]

theorem w355589 (e : v174850 (fun _ : w056039 ι φ s => n)) (he : e (v356603 n hn) = 0) (m : ℕ)
    (c : K) :
    w754557 K n hn (monomial (e + Finsupp.single (v356603 n hn) m) c) = monomial e c := by
  have h1 : w754557 K n hn (X (v356603 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [w754557]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold w754557
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v w573381 => ?_
  have hv' : v ≠ v356603 n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp w573381) he
  simp [hv']

theorem w937722 {G : v129527 K (fun _ : w056039 ι φ s => n)} (hG : G ∈ w067364 p K n k τ N) :
    w904492 p K n k hn τ N (w754557 K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, w544844 p n k τ b = N := fun b hb => by
    unfold w067364 at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, w595468]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := w380653 p n k τ (b.erase (v356603 n hn)) (Finsupp.single (v356603 n hn) (b (v356603 n hn)))
  rw [Finsupp.erase_add_single, w689686, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (v356603 n hn) + Finsupp.single (v356603 n hn) (b (v356603 n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [w355589 K n hn _ Finsupp.erase_same, w000143,
    show N - w544844 p n k τ (b.erase (v356603 n hn)) = b (v356603 n hn) by omega]

end

theorem w929246 : w737806 := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_,
      fun E => ?_,
    fun hG => ?_⟩
  · exact w712910 p K n k hn τ N N' hF hG
  · exact w118094 p K n k hn τ N'
  · exact w588248 p K n k hn τ N F G
  · exact w028274 p K n k hn τ N c F
  · exact w986761 p K n k hn τ N hF
  · exact w453763 p K n k hn τ N d hF
  · exact w732742 p K n k hn τ N d hF
  · exact w065528 p K n k hn τ F E
  · exact w937722 p K n k hn τ N hG

end w439130.E.w735106

end

end
