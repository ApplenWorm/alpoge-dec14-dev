module
public import P.M67784

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w360855
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem w504630 (l : Fin 7) : w949607 (m + 1) l ≤ m + 1 := by unfold w949607; split_ifs <;> omega

theorem w105012 (l : Fin 7) : 0 < w949607 (m + 1) l := by unfold w949607; split_ifs <;> omega

def v859285 (m : ℕ) (l : Fin 7) : v973332 (w949607 (m + 1)) := ⟨(l, 0), w105012 l⟩

omit [Fact p.Prime] in
theorem w390454 (l : Fin 7) : (w317477 p (w949607 (m + 1)) K l).coeff 0 = X (v859285 m l) := by
  simp [w317477, v859285, w105012 l]

omit [Fact p.Prime] in
theorem w936081 (i : Fin 2) : v602423 p K m (w199037 p _ K (X i)) = X (v859285 m (i.castLE (by norm_num))) ^ p ^ m := by
  have hb : w199037 p (w158898 2 (m + 1)) K (X i) = X ⟨(i, 0), Nat.succ_pos m⟩ ^ p ^ m := by
    simp [w199037, w317477]
  rw [hb, map_pow]
  congr 1
  rw [v602423, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  fin_cases i <;> exact w390454 _

theorem w729758 (z : Fin 7 → ℤ) (l : Fin 7) :
    v159054 _ K (w664217 p K z) (X (v859285 m l)) = (z l : v129527 K (w949607 (m + 1))) + X (v859285 m l) := by
  rw [v159054, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  show ((w300491.map (C : K →+* v129527 K (w949607 (m + 1))) (w664217 p K z) + w317477 p (w949607 (m + 1)) K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, w390454]
  congr 1
  show C (WittVector.constantCoeff (z l : WittVector p K)) = _
  rw [map_intCast, map_intCast]

theorem w860778 [CharP K p] (z : Fin 7 → ℤ) (l : Fin 7) :
    v159054 _ K (w664217 p K z) (X (v859285 m l) ^ p ^ m) = (z l : v129527 K (w949607 (m + 1))) + X (v859285 m l) ^ p ^ m := by
  rw [map_pow, w729758, add_pow_char_pow]
  congr 1
  have h := congrArg (ZMod.castHom (dvd_refl p) (v129527 K (w949607 (m + 1))))
    (ZMod.pow_card_pow (p := p) (n := m) (z l : ZMod p))
  simpa only [map_pow, map_intCast] using h

private theorem w382667 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : v973332 dep) (k : ℕ) :
    (X v ^ k : v129527 K dep) ∈ w548977 p dep K ω (k * (ω v.1.1 * w269440 p v)) := by
  rw [X_pow_eq_monomial, w423200]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [v957260, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem w845192 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ θ : ℝ} {Q : v129527 K dep}
    (h : Q ∈ w548977 p dep K ω γ) (ht : θ < γ) : Q ∈ w518310 p dep K ω θ :=
  w230301.2 fun a ha => by rw [w423200.1 h a ha]; exact ht

private theorem w246764 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ δ : ℝ} {Q : v129527 K dep}
    (h : Q ∈ w548977 p dep K ω γ) (hγ : γ ≤ δ) : Q ∈ w271546 p dep K ω δ :=
  w606670.2 fun a ha => (w423200.1 h a ha).le.trans hγ

private theorem w023679 {σ ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} (g : σ → v129527 K dep) (w : σ → ℝ)
    (hg : ∀ s, g s ∈ w271546 p dep K ω (w s)) {P : MvPolynomial σ K} {γ : ℝ}
    (hP : ∀ a ∈ P.support, (a.sum fun s c => (c : ℝ) * w s) ≤ γ) : aeval g P ∈ w271546 p dep K ω γ := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ (w606670.2 fun b hb => (w606670.1 ?_ b hb).trans (hP a ha))
  simp only [Finsupp.prod, Finsupp.sum]
  induction a.support using Finset.induction_on with
  | empty => simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact w294710 (w539713 (hg s) _) ih

private theorem w004881 (ω : Fin 7 → ℝ) {l : Fin 7} (hl : l ≠ 6) :
    (X (v859285 m l) ^ p ^ m : v129527 K (w949607 (m + 1))) ∈ w548977 p _ K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := w382667 (p := p) (K := K) ω (v859285 m l) (p ^ m)
  have key : ((p ^ m : ℕ) : ℝ) * (ω (v859285 m l).1.1 * w269440 p (v859285 m l)) = ω l := by
    simp only [v859285, w269440, w949607, hl, ↓reduceIte, zero_add, Nat.cast_pow]
    field_simp
    ring
  rwa [key] at h

theorem w484641 {l : Fin 7} (hl : l ≠ 6) : (X (v859285 m l) ^ p ^ m : v129527 K (w949607 (m + 1))) ∈ w548977 p _ K 1 1 :=
  w004881 1 hl

theorem w173870 {f : MvPolynomial (Fin 2) K} {δ : ℕ} (hf : f.IsHomogeneous δ) {ω : Fin 7 → ℝ} {τ : ℝ}
    (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) : v602423 p K m (w199037 p _ K f) ∈ w271546 p _ K ω (τ * δ) := by
  have e := congrArg (· f) (aeval_unique ((v602423 p K m).comp (w199037 p (w158898 2 (m + 1)) K)))
  simp only [AlgHom.comp_apply] at e
  rw [e]
  refine w023679 _ (fun _ => τ) (fun i => ?_) fun a ha => ?_
  · show v602423 p K m (w199037 p _ K (X i)) ∈ _
    rw [w936081]
    have hl : i.castLE (by norm_num : 2 ≤ 7) ≠ 6 := by fin_cases i <;> decide
    refine w246764 (w004881 ω hl) ?_
    fin_cases i
    · exact h0
    · exact h1
  · have hd := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hd
    rw [← hd, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem w684752 {γ : ℝ} {P : v129527 K (w158898 2 (m + 1))} (h : P ∈ w271546 p _ K 1 γ) : v602423 p K m P ∈ w271546 p _ K 1 γ := by
  rw [v602423, ev]
  refine w023679 _ (fun v => w269440 p v) (fun v => ?_) fun a ha => ?_
  · obtain ⟨⟨i, j⟩, hj⟩ := v
    have hd : w949607 (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) = m + 1 := by fin_cases i <;> rfl
    have hj' : j < w949607 (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) := by rw [hd]; exact hj
    have hu : ![w317477 p (w949607 (m + 1)) K 0, w317477 p (w949607 (m + 1)) K 1] i =
        w317477 p (w949607 (m + 1)) K (i.castLE (by norm_num)) := by fin_cases i <;> rfl
    have h := w382667 (p := p) (K := K) (1 : Fin 7 → ℝ) ⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ 1
    rw [pow_one, Nat.cast_one, Pi.one_apply, one_mul, one_mul] at h
    refine w246764 (γ := w269440 p (⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ : v973332 (w949607 (m + 1)))) ?_ (le_of_eq ?_)
    · show (![w317477 p (w949607 (m + 1)) K 0, w317477 p (w949607 (m + 1)) K 1] i).coeff j ∈ _
      rw [hu]
      simpa only [w317477, WittVector.coeff_mk, hj', ↓reduceDIte] using h
    · simp only [w269440, hd, w158898]
  · simpa [v957260, Finsupp.weight_apply] using w606670.1 h a ha

theorem w824913 {ω : Fin 7 → ℝ} (h : ω 6 = 1) : (X (v859285 m 6) : v129527 K (w949607 (m + 1))) ∈ w548977 p _ K ω 1 := by
  have hx := w382667 (p := p) (K := K) ω (v859285 m 6) 1
  have key : ((1 : ℕ) : ℝ) * (ω (v859285 m 6).1.1 * w269440 p (v859285 m 6)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp only [v859285, w269440, w949607, ↓reduceIte, h, zero_add, pow_one, Nat.cast_one, one_mul]
    exact div_self hp
  rwa [key, pow_one] at hx

variable (p K m) in
def w687699 (v : Fin 3) : v129527 K (w949607 (m + 1)) := v602423 p K m (w199037 p _ K (![X 0, X 1, X 0 + X 1] v)) - X (v859285 m 6)

theorem w152252 (v : Fin 3) : w687699 p K m v ∈ w548977 p _ K 1 1 := by
  have w911673 : (X (v859285 m 6) : v129527 K (w949607 (m + 1))) ∈ w548977 p _ K 1 1 := w824913 rfl
  have hx : ∀ i : Fin 2, v602423 p K m (w199037 p _ K (X i)) ∈ w548977 p _ K 1 1 := fun i => by
    rw [w936081]
    exact w484641 (by fin_cases i <;> decide)
  fin_cases v
  · exact Submodule.sub_mem _ (hx 0) w911673
  · exact Submodule.sub_mem _ (hx 1) w911673
  · refine Submodule.sub_mem _ ?_ w911673
    show v602423 p K m (w199037 p _ K (X 0 + X 1)) ∈ _
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx 0) (hx 1)

theorem w186520 [CharP K p] (v : Fin 3) (z : Fin 2 → ℤ) :
    v159054 _ K (w664217 p K (w660062 v z)) (w687699 p K m v) = w687699 p K m v := by
  have hx : ∀ i : Fin 2, v159054 _ K (w664217 p K (w660062 v z)) (v602423 p K m (w199037 p _ K (X i))) =
      ((z i : ℤ) : v129527 K (w949607 (m + 1))) + v602423 p K m (w199037 p _ K (X i)) := fun i => by
    rw [w936081, w860778]
    congr 2
    fin_cases i <;> fin_cases v <;> rfl
  have w911673 : v159054 _ K (w664217 p K (w660062 v z)) (X (v859285 m 6)) =
      ((![z 0, z 1, z 0 + z 1] v : ℤ) : v129527 K (w949607 (m + 1))) + X (v859285 m 6) := w729758 _ 6
  unfold w687699
  rw [map_sub, w911673]
  fin_cases v <;> simp at hx ⊢
  all_goals simp [hx]
  all_goals ring

theorem w823710 [CharP K p] (v : Fin 3) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    w687699 p K m v ^ i ∈ w935308 p K m v θ := by
  have h1 : (w502878 (Finset.univ : Finset (Fin 7)) : Fin 7 → ℝ) = 1 := funext fun l => by simp [w502878]
  rw [w935308]
  refine (Submodule.mem_iInf _).2 fun z => ?_
  show v159054 _ K (w664217 p K (w660062 v z)) (w687699 p K m v ^ i) ∈ w518310 p _ K (w502878 Finset.univ) θ
  rw [map_pow, w186520, h1]
  exact w845192 (by simpa using w595802 (w152252 (p := p) (K := K) (m := m) v) i) hi

theorem w123206 {v : Fin 3} {θ : ℝ} {Q : v129527 K (w949607 (m + 1))} (h : Q ∈ w935308 p K m v θ)
    (R : v129527 K (w949607 (m + 1))) : Q * R ∈ w935308 p K m v θ := by
  rw [w935308] at h ⊢
  exact (Submodule.mem_iInf _).2 fun z =>
    w270185 (w014659 _) ((Submodule.mem_iInf _).1 h z) R

theorem w346133 [CharP K p] (v : Fin 3) {G : ℕ} {θ g σ N : ℝ} (hg : g + θ < G) (hN : G + σ ≤ N)
    {W : v129527 K (w949607 (m + 1))} (hW : W ∈ w240864 p _ K 1 σ) :
    v602423 p K m (w199037 p _ K (![X 0, X 1, X 0 + X 1] v)) ^ G * W ∈
      (w935308 p K m v θ ⊓ w722469 p _ K N) ⊔ (w518310 p _ K (w502878 {6}) g ⊓ w722469 p _ K N) := by
  have hL : v602423 p K m (w199037 p _ K (![X 0, X 1, X 0 + X 1] v)) = w687699 p K m v + X (v859285 m 6) := by
    rw [w687699, sub_add_cancel]
  have w911673 : (X (v859285 m 6) : v129527 K (w949607 (m + 1))) ∈ w548977 p _ K 1 1 := w824913 rfl
  have w458281 : (X (v859285 m 6) : v129527 K (w949607 (m + 1))) ∈ w548977 p _ K (w502878 {6}) 1 := w824913 (by simp [w502878])
  rw [hL, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have w307818 : i ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show w687699 p K m v ^ i * X (v859285 m 6) ^ (G - i) * (G.choose i : v129527 K (w949607 (m + 1))) * W =
    G.choose i • (w687699 p K m v ^ i * (X (v859285 m 6) ^ (G - i) * W)) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : w687699 p K m v ^ i * (X (v859285 m 6) ^ (G - i) * W) ∈ w722469 p _ K N := by
    have h1 := w888703 (w246764 (w595802 (w152252 (p := p) (K := K) (m := m) v) i) le_rfl)
      (w888703 (w246764 (w595802 w911673 (G - i)) le_rfl) hW)
    refine w516864.2 fun a ha => (w516864.1 h1 a ha).trans_le ?_
    rw [Nat.cast_sub w307818]
    linarith
  by_cases hθ : θ < i
  · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨w123206 (w823710 v hθ) _, hT⟩)
  ·
    replace hθ := not_lt.1 hθ
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨?_, hT⟩)
    rw [mul_left_comm]
    have hg' : g < ((G - i : ℕ) : ℝ) * 1 := by
      rw [Nat.cast_sub w307818]
      linarith
    have hR : w687699 p K m v ^ i * W ∈ w360719 p _ K (w502878 {6}) 0 :=
      w910113.2 fun a _ => w073840 (w014659 _) a
    have h := w545178 (w845192 (w595802 w458281 (G - i)) hg') hR
    rwa [add_zero] at h

end w357961.w560388.w846893.w360855
