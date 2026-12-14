module
public import P.M96165
public import P.M17470

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {w103486 : ι' → ℕ} {K : Type} [CommRing K]

theorem w412098 (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem w349893 {ν ω ω' : ι → ℝ} (hν : ∀ l, 0 ≤ ν l) (h : ∀ l, ν l = 0 → ω l ≤ ω' l)
    {a : v174850 dep} (ha : v957260 p ν a = 0) : v957260 p ω a ≤ v957260 p ω' a := by
  rw [w412098] at ha
  rw [w412098, w412098]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg (a v)) (mul_nonneg (hν v.1.1) (w267481 (p := p) v).le)).1 ha
  refine Finset.sum_le_sum fun v w573381 => ?_
  have hav : (0 : ℝ) < a v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 w573381))
  have h0 : ν v.1.1 = 0 := by
    rcases mul_eq_zero.1 (hz v w573381) with h1 | h1
    · exact absurd h1 hav.ne'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (w267481 (p := p) v).ne'
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ h0) (w267481 (p := p) v).le) hav.le

theorem w625944 (c : ℝ) (ω : ι → ℝ) (a : v174850 dep) : v957260 p (fun l => c * ω l) a = c * v957260 p ω a := by
  rw [w412098, w412098, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem w312868 {ω : ι → ℝ} {v : v973332 dep} {γ : ℝ} (h : ω v.1.1 * w269440 p v ≤ γ) :
    (X v : v129527 K dep) ∈ w271546 p dep K ω γ :=
  w606670.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, v957260, Finsupp.weight_single, one_smul]
    exact h

theorem w624497 {ω : ι → ℝ} {v : v973332 dep} {γ : ℝ} (h : γ ≤ ω v.1.1 * w269440 p v) :
    (X v : v129527 K dep) ∈ w360719 p dep K ω γ :=
  w910113.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, v957260, Finsupp.weight_single, one_smul]
    exact h

theorem w206469 {ω : ι → ℝ} {ω' : ι' → ℝ} {g : v973332 dep → v129527 K w103486}
    (hg : ∀ v, g v ∈ w271546 p w103486 K ω' (ω v.1.1 * w269440 p v)) {Q : v129527 K dep} {γ : ℝ}
    (hQ : Q ∈ w271546 p dep K ω γ) : aeval g Q ∈ w271546 p w103486 K ω' γ := by
  classical
  have w728137 : ∀ (a : v174850 dep) (s : Finset (v973332 dep)),
      ∏ v ∈ s, g v ^ a v ∈ w271546 p w103486 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * w269440 p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using w539713 (Submodule.zero_mem (w271546 p w103486 K ω' 0)) 0
    | insert v s w573381 ih =>
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
      exact w294710 (w539713 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w606670.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (w606670.1 (w728137 a a.support) b hb).trans
    ((w412098 ω a).symm.trans_le (w606670.1 hQ a ha))

theorem w134465 {ω : ι → ℝ} {ω' : ι' → ℝ} {g : v973332 dep → v129527 K w103486}
    (hg : ∀ v, g v ∈ w360719 p w103486 K ω' (ω v.1.1 * w269440 p v)) {Q : v129527 K dep} {γ : ℝ}
    (hQ : Q ∈ w360719 p dep K ω γ) : aeval g Q ∈ w360719 p w103486 K ω' γ := by
  classical
  have w728137 : ∀ (a : v174850 dep) (s : Finset (v973332 dep)),
      ∏ v ∈ s, g v ^ a v ∈ w360719 p w103486 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * w269440 p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using w034142 (Submodule.zero_mem (w360719 p w103486 K ω' 0)) 0
    | insert v s w573381 ih =>
      rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
      exact w262550 (w034142 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w910113.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (w910113.1 hQ a ha).trans
    ((w412098 ω a).trans_le (w910113.1 (w728137 a a.support) b hb))

theorem w181729 {n : ℕ} (ω : Option (Fin 3) → ℝ) (a : v174850 fun _ : Option (Fin 3) => n) :
    v957260 p ω a = ω none * ((w731930 p a none : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 0) * ((w731930 p a (some 0) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 1) * ((w731930 p a (some 1) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 2) * ((w731930 p a (some 2) : ℝ) * p / (p : ℝ) ^ n) := by
  rw [w723958, Fintype.sum_option, Fin.sum_univ_three]
  ring

end Degrees

section Relation

def w113915 (d R : ℕ) : w502142 R → ℕ := fun l =>
  if l = Sum.inl 2 then d else if l = Sum.inl 0 ∨ l = Sum.inl 1 then 1 else 0

def w838873 (R : ℕ) : w502142 R → ℕ := fun l =>
  if l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 then 0 else 1

theorem w104831 {R : ℕ} {l : w502142 R} (h : (w838873 R l : ℝ) = 0) :
    l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 := by
  by_contra hc
  simp only [w838873, if_neg hc] at h
  norm_num at h

theorem w598180 {R c e : ℕ} (w : w502142 R → ℕ)
    (hxy : ∀ i, w (w173391 R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) : IsWeightedHomogeneous w (rename (w173391 R) F) e := by
  classical
  have hinj : Function.Injective (w173391 R) := fun i j h => by
    simp only [w173391, Sum.inl.injEq, Fin.castSucc_inj] at h
    exact h
  intro b hb
  have hb' : b ∈ (rename (w173391 R) F).support := mem_support_iff.2 hb
  rw [support_rename_of_injective hinj, Finset.mem_image] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun b => zero_smul ℕ (w b)) (fun b m₁ m₂ => add_smul m₁ m₂ (w b)),
    ← hF (mem_support_iff.1 ha), Finsupp.weight_apply]
  exact Finsupp.sum_congr fun i _ => by rw [hxy i]

theorem w558937 {R c e : ℕ} (w : w502142 R → ℕ) (hm : w (Sum.inl 2) = e)
    (hxy : ∀ i, w (w173391 R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) :
    IsWeightedHomogeneous w (w549034 F R (Sum.inl 0)) e := by
  have h0 : w549034 F R (Sum.inl 0) = X (Sum.inl 2) - rename (w173391 R) F := rfl
  rw [h0]
  have hX : IsWeightedHomogeneous w (X (Sum.inl 2) : MvPolynomial (w502142 R) ℤ) e := by
    rw [← hm]
    exact isWeightedHomogeneous_X ℤ w _
  exact hX.sub (w598180 w hxy hF)

theorem w744149 {p : ℕ} [Fact p.Prime] {n d R j : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hj : j < n) {a : v174850 fun _ : w502142 R => n}
    (ha : a ∈ ((w881762 p n R F (Sum.inl 0)).coeff j).support) :
    v957260 p (fun l => (w113915 d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
      v957260 p (fun l => (w838873 R l : ℝ)) a = 0 := by
  have hx : ∀ i, w113915 d R (w173391 R i) = 1 := by
    intro i
    fin_cases i <;> simp [w113915, w173391]
  have hx0 : ∀ i, w838873 R (w173391 R i) = 0 := by
    intro i
    fin_cases i <;> simp [w838873, w173391]
  have hF0 : IsWeightedHomogeneous (fun _ => (0 : ℕ)) F 0 := fun b _ => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have h1 := w949844 p (w502142 R) (w113915 d R) n d j (w549034 F R (Sum.inl 0))
    (w558937 (w113915 d R) (by simp [w113915]) hx hF) hj
  have h2 := w949844 p (w502142 R) (w838873 R) n 0 j (w549034 F R (Sum.inl 0))
    (w558937 (w838873 R) (by simp [w838873]) hx0 hF0) hj
  refine ⟨w423200.1 h1 a ha, ?_⟩
  have := w423200.1 h2 a ha
  simpa using this

end Relation

theorem w654091 : w811716 := by
  classical
  intro p _ n d t R F Q E lam s M τ hd hF w605702 hM w040810 w727940 w770460 hQ
  obtain ⟨w374189, hg⟩ := Submodule.mem_inf.1 hQ
  obtain ⟨hE, w575453⟩ := Submodule.mem_inf.1 w374189
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hw0, hw1, w503105, w466624⟩ : w501474 d none = d ∧ w501474 d (some 0) = 1 ∧ w501474 d (some 1) = 1 ∧
      w501474 d (some 2) = d := by simp [w501474]
  obtain ⟨hm0, hm1, w304552, w078760⟩ : w202801 none = 1 ∧ w202801 (some 0) = 0 ∧ w202801 (some 1) = 0 ∧
      w202801 (some 2) = 1 := by simp [w202801]
  obtain ⟨hg0, hg1, hg2, hg3⟩ : w763860 none = 1 ∧ w763860 (some 0) = 0 ∧ w763860 (some 1) = 0 ∧
      w763860 (some 2) = 0 := by simp [w763860]
  have hr0 : (w113915 d R (Sum.inl 0) : ℝ) = 1 := by simp [w113915]
  have hr1 : (w113915 d R (Sum.inl 1) : ℝ) = 1 := by simp [w113915]
  have w367731 : (w113915 d R (Sum.inl 2) : ℝ) = d := by simp [w113915]
  have w220781 : ∀ l, (0 : ℝ) ≤ w838873 R l := fun l => Nat.cast_nonneg _
  have hx0 : w982302 R 0 = Sum.inl 0 := rfl
  have hx1 : w982302 R 1 = Sum.inl 1 := rfl
  have hx2 : w982302 R 2 = Sum.inl 2 := rfl
  have w295639 : ∀ a ∈ Q.support, ∃ w599387 w744651 T1 w074002 : ℝ, 0 ≤ w599387 ∧ 0 ≤ w744651 ∧ 0 ≤ T1 ∧ 0 ≤ w074002 ∧
      E = d * w599387 + w744651 + T1 + d * w074002 ∧ (t : ℝ) ≤ w599387 + w074002 ∧ w599387 < 1 ∧
      ∀ ω : Option (Fin 3) → ℝ, v957260 p ω a = ω none * w599387 + ω (some 0) * w744651 + ω (some 1) * T1 + ω (some 2) * w074002 := by
    intro a ha
    have hT : ∀ ω : Option (Fin 3) → ℝ, _ := fun ω => w181729 (p := p) ω a
    have h1 := w423200.1 hE a ha
    have h2 := w910113.1 w575453 a ha
    have h3 := w516864.1 hg a ha
    rw [hT, hw0, hw1, w503105, w466624] at h1
    rw [hT, hm0, hm1, w304552, w078760] at h2
    rw [hT, hg0, hg1, hg2, hg3] at h3
    refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, by linarith, by linarith,
      by linarith, hT⟩
  have hrel : ∀ (j : ℕ) (hj : j < n) (a : v174850 fun _ : w502142 R => n),
      a ∈ ((w881762 p n R F (Sum.inl 0)).coeff j).support →
      v957260 p (fun l => (w113915 d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
        v957260 p (fun l => (w838873 R l : ℝ)) a = 0 :=
    fun j hj a ha => w744149 hF hj ha
  rw [w498093]
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  ·
    refine w206469 (ω := w501474 d) ?_ (w606670.2 fun a ha => (w423200.1 hE a ha).le)
    rintro ⟨⟨_ | i, j⟩, hj⟩
    · refine w606670.2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := hrel j hj a ha
      have hle := w349893 (ω := 1) (ω' := fun l => (w113915 d R l : ℝ)) w220781
        (fun l hl => by
          rcases w104831 hl with rfl | rfl | rfl
          · rw [hr0]; rfl
          · rw [hr1]; rfl
          · rw [w367731]; exact hd') h2
      rw [h1] at hle
      refine hle.trans (le_of_eq ?_)
      show (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = w501474 d none * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
      rw [hw0]
      ring
    · refine w312868 (mul_le_mul_of_nonneg_right ?_ (w267481 _).le)
      show (1 : ℝ) ≤ w501474 d (some i)
      have a2 : (1 : ℝ) ≤ w501474 d (some 2) := by rw [w466624]; exact hd'
      fin_cases i <;> first | exact hw1.ge | exact w503105.ge | exact a2
  ·
    refine w206469 (ω := fun l => (1 + s) * lam * w501474 d l - lam * ((1 + s) * d - M) * w202801 l +
      lam * ((1 + s) * d - M) * w763860 l) ?_ (w606670.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine w606670.2 fun a ha => ?_
        obtain ⟨h1, h2⟩ := hrel j hj a ha
        have hle := w349893 (ω := τ) (ω' := fun l => (1 + s) * lam * (w113915 d R l : ℝ)) w220781
          (fun l hl => by
            rcases w104831 hl with rfl | rfl | rfl
            · rw [hr0, mul_one]; exact w040810
            · rw [hr1, mul_one]; exact w727940
            · rw [w367731]; nlinarith) h2
        rw [w625944, h1] at hle
        refine hle.trans (le_of_eq ?_)
        show (1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
          ((1 + s) * lam * w501474 d none - lam * ((1 + s) * d - M) * w202801 none +
            lam * ((1 + s) * d - M) * w763860 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        rw [hw0, hm0, hg0]
        ring
      · refine w312868 (mul_le_mul_of_nonneg_right ?_ (w267481 _).le)
        show τ (w982302 R i) ≤ (1 + s) * lam * w501474 d (some i) - lam * ((1 + s) * d - M) * w202801 (some i) +
            lam * ((1 + s) * d - M) * w763860 (some i)
        have w277002 : τ (w982302 R 0) ≤ (1 + s) * lam * w501474 d (some 0) - lam * ((1 + s) * d - M) * w202801 (some 0) +
            lam * ((1 + s) * d - M) * w763860 (some 0) := by rw [hx0, hw1, hm1, hg1]; linarith
        have w747348 : τ (w982302 R 1) ≤ (1 + s) * lam * w501474 d (some 1) - lam * ((1 + s) * d - M) * w202801 (some 1) +
            lam * ((1 + s) * d - M) * w763860 (some 1) := by rw [hx1, w503105, w304552, hg2]; linarith
        have w583709 : τ (w982302 R 2) ≤ (1 + s) * lam * w501474 d (some 2) - lam * ((1 + s) * d - M) * w202801 (some 2) +
            lam * ((1 + s) * d - M) * w763860 (some 2) := by rw [hx2, w466624, w078760, hg3]; linarith
        fin_cases i <;> first | exact w277002 | exact w747348 | exact w583709
    · obtain ⟨w599387, w744651, T1, w074002, w536135, w404670, w857782, w944431, w214820, ht, h1, hT⟩ := w295639 a ha
      rw [hT]
      simp only [hw0, hw1, w503105, w466624, hm0, hm1, w304552, w078760, hg0, hg1, hg2, hg3]
      have hc : 0 ≤ lam * ((1 + s) * d - M) := mul_nonneg w605702 (by linarith)
      have w009678 : 0 ≤ w074002 - ((t : ℝ) - 1) := by linarith
      subst w214820
      nlinarith [mul_nonneg hc w009678]
  ·
    refine w134465 (ω := fun l => w202801 l - w763860 l) ?_ (w910113.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine w910113.2 fun a _ => ?_
        show (w202801 none - w763860 none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ _
        rw [hm0, hg0, sub_self, zero_mul]
        exact w073840 (fun l => by unfold w369643; split_ifs <;> norm_num) a
      · refine w624497 (mul_le_mul_of_nonneg_right ?_ (w267481 _).le)
        show w202801 (some i) - w763860 (some i) ≤ w369643 R (w982302 R i)
        have c0 : w202801 (some 0) - w763860 (some 0) ≤ w369643 R (w982302 R 0) := by rw [hx0, hm1, hg1]; simp [w369643]
        have c1 : w202801 (some 1) - w763860 (some 1) ≤ w369643 R (w982302 R 1) := by rw [hx1, w304552, hg2]; simp [w369643]
        have c2 : w202801 (some 2) - w763860 (some 2) ≤ w369643 R (w982302 R 2) := by rw [hx2, w078760, hg3]; simp [w369643]
        fin_cases i <;> first | exact c0 | exact c1 | exact c2
    · obtain ⟨w599387, w744651, T1, w074002, w536135, w404670, w857782, w944431, w214820, ht, h1, hT⟩ := w295639 a ha
      rw [hT]
      simp only [hm0, hm1, w304552, w078760, hg0, hg1, hg2, hg3]
      linarith

end w439130.v447140
