module
public import P.M14500

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w711854
open MvPolynomial w548559

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem w466836 (a b : v174850 dep) : w731930 p (a + b) = w731930 p a + w731930 p b := by
  ext l; exact map_add (Finsupp.weight _) a b

theorem w279171 : w731930 p (0 : v174850 dep) = 0 := by
  ext l; exact map_zero (Finsupp.weight _)

theorem w122871 (v : v973332 dep) (l : ι) :
    w731930 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  rw [w731930, Finsupp.weight_single, one_smul]

variable (p dep K) in
def w290419 (l : ι) : w560912 (v129527 (v129527 K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((w731930 p a l + w731930 p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [w204929.w431434 ha, w279171]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', w466836, w466836]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem w005572 (l : ι) (I a : v174850 dep) (c : K) :
    (monomial I (monomial a c) : v129527 (v129527 K dep) dep) ∈
      (w290419 p dep K l).F (w731930 p a l + w731930 p I l : ℕ) := by
  intro J b hb
  have w513829 : I = J := by_contra fun hIJ => by simp [coeff_monomial, hIJ] at hb
  subst w513829
  rw [coeff_monomial, if_pos rfl] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem w183557 {l : ι} {I a : v174850 dep} {c : K} {x : ℤ}
    (h : ((w731930 p a l + w731930 p I l : ℕ) : ℤ) = x) :
    (monomial I (monomial a c) : v129527 (v129527 K dep) dep) ∈ (w290419 p dep K l).F x := by
  rw [← h]
  exact w005572 l I a c

variable [Fact p.Prime]

theorem w313684 (l : ι) (v : v973332 dep) :
    w073250 p dep K (X v) ∈ (w290419 p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have w795580 : ∀ i (hi : i < dep v.1.1), ((w731930 p (Finsupp.single (v538665 _ i hi) 1) l : ℕ) : ℤ) =
      (if v.1.1 = l then 1 else 0) * (p : ℤ) ^ i := fun i hi => by
    rw [w122871]
    by_cases h : v.1.1 = l <;> simp [v538665, h]
  have h₁ : w265716 (w290419 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K v.1.1)) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [WittVector.map_coeff, w181528 hi']
    exact w183557 (I := 0) (a := Finsupp.single (v538665 _ i hi') 1) (c := (1 : K))
      (by rw [w279171, Pi.zero_apply, add_zero, w795580])
  have h₂ : w265716 (w290419 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (w317477 p dep (v129527 K dep) v.1.1) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [w181528 hi']
    exact w183557 (I := Finsupp.single (v538665 _ i hi') 1) (a := 0) (c := (1 : K))
      (by rw [w279171, Pi.zero_apply, zero_add, w795580])
  rw [w252844]
  convert (h₁.add h₂) v.1.2 le_rfl using 2
  by_cases h : v.1.1 = l <;> simp [h]

theorem w190874 (l : ι) (b : v174850 dep) (c : K) :
    w073250 p dep K (monomial b c) ∈ (w290419 p dep K l).F (w731930 p b l) := by
  have hK : ∀ k : K, algebraMap K (v129527 (v129527 K dep) dep) k ∈ (w290419 p dep K l).F 0 := fun k =>
    w183557 (I := 0) (a := 0) (c := k) (by rw [w279171]; rfl)
  rw [aeval_unique (w073250 p dep K)]
  refine w560912.v912193 _ hK (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => w313684 l v) fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  exact w891024 a

theorem w010129 {I a : v174850 dep} {Q : v129527 K dep} (ha : a ∈ ((w073250 p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, w731930 p b = w731930 p a + w731930 p I := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum, coeff_sum] at ha
  obtain ⟨b, hb, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (w190874 l b _ I a (mem_support_iff.2 w713276)).symm

end w357961.w560388.w846893.w711854
