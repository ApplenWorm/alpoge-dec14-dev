module
public import P.M14500

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w711854
open MvPolynomial w548559

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem w466836 (a b : v174850 dep) : w731930 p (a + b) = w731930 p a + w731930 p b :=
  funext fun _ => map_add _ a b

theorem w279171 : w731930 p (0 : v174850 dep) = 0 :=
  funext fun _ => map_zero _

theorem w122871 (v : v973332 dep) (l : ι) :
    w731930 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  w204929.w043993 _ v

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
    (monomial I (monomial a c) : v129527 (v129527 K dep) dep) ∈ (w290419 p dep K l).F (w731930 p a l + w731930 p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

theorem w313684 (l : ι) (v : v973332 dep) :
    w073250 p dep K (X v) ∈ (w290419 p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have w795580 : ∀ t : v973332 dep, ((w731930 p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [w122871]
    split_ifs <;> simp
  have hw : w265716 (w290419 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := w005572 (p := p) l 0 (Finsupp.single (v538665 _ i hi') 1) (1 : K)
    rw [w279171, Pi.zero_apply, add_zero, w795580] at h
    rw [WittVector.map_coeff, w181528 hi']
    exact h
  have he : w265716 (w290419 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2 (w317477 p dep (v129527 K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := w005572 (p := p) l (Finsupp.single (v538665 _ i hi') 1) 0 (1 : K)
    rw [w279171, Pi.zero_apply, zero_add, w795580] at h
    rw [w181528 hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [w252844]
  convert h using 2
  split_ifs <;> simp

theorem w190874 (l : ι) (b : v174850 dep) (c : K) :
    w073250 p dep K (monomial b c) ∈ (w290419 p dep K l).F (w731930 p b l) := by
  have hC : ∀ c : K, algebraMap K (v129527 (v129527 K dep) dep) c ∈ (w290419 p dep K l).F 0 := fun c => by
    have h := w005572 (p := p) l (0 : v174850 dep) 0 c
    rw [w279171] at h
    exact h
  rw [aeval_unique (w073250 p dep K)]
  refine w560912.v912193 _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => w313684 l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact w891024 b

theorem w010129 {I a : v174850 dep} {Q : v129527 K dep} (ha : a ∈ ((w073250 p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, w731930 p b = w731930 p a + w731930 p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (w190874 l b _ I a hab).symm

end w357961.w560388.w846893.w711854
